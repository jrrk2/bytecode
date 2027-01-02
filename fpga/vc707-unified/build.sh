#!/bin/bash
# build.sh : the processor with all its memory in the VC707's 1 GB of DDR3.   build.sh [src synth pnr bit verify | comp | preload <image> <out.bit> | sim <session> [million clocks]]
# Nothing in the repository is changed: the sources are made in $BUILD/src from the repository's own, those of ../vc707-ddr3 and this directory's.
# Tools as ../vc707-netlist/comp/build.sh: VL, XTOOLS, NEXTPNR, OCaml 4.14.
set -euo pipefail
H=$(cd "$(dirname "$0")" && pwd); W=$(cd "$H/../.." && pwd); F=$W/fpga; D=$F/vc707-ddr3
VL=${VL:-$HOME/verilator}; XTOOLS=${XTOOLS:-$HOME/xc7-bitstream-tools}; NEXTPNR=${NEXTPNR:-$XTOOLS/build/nextpnr-himbaechel}; B=${BUILD:-$HOME/bytecode-work/vc707-unified}
DB=${PRJXRAY_DB:-$XTOOLS/.deps/prjxray-db}; PART=xc7vx485tffg1761-2; top=vc707_unified_vm; ID="32'h${BUILD_ID:-30DD4001}"     # bits 30:29 the flow: 1 is this one
SD=("$F"/sd-lowrisc/{sd_top.sv,sd_data_serial_host.sv,sd_cmd_serial_host.v,sd_crc_7.v,sd_crc_16.v,sd_clock_divider.v}); mkdir -p "$B/src"
src() {
  python3 "$H/loader/mkloader.py" "$W/io/netboot.ml" "$D"/loader/{ddr3,ddr3_boot}.ml "$B/netboot_uni.ml"; GEN=$B/gen "$W/tools/progimage.sh" "$B/netboot_uni.ml" "$B/src"
  cp "$W/ocaml4142_vm_rtl.sv" "$B/src/"; ( cd "$B/src"; patch -p1 -s < "$D/vm_ext_heap.patch"; python3 "$H/mkvm.py" ocaml4142_vm_rtl.sv vm.tmp; mv vm.tmp ocaml4142_vm_rtl.sv )
  cp "$D"/{ddr_bridge.v,ddr_cells.v,litedram_core.v} "$H/mcache.v" "$B/src/"
  python3 "$D/mkcore.py" "$F/vc707-ethmin/ethmin_vm_core.v" "$B/ethmin_ddr_core.v"; python3 "$H/mkcore.py" "$B/ethmin_ddr_core.v" "$B/src/ethmin_unified_core.v"
  python3 "$D/mktop.py" "$W" "$B/src"; ( cd "$B/src"; sed 's/module vc707_ddr3_vm/module vc707_unified_vm/' vc707_ddr3_vm.v > $top.v; mv vc707_ddr3_vm.xdc $top.xdc; mv vc707_ddr3_vm.v "$B/" )
}
comp() {     # the compiler's image: io/comp.ml with Ctrl-C and this board's memory map
  python3 "$D/loader/mkcomp.py" "$W/io/comp.ml" "$B/comp_brk.ml"; python3 "$H/loader/mkcomp.py" "$B/comp_brk.ml" "$B/comp_uni.ml"
  mkdir -p "$B/comp"; GEN=$B/gen "$W/tools/progimage.sh" "$B/comp_uni.ml" "$B/comp" || true     # its last step makes a ROM, and this is too long for one; the files are there
  python3 "$W/tools/mkvmimage.py" "$B/comp" "$B/comp.img"
}
synth() {
  local bb=() x; for x in BUFG BUFGCE FDCE FDPE GTXE2_CHANNEL IBUFDS_GTE2 IOBUF MMCME2_ADV RAMB36E1 RAMB18E1 IBUFDS IBUF OBUF OBUFT OSERDESE2 ISERDESE2 IDELAYE2 ODELAYE2 IDELAYCTRL OBUFDS IOBUFDS; do bb+=(--struct-only-blackbox $x); done
  ( cd "$B/src"; VERILATOR_ROOT=$VL MEM_INIT_DIR=$B/src "$VL/bin/verilator" -Wno-fatal -Wno-USEBEFOREDECL --quiet -Wno-WIDTHTRUNC -Wno-WIDTHEXPAND -Wno-MULTIDRIVEN -Wno-BLKANDNBLK -Wno-PINMISSING -Wno-UNOPTFLAT -Wno-TIMESCALEMOD \
    -Wno-SPECIFYIGN +define+SYNTHESIS +define+VM_EXT_HEAP +define+VM_EXT_MEM +define+SYS_DIV=30.000 +define+CLK_HZ=33333333 "+define+BUILD_ID=$ID" -I. -I"$W" -I"$F/sd-lowrisc" --top-module $top --struct-only-report "${bb[@]}" \
    --map-only-output "$B/$top.json" --map-only-meminit "$B/meminit.json" --struct-only-output "$B/struct.sv" --Mdir "$B/obj" "$F/vc707-netlist/comp/xil_cells.v" ddr_cells.v ocaml4142_vm_rtl.sv {program,data}_bram.v \
    "$F"/vc707-ethmin/{vm_trace,tdp_ram32,sd_wrap}.v ethmin_unified_core.v mcache.v ddr_bridge.v litedram_core.v $top.v "${SD[@]}" "$F"/fpu-rtl/*.v "$F"/eth-rtl/*.v clkgen_ddr3.sv $(ls "$F"/eth-rtl/*.sv | grep -v clkgen) ) > "$B/synth.log" 2>&1 || { tail -20 "$B/synth.log"; exit 1; }
  grep 'map: ' "$B/synth.log" | cut -c8-
}
pnr() {
  "$NEXTPNR" --device $PART -o xdc="$B/src/$top.xdc" --json "$B/$top.json" -o fasm="$B/$top.fasm" -o placement="$B/placement.json" --placer static -o bram-place=off --router router2 -o hold-fix > "$B/nextpnr.log" 2>&1 || { tail -20 "$B/nextpnr.log"; exit 1; }
  sed -n '/overused=0/,$p' "$B/nextpnr.log" | grep -E "Max frequency for clock .*'(dclk|clk_sys|core.clk_vm|clk_mac|eth.eth_[rt]x_clk)'|Max delay posedge (clk_sys +-> posedge core.clk_vm|core.clk_vm)|Hold-fix" | sort -u
}
tobit() { ( cd "$XTOOLS"; scripts/check_fasm_expressible.py "$DB/virtex7" $PART "$1"; .venv/bin/python scripts/convert.py --arch xilinx --family xc7 --part $PART --db "$DB" --fasm "$1" --output "$2" ); }
bit() { tobit "$B/$top.fasm" "$B/$top.bit"; }
verify() {   # needs about 9 GB of memory
  local L=$XTOOLS/fasm2netlist/build
  "$L/tileverilog" --fasm "$B/$top.fasm" --db "$DB/virtex7" --device xc7vx485t --xdc "$B/src/$top.xdc" --part $PART --out "$B/fabric.v" --model-out "$B/tile_model.v"
  "$L/lvs_equiv" --gold "$B/$top.json" --gold-top $top --gate "$B/fabric.v" --gate-top fabric --placement "$B/placement.json" --gold-json "$B/$top.json" --db "$DB/virtex7" --device xc7vx485t --quiet
}
sim() {      # the whole machine with a model of the DDR3, every read compared with an ideal memory.  FAST=1: a loader that leaves the calibration and the copying out
  local S=$B/sim L=$B/src; mkdir -p "$S"
  if [ -n "${FAST:-}" ]; then python3 "$H/loader/mkloader.py" "$W/io/netboot.ml" "$D"/loader/{ddr3,ddr3_boot}.ml "$B/netboot_fast.ml" fast; GEN=$B/gen "$W/tools/progimage.sh" "$B/netboot_fast.ml" "$S/fast"; L=$S/fast; export PLACED=1; fi
  cp "$L"/{data.hex,program.hex,program.vh} "$H"/test/{pub.vlt,simsys.cpp} "$D/test/phymodel.h" "$S/"
  ( cd "$S"; VERILATOR_ROOT=$VL "$VL/bin/verilator" --cc --exe --build -j 4 -O3 --x-assign fast --x-initial fast -CFLAGS "-O3 -march=native -w" -Wno-fatal -Wno-lint -Wno-style -Wno-USEBEFOREDECL +define+SYNTHESIS +define+VM_EXT_HEAP +define+VM_EXT_MEM +define+DDR_SIM +define+DDR_CHECK \
    -GCLK_HZ=33333333 -I. -I"$W" -I"$F/sd-lowrisc" --top-module ethmin_vm_core --Mdir obj pub.vlt "$B"/src/{ethmin_unified_core.v,mcache.v,ddr_bridge.v,ocaml4142_vm_rtl.sv} "$F"/vc707-netlist/comp/{sim_mems,sim_prims}.v \
    "$F"/vc707-ethmin/{vm_trace,sd_wrap}.v "${SD[@]}" "$F"/fpu-rtl/*.v "$F"/eth-rtl/{simpleuart.v,eth_stream_dma.sv} simsys.cpp > sim.log 2>&1 || { grep -i error sim.log | head; exit 1; }
    IMAGE=${IMAGE:-$H/comp.img} obj/Vethmin_vm_core "$1" "${2:-400}" )
}
case "${1:-}" in
  preload) python3 "$H/preload.py" "$B/placement.json" "$B/$top.fasm" "$2" "$B/pre.fasm"; tobit "$B/pre.fasm" "$3"; exit;;
  sim) shift; sim "$(cd "$(dirname "$1")" && pwd)/$(basename "$1")" "${2:-400}"; exit;;
esac
for s in "${@:-src synth pnr bit verify}"; do for x in $s; do $x; done; done
