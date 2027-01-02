#!/bin/bash
# build.sh : the processor with its heap in the VC707's 1 GB of DDR3.   build.sh [src synth pnr bit verify | preload <image> <out.bit>]
# Nothing in the repository is changed: the patched sources go to $BUILD/src.  Tools as ../vc707-netlist/comp/build.sh: VL, XTOOLS, NEXTPNR, OCaml 4.14.
set -euo pipefail
H=$(cd "$(dirname "$0")" && pwd); W=$(cd "$H/../.." && pwd); F=$W/fpga
VL=${VL:-$HOME/verilator}; XTOOLS=${XTOOLS:-$HOME/xc7-bitstream-tools}; NEXTPNR=${NEXTPNR:-$XTOOLS/build/nextpnr-himbaechel}; B=${BUILD:-$HOME/bytecode-work/vc707-ddr3}
DB=${PRJXRAY_DB:-$XTOOLS/.deps/prjxray-db}; PART=xc7vx485tffg1761-2; top=vc707_ddr3_vm; ID="32'h${BUILD_ID:-30DD3001}"     # bits 30:29 the flow: 1 is this one
SD=("$F"/sd-lowrisc/{sd_top.sv,sd_data_serial_host.sv,sd_cmd_serial_host.v,sd_crc_7.v,sd_crc_16.v,sd_clock_divider.v}); mkdir -p "$B/src"
src() {
  python3 "$H/loader/mkloader.py" "$W/io/netboot.ml" "$H"/loader/{ddr3,ddr3_boot}.ml "$B/netboot_ddr3.ml"; GEN=$B/gen "$W/tools/progimage.sh" "$B/netboot_ddr3.ml" "$B/src"
  cp "$W/ocaml4142_vm_rtl.sv" "$B/src/"; ( cd "$B/src"; patch -p1 -s < "$H/vm_ext_heap.patch" ); cp "$H"/{vm_heap.v,ddr_bridge.v,ddr_cells.v,litedram_core.v} "$B/src/"
  python3 "$H/mkcore.py" "$F/vc707-ethmin/ethmin_vm_core.v" "$B/src/ethmin_ddr_core.v"; python3 "$H/mktop.py" "$W" "$B/src"
}
synth() {
  local bb=() x; for x in BUFG BUFGCE FDCE FDPE GTXE2_CHANNEL IBUFDS_GTE2 IOBUF MMCME2_ADV RAMB36E1 RAMB18E1 IBUFDS IBUF OBUF OBUFT OSERDESE2 ISERDESE2 IDELAYE2 ODELAYE2 IDELAYCTRL OBUFDS IOBUFDS; do bb+=(--struct-only-blackbox $x); done
  ( cd "$B/src"; VERILATOR_ROOT=$VL MEM_INIT_DIR=$B/src "$VL/bin/verilator" -Wno-fatal -Wno-USEBEFOREDECL --quiet -Wno-WIDTHTRUNC -Wno-WIDTHEXPAND -Wno-MULTIDRIVEN -Wno-BLKANDNBLK -Wno-PINMISSING -Wno-UNOPTFLAT -Wno-TIMESCALEMOD \
    -Wno-SPECIFYIGN +define+SYNTHESIS +define+VM_EXT_HEAP +define+SYS_DIV=30.000 +define+CLK_HZ=33333333 "+define+BUILD_ID=$ID" -I. -I"$W" -I"$F/sd-lowrisc" --top-module $top --struct-only-report "${bb[@]}" \
    --map-only-output "$B/$top.json" --map-only-meminit "$B/meminit.json" --struct-only-output "$B/struct.sv" --Mdir "$B/obj" "$F/vc707-netlist/comp/xil_cells.v" ddr_cells.v ocaml4142_vm_rtl.sv {program,data}_bram.v \
    "$F"/vc707-ethmin/{vm_trace,tdp_ram32,sd_wrap}.v ethmin_ddr_core.v vm_heap.v ddr_bridge.v litedram_core.v $top.v "${SD[@]}" "$F"/fpu-rtl/*.v "$F"/eth-rtl/*.v clkgen_ddr3.sv $(ls "$F"/eth-rtl/*.sv | grep -v clkgen) ) > "$B/synth.log" 2>&1 || { tail -20 "$B/synth.log"; exit 1; }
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
if [ "${1:-}" = preload ]; then python3 "$H/preload.py" "$B/placement.json" "$B/$top.fasm" "$2" "$B/pre.fasm"; tobit "$B/pre.fasm" "$3"; exit; fi
for s in "${@:-src synth pnr bit verify}"; do for x in $s; do $x; done; done
