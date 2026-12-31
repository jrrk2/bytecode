#!/bin/bash
# build.sh : comp.ml on the VC707, around the netlist that lean/netlist proves.
#   build.sh            image synth pnr bit verify
#   build.sh <step>...  only those: image | sim | synth | gates | pnr | bit | verify | flash
# Tools: VL, the dual-rail2 Verilator; NEXTPNR, nextpnr-himbaechel with the xc7vx485t chipdb, openXC7 main 23853bb4 or later (23576ba9 places or routes
# this design illegally); XTOOLS, xc7-bitstream-tools with .venv, prjxray and fasm2netlist built.  Work files go to $BUILD.
set -euo pipefail
HERE=$(cd "$(dirname "$0")" && pwd); W=$(cd "$HERE/../../.." && pwd); F=$W/fpga
VL=${VL:-$HOME/verilator}; XTOOLS=${XTOOLS:-$HOME/xc7-bitstream-tools}; NEXTPNR=${NEXTPNR:-$XTOOLS/build/nextpnr-himbaechel}; B=${BUILD:-$HOME/bytecode-work/vc707-comp-netlist}
DB=${PRJXRAY_DB:-$XTOOLS/.deps/prjxray-db}; PART=xc7vx485tffg1761-2; top=vc707_ethmin_vm; XDC=$F/vc707-ethmin/vc707_ethmin_vm_open.xdc
OCAMLC=${OCAMLC:-ocamlc}; OCAMLRUN=${OCAMLRUN:-ocamlrun}; HZ=33333333; ID="32'h${BUILD_ID:-3777fc0c}"      # BUILD_ID, as comp.ml reads it: bits 30:29 the flow (1 open, 2 Vivado), 28 the tree not clean, 27:0 the commit
export VERILATOR_ROOT=$VL; mkdir -p "$B"/{raw,image,loader,gen,src}
SD=("$F"/sd-lowrisc/{sd_top.sv,sd_data_serial_host.sv,sd_cmd_serial_host.v,sd_crc_7.v,sd_crc_16.v,sd_clock_divider.v})

image() {    # comp.ml (OCaml 4.14) and the loader, as ROM contents
  cp "$W/io/comp.ml" "$B/raw/"; { "$OCAMLRUN" -p; printf 'vm_io_read\nvm_io_write\n'; } > "$B/raw/vm.prims"
  ( cd "$B/raw"; "$OCAMLC" -nopervasives -use-prims vm.prims comp.ml -o comp ); python3 "$W/tools/bc2hex.py" "$B/raw/comp" "$B/image/program.hex"
  cp "$W/tools/bc2image.ml" "$B/gen/"; ( cd "$B/gen"; "$OCAMLC" -o bc2image bc2image.ml ); "$B/gen/bc2image" "$B/raw/comp" "$B/image"
  GEN=$B/gen/loader OCAMLC=$OCAMLC OCAMLRUN=$OCAMLRUN "$W/tools/progimage.sh" "$W/io/netboot.ml" "$B/loader"
  python3 "$W/tools/make_comp_ethmin.py" --image "$B/image" --loader "$B/loader" --src "$B/src" --repo "$W"
}
sim() {      # the RTL without the Ethernet PHY: types sim.lines at the prompt
  mkdir -p "$B/sim"; cd "$B/sim"; cp "$B/image/program.hex" comp-program.hex; cp "$B/src/comp-data.hex" "$B"/loader/{data.hex,program.hex,program.vh} .
  "$VL/bin/verilator" --cc --exe --build -j 2 -O3 -CFLAGS -O2 -Wno-fatal -Wno-lint -Wno-style -Wno-USEBEFOREDECL +define+SYNTHESIS +define+PRELOAD_COMP -GCLK_HZ=$HZ -I"$W" -I. -I"$F/sd-lowrisc" \
    --top-module ethmin_vm_core --Mdir rtl "$HERE"/{ethmin_vm_core,sim_mems,sim_prims}.v "$W/ocaml4142_vm_rtl.sv" "$F"/vc707-ethmin/{vm_trace,sd_wrap}.v "${SD[@]}" "$F"/fpu-rtl/*.v \
    "$F"/eth-rtl/{simpleuart.v,eth_stream_dma.sv} "$HERE/sim.cpp" > sim.log 2>&1 || { tail -20 sim.log; exit 1; }
  rtl/Vethmin_vm_core "$HERE/sim.lines"
}
map() {      # map <top> <name> <flags> : Verilator reads the RTL and maps it, ABC the logic; the VM in the middle must be the netlist that was proved
  local bb=() x; for x in BUFG FDCE FDPE GTXE2_CHANNEL IBUFDS_GTE2 IOBUF MMCME2_ADV RAMB36E1 RAMB18E1 IBUFDS IBUF OBUF OBUFT; do bb+=(--struct-only-blackbox $x); done
  ( cd "$B/src"; MEM_INIT_DIR=$B/src "$VL/bin/verilator" -Wno-fatal -Wno-USEBEFOREDECL --quiet -Wno-WIDTHTRUNC -Wno-WIDTHEXPAND -Wno-MULTIDRIVEN -Wno-BLKANDNBLK -Wno-PINMISSING -Wno-UNOPTFLAT -Wno-TIMESCALEMOD \
    -Wno-SPECIFYIGN +define+SYNTHESIS +define+PRELOAD_COMP +define+SYS_DIV=30.000 +define+CLK_HZ=$HZ "+define+BUILD_ID=$ID" -I"$W" -I"$F/sd-lowrisc" --top-module "$1" "${@:3}" --struct-only-report "${bb[@]}" \
    --map-only-output "$B/$2.json" --map-only-meminit "$B/$2-meminit.json" --struct-only-output "$B/$2.sv" --Mdir "$B/obj-$2" "$HERE/xil_cells.v" "$W/ocaml4142_vm_rtl.sv" \
    "$B"/src/{program,data,comp_data,prog_code}_bram.v "$F"/vc707-ethmin/{vm_trace,tdp_ram32}.v "$HERE/ethmin_vm_core.v" "$F"/vc707-ethmin/{vc707_ethmin_vm,sd_wrap}.v "${SD[@]}" \
    "$F"/fpu-rtl/*.v "$F"/eth-rtl/*.v "$F"/eth-rtl/*.sv ) > "$B/$2-synth.log" 2>&1 || { tail -20 "$B/$2-synth.log"; exit 1; }
  vm() { sed -n '/^module ocaml4142_vm_rtl/,/^endmodule/p' | sed '1s/ocaml4142_vm_rtl[_A-Za-z0-9]*/ocaml4142_vm_rtl/'; }
  gzip -dc "$W/lean/netlist/netlist.sv.gz" | vm > "$B/proved.sv"; vm < "$B/$2.sv" > "$B/built.sv"
  [ "$(wc -l < "$B/proved.sv")" -gt 1000 ] && cmp "$B/proved.sv" "$B/built.sv" || { echo "the VM in this build is NOT the netlist that was proved"; exit 1; }
  echo "synth: the VM is the netlist that was proved ($(wc -l < "$B/built.sv" | tr -d ' ') lines, the same)"; grep 'map: ' "$B/$2-synth.log" | cut -c8-
}
synth() { map $top $top; }
gates() {    # the mapped cells of the same core, without the PHY, in simulation: half an hour
  map ethmin_vm_core core -GCLK_HZ=$HZ; python3 "$HERE/../cells2v.py" "$B/core.json" "$B/gates.v" "$B/mem" ethmin_vm_core
  "$VL/bin/verilator" --cc --exe --build -j 2 -O3 -CFLAGS -O1 -Wno-fatal -Wno-lint -Wno-style --top-module ethmin_vm_core --Mdir "$B/gates" "$B/gates.v" "$HERE/sim.cpp" > "$B/gates.log" 2>&1 || { tail -20 "$B/gates.log"; exit 1; }
  "$B/gates/Vethmin_vm_core" "$HERE/sim.lines"
}
pnr() {      # bram-place would place everything again with HeAP after the static placer
  "$NEXTPNR" --device $PART -o xdc="$XDC" --json "$B/$top.json" -o fasm="$B/$top.fasm" -o placement="$B/placement.json" --placer static -o bram-place=off --router router2 -o hold-fix \
    > "$B/nextpnr.log" 2>&1 || { tail -20 "$B/nextpnr.log"; exit 1; }
  sed -n '/overused=0/,$p' "$B/nextpnr.log" | grep -E "Max frequency for clock .*'(clk_sys|clk_mac|eth.eth_[rt]x_clk)'|Hold-fix" | awk '!s[$0]++'
}
bit() {
  ( cd "$XTOOLS"; scripts/check_fasm_expressible.py "$DB/virtex7" $PART "$B/$top.fasm"; .venv/bin/python scripts/convert.py --arch xilinx --family xc7 --part $PART --db "$DB" --fasm "$B/$top.fasm" --output "$B/$top.bit" )
}
verify() {   # the netlist read back from the layout is the mapped one, by SAT
  local L=$XTOOLS/fasm2netlist/build
  "$L/tileverilog" --fasm "$B/$top.fasm" --db "$DB/virtex7" --device xc7vx485t --xdc "$XDC" --part $PART --out "$B/fabric.v" --model-out "$B/tile_model.v"
  "$L/lvs_equiv" --gold "$B/$top.json" --gold-top $top --gate "$B/fabric.v" --gate-top fabric --placement "$B/placement.json" --gold-json "$B/$top.json" --db "$DB/virtex7" --device xc7vx485t --quiet
  python3 "$HERE/../settings.py" "$B/$top.json" $top "$B/placement.json" "$B/$top.fasm"; python3 "$HERE/../lutram.py" "$B/$top.json" $top "$B/placement.json" "$B/$top.fasm"   # what lvs_equiv leaves out
}
flash() { "${OFL:-openFPGALoader}" --cable digilent --freq 15000000 "$B/$top.bit"; }
for s in "${@:-image synth pnr bit verify}"; do for x in $s; do $x; done; done
