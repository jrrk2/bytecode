#!/bin/bash
# build.sh : a VC707 bitstream around the netlist that lean/netlist proves.
#   build.sh            synth, gates, pnr, bit, verify
#   build.sh <step>...  only those: sim | synth | gates | pnr | bit | verify | flash
# Tools: VL, the dual-rail2 Verilator; XTOOLS, xc7-bitstream-tools with its nextpnr (chipdb xc7vx485t), .venv, prjxray and fasm2netlist built.
# PROG=file.ml puts another program in the ROM (default: the one here, ../../fact.ml).  Work files go to $BUILD.
set -euo pipefail
HERE=$(cd "$(dirname "$0")" && pwd); REPO=$(cd "$HERE/../.." && pwd); SVS=$HERE/../vc707-svs
VL=${VL:-$HOME/verilator}; XTOOLS=${XTOOLS:-$HOME/xc7-bitstream-tools}; BUILD=${BUILD:-$HOME/bytecode-work/vc707-netlist}
DB=${PRJXRAY_DB:-$XTOOLS/.deps/prjxray-db}; PART=xc7vx485tffg1761-2; top=vc707_vm_top
export VERILATOR_ROOT=$VL; mkdir -p "$BUILD"
SRC=("$REPO/ocaml4142_vm_rtl.sv" "$SVS/simpleuart.v" "$SVS/vc707_vm_top.v")
[ -z "${PROG:-}" ] || PROG=$(cd "$(dirname "$PROG")" && pwd)/$(basename "$PROG")
if [ -n "${PROG:-}" ]; then "$REPO/tools/progimage.sh" "$PROG" "$BUILD/image"; else mkdir -p "$BUILD/image"; cp "$SVS"/{program,heap,globals}.hex "$SVS/program.vh" "$BUILD/image/"; fi
cd "$BUILD/image"                                          # $readmemh and `include find the program here

sim() {      # the board's top in simulation: what it will send down the serial line
  "$VL/bin/verilator" --cc --exe --build -O3 -CFLAGS -O2 -Wno-fatal -Wno-lint -Wno-style -Wno-USEBEFOREDECL +define+SYNTHESIS -I"$REPO" -I. --top-module $top \
    --Mdir "$BUILD/sim" "$HERE/vc707_vm_core.v" "${SRC[@]}" "$HERE/sim_prims.v" "$HERE/sim.cpp" > "$BUILD/sim.log" 2>&1 || { tail -20 "$BUILD/sim.log"; exit 1; }
  "$BUILD/sim/V$top"
}
synth() {    # Verilator reads the RTL, ABC maps it; and the VM in the middle must be the netlist that was proved
  "$VL/bin/verilator" -Wno-fatal --quiet -Wno-USEBEFOREDECL --Wno-widthtrunc --Wno-widthexpand --Wno-multidriven --Wno-BLKANDNBLK +define+SYNTHESIS -I"$REPO" -I. \
    --top-module $top --struct-only-report --struct-only-blackbox IBUFDS --struct-only-blackbox IBUF --struct-only-blackbox OBUF --struct-only-blackbox BUFG \
    --map-only-output "$BUILD/$top.json" --struct-only-output "$BUILD/struct.sv" --Mdir "$BUILD/obj" "$HERE/vc707_vm_core.v" "${SRC[@]}" "$SVS/xil_stubs.v" \
    > "$BUILD/synth.log" 2>&1 || { tail -20 "$BUILD/synth.log"; exit 1; }
  vm() { sed -n '/^module ocaml4142_vm_rtl/,/^endmodule/p' | sed '1s/ocaml4142_vm_rtl[_A-Za-z0-9]*/ocaml4142_vm_rtl/'; }
  gzip -dc "$REPO/lean/netlist/netlist.sv.gz" | vm > "$BUILD/proved.sv"; vm < "$BUILD/struct.sv" > "$BUILD/built.sv"
  [ "$(wc -l < "$BUILD/proved.sv")" -gt 1000 ] && cmp "$BUILD/proved.sv" "$BUILD/built.sv" || { echo "the VM in this build is NOT the netlist that was proved"; exit 1; }
  echo "synth: the VM is the netlist that was proved ($(wc -l < "$BUILD/built.sv" | tr -d ' ') lines, the same)"; grep 'map: ' "$BUILD/synth.log" | cut -c8-
}
gates() {    # the mapped cells in simulation: Verilator's mapping and ABC's are not proved, so at least they run the program
  python3 "$HERE/cells2v.py" "$BUILD/$top.json" "$BUILD/gates.v" "$BUILD/mem"
  "$VL/bin/verilator" --cc --exe --build -j 4 -O3 -CFLAGS -O1 -Wno-fatal -Wno-lint -Wno-style --top-module $top --Mdir "$BUILD/gates" "$BUILD/gates.v" "$HERE/sim.cpp" > "$BUILD/gates.log" 2>&1 || { tail -20 "$BUILD/gates.log"; exit 1; }
  "$BUILD/gates/V$top"
}
pnr() {      # the static placer: with HeAP this design does not route
  "$XTOOLS/build/nextpnr-himbaechel" --device $PART -o xdc="$SVS/vc707_flat.xdc" --json "$BUILD/$top.json" -o fasm="$BUILD/$top.fasm" -o placement="$BUILD/placement.json" \
    --placer static --router router2 -o hold-fix > "$BUILD/nextpnr.log" 2>&1 || { tail -20 "$BUILD/nextpnr.log"; exit 1; }
  grep -E 'Max frequency|Hold-fix' "$BUILD/nextpnr.log" | tail -3
}
bit() {
  ( cd "$XTOOLS"; scripts/check_fasm_expressible.py "$DB/virtex7" $PART "$BUILD/$top.fasm"; .venv/bin/python scripts/convert.py --arch xilinx --family xc7 --part $PART --db "$DB" --fasm "$BUILD/$top.fasm" --output "$BUILD/$top.bit" )
}
verify() {   # the netlist read back from the layout is the mapped one, by SAT
  F=$XTOOLS/fasm2netlist/build
  "$F/tileverilog" --fasm "$BUILD/$top.fasm" --db "$DB/virtex7" --device xc7vx485t --xdc "$SVS/vc707_flat.xdc" --part $PART --out "$BUILD/fabric.v" --model-out "$BUILD/tile_model.v"
  "$F/lvs_equiv" --gold "$BUILD/$top.json" --gold-top $top --gate "$BUILD/fabric.v" --gate-top fabric --placement "$BUILD/placement.json" --gold-json "$BUILD/$top.json" \
    --db "$DB/virtex7" --device xc7vx485t --quiet > "$BUILD/lvs.log" 2>&1 && ok=0 || ok=$?
  tail -12 "$BUILD/lvs.log"; [ $ok = 0 ] || python3 "$HERE/dontcare.py" "$BUILD/$top.json" "$BUILD/lvs.log"
  python3 "$HERE/settings.py" "$BUILD/$top.json" $top "$BUILD/placement.json" "$BUILD/$top.fasm"; python3 "$HERE/lutram.py" "$BUILD/$top.json" $top "$BUILD/placement.json" "$BUILD/$top.fasm"   # what lvs_equiv leaves out
}
flash() { "${OFL:-openFPGALoader}" --cable digilent --freq 15000000 "$BUILD/$top.bit"; }
for s in "${@:-synth gates pnr bit verify}"; do for x in $s; do $x; done; done
