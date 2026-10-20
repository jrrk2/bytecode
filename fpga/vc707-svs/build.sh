#!/bin/bash
# OCaml bytecode VM on the VC707 through the verilator structural backend:
# verilator --map-only-output (libabc LUT mapping inside verilator) ->
# nextpnr-himbaechel (xc7-bitstream-tools) -> .bit.
#   ./build.sh            # verilator -> nextpnr-himbaechel -> .bit   (~2 min)
#   ./build.sh flash      # program the board (Digilent JTAG), then read the UART:
#                         #   stty -F /dev/ttyUSB2 115200 raw -echo; cat /dev/ttyUSB2
#   ./build.sh svs        # the older OCaml SVS recipe path (recipes/bytecode_vm_vc707.lua)
# Before flashing a changed design, simulate the mapped JSON (yosys read_json;
# write_verilog -noattr, with the Vivado unisim RAMB36E1): see
# System-Verilog-suite/doc/VERILATOR_STRUCT_BACKEND.md "Verifying the mapped netlist".
set -e
HERE=$(cd "$(dirname "$0")" && pwd)
REPO=$(cd "$HERE/../.." && pwd)
SUITE=${SUITE:-$HOME/System-Verilog-suite}
VL=${VL:-$HOME/verilator}
XTOOLS=${XTOOLS:-$HOME/xc7-bitstream-tools}
BUILD=${BUILD:-$HOME/bytecode-work/vc707-svs}
top=vc707_vm_top
mkdir -p "$BUILD"
export VERILATOR_ROOT=$VL
if [ "${1:-}" = flash ]; then
    exec "$HOME/openFPGALoader/build/openFPGALoader" --cable digilent --freq 15000000 "$BUILD/$top.bit"
fi
cd "$HERE"
if [ "${1:-}" = svs ]; then
    "$VL/bin/verilator" -Wno-fatal --quiet --Wno-widthtrunc --Wno-widthexpand --Wno-multidriven \
        --Wno-BLKANDNBLK +define+SYNTHESIS -I"$REPO" -I"$REPO/rtl_instructions" -I"$HERE" \
        --top-module vc707_vm_core --struct-only-output "$BUILD/core_struct.sv" --bir-only-output "$BUILD/core_bir.json" --Mdir "$BUILD/obj" \
        vc707_vm_core.v "$REPO/ocaml4142_vm_rtl.sv" simpleuart.v
    cd "$SUITE"
    eval "$(opam env --switch=5.3.0 --set-switch 2>/dev/null)" || true
    MEM_INIT_DIR=$HERE MEMLOWER_FPGA=1 LUTCOVER_BACKEND=${LUTCOVER_BACKEND:-abc} SVS_ABC=${SVS_ABC:-$XTOOLS/yosys/yosys-abc} \
        BUILD=$BUILD ./_build/default/sv_suite.exe script recipes/bytecode_vm_vc707.lua
    exit
fi
# 1. Verilator: elaborate, lower to a primitive netlist, LUT-map with libabc,
#    emit yosys-JSON (plus the structural netlist for simulation/equivalence).
#    Run here so the $readmemh images (program/heap/globals.hex) resolve.
"$VL/bin/verilator" -Wno-fatal --quiet --Wno-widthtrunc --Wno-widthexpand --Wno-multidriven \
    --Wno-BLKANDNBLK +define+SYNTHESIS -I"$REPO" -I"$REPO/rtl_instructions" -I"$HERE" \
    --top-module $top --struct-only-report \
    --struct-only-blackbox IBUFDS --struct-only-blackbox IBUF --struct-only-blackbox OBUF --struct-only-blackbox BUFG \
    --map-only-output "$BUILD/$top.json" --struct-only-output "$BUILD/${top}_struct.sv" --Mdir "$BUILD/obj" \
    vc707_vm_core.v "$REPO/ocaml4142_vm_rtl.sv" simpleuart.v vc707_vm_top.v xil_stubs.v
# 2. nextpnr-himbaechel: place and route against the flat per-pin XDC.
"$XTOOLS/build/nextpnr-himbaechel" --device xc7vx485tffg1761-2 -o xdc="$HERE/vc707_flat.xdc" --json "$BUILD/$top.json" \
    -o fasm="$BUILD/$top.fasm" -o placement="$BUILD/${top}_placement.json" --router router2 --placer-heap-timingweight 60 \
    > "$BUILD/nextpnr.log" 2>&1 || { tail -20 "$BUILD/nextpnr.log"; exit 1; }
grep -E "Max frequency|routing" "$BUILD/nextpnr.log" | tail -3
# 3. FASM -> bitstream (prjxray database; the pinned revision is not installed).
( cd "$XTOOLS" && make vc707 PRJXRAY_DB_UNPINNED=1 VC707_FASM="$BUILD/$top.fasm" VC707_OUT="$BUILD/$top.bit" > "$BUILD/convert.log" 2>&1 ) \
    || { tail -5 "$BUILD/convert.log"; exit 1; }
ls -la "$BUILD/$top.bit"
echo "flash: $0 flash"
