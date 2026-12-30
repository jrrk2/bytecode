#!/bin/bash
# The FPU in simulation against Rocq's SpecFloat: README.md
#   bash sim.sh [N [SEED]]       N random hard cases (1000000)
#   bash sim.sh testfloat GEN    Berkeley TestFloat's level 1 vectors; GEN is its testfloat_gen
set -e -o pipefail
cd "$(dirname "$0")"; mkdir -p build
if [ ! -x build/ref ] || [ spec/ref.ml -nt build/ref ] || [ spec/extract.v -nt build/ref ]; then
  cp spec/extract.v spec/ref.ml build/
  (cd build && coqc extract.v && ocamlfind ocamlopt -w -a -O3 -package zarith -linkpkg sf.mli sf.ml ref.ml -o ref)
fi
verilator --cc --exe --build -O3 -CFLAGS -O2 -Wno-fatal -Wno-WIDTH -Wno-UNOPTFLAT -Wno-DECLFILENAME ../fpu_hardfloat.v ../recode64.v ../hardfloat.v "$PWD/spec/dut.cpp" \
  -o dut --top-module fpu_hardfloat --Mdir build/obj > build/verilator.log 2>&1 || { tail -20 build/verilator.log; exit 1; }
if [ "$1" = testfloat ]; then
  i=0
  for f in add sub mul div sqrt lt le eq; do
    "$2" -level 1 f64_$f 2>/dev/null | awk -v o=$i 'o==4{print o,$1,"0"} o!=4{print o,$1,$2}'; i=$((i+1))
  done | build/ref | build/obj/dut
else
  python3 spec/gen.py "${2:-1}" "${1:-1000000}" | build/ref | build/obj/dut
fi
