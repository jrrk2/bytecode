#!/bin/bash
# run.sh [jobs] : proves that the netlist does what lean/VmProof/Rtl.lean says, with that many proofs at a time (default: 2; allow 3 GB each).
# run.sh sim dir... : runs the translated netlist beside the RTL's traces that lean/check.sh leaves in $BYTECODE_WORK/lean.
# VERILATOR=/path/to/verilator (openXC7/verilator, branch dual-rail2) makes the netlist anew from ../../ocaml4142_vm_rtl.sv and checks
# that it is the one kept here, netlist.sv.gz; with UPDATE=1 it replaces it.  Work files go to $BYTECODE_WORK/netlist.
set -euo pipefail
HERE=$(cd "$(dirname "$0")" && pwd); export LEAN_REPO=$(cd "$HERE/.." && pwd); REPO=$(cd "$HERE/../.." && pwd)
W=${BYTECODE_WORK:-$HOME/bytecode-work}/netlist; mkdir -p "$W"
if ! grep -q 'appterm2 => { d with temp_stack_addr' "$LEAN_REPO/VmProof/Rtl.lean"; then      # see README.md, "One line of the model"
  mkdir -p "$W/lean"; ( cd "$LEAN_REPO"; cp -R VmProof Compiler Protect ./*.lean lakefile.toml lake-manifest.json lean-toolchain "$W/lean/"; [ -d "$W/lean/.lake" ] || [ ! -d .lake ] || cp -R .lake "$W/lean/" )
  cp "$REPO/state_rtl_complete.h" "$W/"; patch -s -p2 -d "$W/lean" < "$HERE/model.patch"; export LEAN_REPO=$W/lean; echo "model: a copy with model.patch"
fi
( cd "$LEAN_REPO" && lake build > "$W/lake.log" 2>&1 ) || { tail -30 "$W/lake.log"; exit 1; }
export LEAN_PATH=$W:$(cd "$LEAN_REPO" && lake env printenv LEAN_PATH) PYTHONPATH=$HERE PYTHONDONTWRITEBYTECODE=1
cd "$W"
if [ -n "${VERILATOR:-}" ]; then
  rm -rf vl; mkdir vl; cp "$REPO"/ocaml4142_vm_rtl.sv "$REPO"/ocaml_4142_opcodes.svh "$REPO"/state_rtl_complete.h vl/
  ( cd vl; "$VERILATOR" -Wno-fatal -Wno-USEBEFOREDECL --quiet -Wno-widthtrunc -Wno-widthexpand -Wno-multidriven -Wno-BLKANDNBLK +define+SYNTHESIS -I. \
      -GEXTERNAL_IMAGE=1 --top-module ocaml4142_vm_rtl --struct-only-report --struct-only-output netlist.sv --Mdir obj ocaml4142_vm_rtl.sv > ../verilator.log 2>&1 ) || { tail -20 verilator.log; exit 1; }
  if [ "${UPDATE:-0}" = 1 ]; then gzip -9nc vl/netlist.sv > "$HERE/netlist.sv.gz"; md5sum < vl/ocaml4142_vm_rtl.sv | cut -d' ' -f1 > "$HERE/rtl.md5"; fi
  gzip -dc "$HERE/netlist.sv.gz" | cmp -s - vl/netlist.sv || { echo "Verilator's netlist is not the one kept here (UPDATE=1 takes the new one)"; exit 1; }
  echo "netlist: as Verilator makes it from the RTL now"
elif [ "$( (md5sum < "$REPO/ocaml4142_vm_rtl.sv" 2>/dev/null || md5 -q "$REPO/ocaml4142_vm_rtl.sv") | cut -d' ' -f1)" != "$(cat "$HERE/rtl.md5")" ]; then
  echo "note: ocaml4142_vm_rtl.sv has changed since netlist.sv.gz was made; this proves the netlist kept here"
fi
gzip -dc "$HERE/netlist.sv.gz" > netlist.sv
cp "$HERE"/*.lean .
python3 "$HERE/struct2lean.py" netlist.sv Net.lean
if [ "${1:-}" = sim ]; then
  shift; python3 "$HERE/geneval.py" Net.lean NetEval.lean
  lean -o NetEval.olean -c NetEval.c NetEval.lean; lean -c NetRun.c NetRun.lean
  leanc -O1 -c NetEval.c -o NetEval.o; leanc -O1 -c NetRun.c -o NetRun.o; leanc -o netrun NetRun.o NetEval.o
  exec ./netrun "$@"
fi
for g in genrel genfld gentab genimm states execs genjoin; do python3 "$HERE/$g.py" > "$g.log"; done
rm -f ./*.olean proofs.log
for m in NetPre Net NetLemmas Cat Rel Fld Ite Norm Codes SetImm; do lean -o $m.olean $m.lean > $m.out || { cat $m.out; exit 1; }; done
bash "$HERE/prove.sh" "${1:-2}" proofs.log 1800 S_FETCH_IMM $(grep DECIDE_IMM states.txt) $(grep -v 'DECIDE_IMM\|FETCH_IMM' states.txt; cat execs.txt)
if grep -q FAILED proofs.log; then grep FAILED proofs.log; exit 1; fi
echo "one theorem for each state and each instruction: $(grep -c ' proved ' proofs.log)"
lean -o Join.olean Join.lean > Join.out || { cat Join.out; exit 1; }
lean -o Chip.olean Chip.lean > Chip.out || { cat Chip.out; exit 1; }
if grep -hE 'sorry|ofReduceBool|native' Join.out Chip.out; then echo "a proof is incomplete"; exit 1; fi
cat Chip.out
