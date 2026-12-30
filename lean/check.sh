#!/bin/bash
# check.sh [seeds] [rtl.sv] : 1. check the proofs; 2. run compiled OCaml programs and random ones on the RTL
# (Verilator), on the Lean model and on the specification, and compare: every register the model has a view of on
# every clock cycle, every word of the stack, the globals and the heap at the end of each run (and, between model and
# specification, every 500 instructions).  At each collection the heap must be sound before and after, and the state
# after must be the state before with its blocks moved, as the theorem says.
# The RTL is not changed: if it lacks the collector fixes of gc.patch, a copy with them is used.
# PROTECT=1 checks the RTL with its protected registers and memory parity.  UPSETS=1 (with it) also flips a bit of a protected register in
# three cycles out of four: nothing may show.
# Work files go to $BYTECODE_WORK/lean (default ~/bytecode-work/lean).  $FULL=1 also runs ../coq/coq_fact.ml to its
# end: 33 million cycles, some 10 minutes and 7 GB of traces.
set -euo pipefail
HERE=$(cd "$(dirname "$0")" && pwd); REPO=$(cd "$(dirname "$0")/.." && pwd)
PROTECT=${PROTECT:-0}; UPSETDEFS='+define+VM_UPSET -CFLAGS -DVM_UPSET'
SEEDS=${1:-25}; RTL=${2:-$REPO/ocaml4142_vm_rtl.sv}; RTL=$(cd "$(dirname "$RTL")" && pwd)/$(basename "$RTL")
W=${BYTECODE_WORK:-$HOME/bytecode-work}/lean; mkdir -p "$W"
cd "$HERE"
lake build > "$W/lake.log" 2>&1 || { tail -30 "$W/lake.log"; exit 1; }
if grep -E 'sorry|Lean.ofReduceBool|native' "$W/lake.log"; then echo "a proof is incomplete"; exit 1; fi
echo "proofs: $(grep -c 'depends on axioms' "$W/lake.log") theorems, standard axioms only"
if ! grep -q 'hm_rd_a\[VALUEW-1\]' "$RTL"; then
  mkdir -p "$W/rtl"; cp "$RTL" "$W/rtl/ocaml4142_vm_rtl.sv"; patch -s -p1 -d "$W/rtl" < gc.patch
  RTL=$W/rtl/ocaml4142_vm_rtl.sv; echo "RTL: a copy with gc.patch"
fi
if ! grep -q 'Int_val(accu) > 262139' "$RTL"; then
  mkdir -p "$W/rtl"; [ "$RTL" = "$W/rtl/ocaml4142_vm_rtl.sv" ] || cp "$RTL" "$W/rtl/ocaml4142_vm_rtl.sv"; patch -s -p1 -d "$W/rtl" < bytes.patch
  RTL=$W/rtl/ocaml4142_vm_rtl.sv; echo "RTL: a copy with bytes.patch"
fi
if ! grep -q 'leaves an index outside' "$RTL"; then
  mkdir -p "$W/rtl"; [ "$RTL" = "$W/rtl/ocaml4142_vm_rtl.sv" ] || cp "$RTL" "$W/rtl/ocaml4142_vm_rtl.sv"; patch -s -p1 -d "$W/rtl" < bounds.patch
  RTL=$W/rtl/ocaml4142_vm_rtl.sv; echo "RTL: a copy with bounds.patch"
fi
if ! grep -q 'this machine checks both, as caml_array_set' "$RTL"; then
  mkdir -p "$W/rtl"; [ "$RTL" = "$W/rtl/ocaml4142_vm_rtl.sv" ] || cp "$RTL" "$W/rtl/ocaml4142_vm_rtl.sv"; patch -s -p1 -d "$W/rtl" < vectitem.patch
  RTL=$W/rtl/ocaml4142_vm_rtl.sv; echo "RTL: a copy with vectitem.patch"
fi
verilator --cc --exe --build -j 0 -O3 -Wno-fatal -Wno-lint -Wno-style -Wno-MULTIDRIVEN -Wno-BLKANDNBLK --public-flat-rw \
  -GEXTERNAL_IMAGE=1 -GPROTECT="1'b$PROTECT" +define+SYNTHESIS ${UPSETS:+$UPSETDEFS} -CFLAGS -DPROTECT=$PROTECT -CFLAGS -O2 -CFLAGS -I"$REPO" -I"$REPO" --Mdir "$W/obj" "$RTL" "$HERE/cosim.cpp" > "$W/verilate.log" 2>&1 \
  || { tail -20 "$W/verilate.log"; exit 1; }

cycles=0; instrs=0; gcs=0; dirs=()
run() {  # name [pattern] : the program in $W/name; how it should end
  local d=$W/$1 q
  q=$("$W/obj/Vocaml4142_vm_rtl" "$d" 2>&1 > "$d/rtl.txt")
  upsets=$((${upsets:-0} + $(echo "$q" | awk '{print $2+0}'))); q=${q%% *}
  .lake/build/bin/cosim "$d" "$q" > "$d/model.txt" 2> "$d/model.err" || { cmp -s "$d/rtl.txt" "$d/model.txt" || {
    echo "RTL and model differ on $1:"; diff "$d/rtl.txt" "$d/model.txt" | head -4; }; cat "$d/model.err"; exit 1; }
  cmp -s "$d/rtl.txt" "$d/model.txt" || { echo "RTL and model differ on $1:"; diff "$d/rtl.txt" "$d/model.txt" | head -4; exit 1; }
  [ -z "${2:-}" ] || grep -qE "$2" "$d/model.err" || { echo "$1 was to end in $2:"; cat "$d/model.err"; exit 1; }
  cycles=$((cycles + $(grep -cv '^[shg] ' "$d/rtl.txt"))); instrs=$((instrs + $(cut -d' ' -f1 "$d/model.err"))); gcs=$((gcs + $(cut -d' ' -f3 "$d/model.err"))); dirs+=("$d")
}

# compiled programs: the VM runs OCaml 4.14 bytecode
OCAMLC=
for c in "ocamlc" "opam exec --switch=4.14.2 -- ocamlc"; do
  case $($c -version 2> /dev/null) in 4.14.*) OCAMLC=$c; break ;; esac
done
small() {  # name words name2 : the same program, with little room in each half of the heap
  mkdir -p "$W/$3"; cp "$W/$1"/*.hex "$W/$3/"; echo "$2" > "$W/$3/room.txt"; run "$3" "${4:-[1-9][0-9]* collections}"
}
compile() {  # name file.ml
  mkdir -p "$W/$1"; cp "$2" "$W/$1/$1.ml"
  ( cd "$W/$1"; $OCAMLC -nopervasives "$1.ml" -o "$1.bc"; python3 "$REPO/tools/bc2hex.py" "$1.bc" program.hex; "$W/bc2image" "$1.bc" . ) > "$W/$1.log" 2>&1 \
    || { cat "$W/$1.log"; exit 1; }
}
if [ -n "$OCAMLC" ]; then
  cp "$REPO/tools/bc2image.ml" "$W/"; ( cd "$W"; $OCAMLC -o bc2image bc2image.ml )
  for f in programs/*.ml; do n=$(basename "$f" .ml); compile "$n" "$f"; done
  run calls; run closures; run data; run empty; run fill OUT_OF_MEMORY; run traps UNCAUGHT; run arrays UNCAUGHT; run bytes UNCAUGHT
  small calls 400 calls_s; small closures 300 closures_s; small data 700 data_s; small data 1500 data_m; small empty 900 empty_s; small traps 900 traps_s 'UNCAUGHT [1-9][0-9]* collections'; small arrays 400 arrays_s 'UNCAUGHT [1-9][0-9]* collections'; small bytes 400 bytes_s 'UNCAUGHT [1-9][0-9]* collections'
  if [ "${FULL:-0}" = 1 ]; then                    # coq_fact, its printing taken out
    sed -E -e 's/^type chan$/type chan = int/' -e 's/^external open_out .*/let open_out (x : int) : chan = x/' \
      -e 's/^external output_char .*/let output_char (_ : chan) (_ : char) = ()/' -e 's/^external flush .*/let flush (_ : chan) = ()/' \
      -e 's/^let rec puts_from .*//' -e 's/^let puts s = .*/let puts (_ : string) = ()/' "$REPO/coq/coq_fact.ml" > "$W/fact_quiet.ml"
    compile fact_quiet "$W/fact_quiet.ml"; run fact_quiet '[1-9][0-9]* collections'
  fi
else
  echo "no OCaml 4.14 here: only the random programs are run"
fi

# random programs
for s in $(seq 1 "$SEEDS"); do
  mkdir -p "$W/int$s" "$W/heap$s"
  python3 gen.py "$s" 1500 > "$W/int$s/program.hex"; run "int$s"
  python3 genheap.py "$s" 1200 > "$W/heap$s/program.hex"; run "heap$s"
  small "heap$s" $((60 + s * 71)) "heap${s}_s" 'collections|OUT_OF_MEMORY'
  mkdir -p "$W/trap$s"; python3 gentrap.py "$s" 1500 > "$W/trap$s/program.hex"; run "trap$s" "$([ $((s % 2)) = 1 ] && echo UNCAUGHT || echo OUTSIDE)"
done
for op in 113 114; do                     # division by zero: PUSHCONSTINT 0, PUSHCONSTINT 5, DIVINT or MODINT
  mkdir -p "$W/zero$op"; printf '%08x\n' 108 0 108 5 $op 143 > "$W/zero$op/program.hex"; run "zero$op" UNCAUGHT
done
# each allocating instruction with exactly the room it needs, and with a word less
edge() {  # name words-needed program...
  local n=$1 need=$2; shift 2
  mkdir -p "$W/fits_$n" "$W/full_$n"
  printf '%08x\n' "$@" 143 | sed 's/^ffffffff//' | tee "$W/fits_$n/program.hex" > "$W/full_$n/program.hex"
  echo "$need" > "$W/fits_$n/room.txt"; echo $((need - 1)) > "$W/full_$n/room.txt"
  run "fits_$n" "OUTSIDE 0 collections"; run "full_$n" "OUT_OF_MEMORY|[1-9][0-9]* collections"
}
edge makeblock1 2  104 63 0
edge makeblock2 3  104 104 64 0
edge makevect 4  100 9 102 94 241
edge makevect0 1  100 9 99 94 241
edge create 5  103 15 93 82
edge create0 2  99 93 82
edge makeblock3 4  104 104 104 65 0
edge makeblock 6  104 104 104 104 104 62 5 0
edge atom0 1  58
edge atom 1  59 3
edge pushatom0 1  60
edge pushatom 1  61 3
edge closure 5  104 104 43 2 0
edge closurerec 7  104 44 2 1 0 0
edge grab 8  84 8  41 42 1 103 9 40 2  43 0 -8 104 9 1 33     # CLOSURE (3 words), then one argument of two (5)
echo "cosimulation: $instrs instructions, $gcs collections, $cycles clock cycles, identical; RTL, model and specification agree"
[ "${upsets:-0}" = 0 ] || echo "with $upsets upset bits in the protected registers"
python3 cover.py "${dirs[@]}"
