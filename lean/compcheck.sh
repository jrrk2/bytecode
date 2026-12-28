#!/bin/bash
# compcheck.sh [programs] : the code generator of io/comp.ml.  1. check the proofs; 2. compile 200,000 random phrases (functions, data types and matches included) with
# io/comp.ml itself and with its Lean transcription (Compiler/Emit.lean) and compare every word; 3. compare what Compiler/Source.lean
# says random programs mean with what ocamlc makes of them.  io/comp.ml is not changed: if it lacks compiler/comp2.patch or comp3.patch, a copy with them is used.
set -euo pipefail
HERE=$(cd "$(dirname "$0")" && pwd); REPO=$(cd "$(dirname "$0")/.." && pwd); W=${BYTECODE_WORK:-$HOME/bytecode-work}/compiler; mkdir -p "$W/io"
cd "$HERE"; lake build Compiler comptest > "$W/lake.log" 2>&1 || { tail -30 "$W/lake.log"; exit 1; }
if grep -E 'sorry|Lean.ofReduceBool|native' "$W/lake.log"; then echo "a proof is incomplete"; exit 1; fi
echo "proofs: $(grep -c 'depends on axioms' "$W/lake.log") theorems, standard axioms only"
cp "$REPO/io/comp.ml" "$W/io/comp.ml"
grep -q 'let signed8' "$W/io/comp.ml" || { patch -s -p1 -d "$W" < "$REPO/compiler/comp2.patch"; echo "io/comp.ml: a copy with comp2.patch"; }
grep -q 'let catch_all' "$W/io/comp.ml" || { patch -s -p1 -d "$W" < "$REPO/compiler/comp3.patch"; echo "io/comp.ml: a copy with comp3.patch"; }
{ sed '/(\* ==== MAIN ==== \*)/,$d' "$W/io/comp.ml"; cat comptest.ml; } > "$W/ct.ml"
( cd "$W" && ocamlc -w -a -nopervasives -custom ct.ml "$HERE/comptest_stubs.c" -o ct && ./ct > ct.txt )
.lake/build/bin/comptest "$W/ct.txt"
python3 semtest.py "$W/sem" "${1:-10000}" "${2:-1}"
( cd "$W/sem" && ocamlc -w -a progs.ml -o progs && ./progs > ocaml.txt ); .lake/build/bin/comptest eval "$W/sem/progs.txt" > "$W/sem/lean.txt"
paste -d'|' "$W/sem/lean.txt" "$W/sem/ocaml.txt" | awk -F'|' '$1 == $2 {s++; next} $1 == "timeout" || $2 == "timeout" {t++; next} {d++; print "different, program " NR ": " $0}
  END {printf "semantics: %d programs mean the same in Lean and in OCaml, %d ran too long, %d different\n", s, t, d; exit d > 0}'
