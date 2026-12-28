# A proved evaluator on the bytecode VM

    Stlc.v, Evaluator.v --rocq--> coq_fact.ml --ocamlc--> bytecode --tools/--> coq_fact.img --> the VM

`bash coq/build.sh` does all of it and runs the result in Verilator.  This replaces the thesis's back end
(patched ocamlopt, behavioural Verilog, Amber-derived core).

## Setup

Rocq 9.3.1, on OCaml **4.14**: the VM runs 4.14 bytecode, and OCaml 5 writes a different format.  One switch does both:

    opam switch create rocq-9.3.1 ocaml-base-compiler.4.14.2
    eval $(opam env --switch=rocq-9.3.1 --set-switch)
    opam install rocq-core.9.3.1 rocq-stdlib

build.sh stops if `ocamlc` is not 4.14.  Without `rocq` it uses the `coq_fact.ml` kept here.  9.3.1 fixes several
soundness bugs in the proof checker, so prefer it to earlier versions.  The files no longer build with Coq 8.

## RTL patches

`../ocaml4142_vm_rtl.sv` has both patches kept here applied (2026-12-25).  **A bitstream built before that
needs rebuilding**: without `ISINT` this program hangs the board.  build.sh still patches a copy if it is given an
older RTL.  `vm_rtl.patch`:

- `ISINT` had no arm.  ocamlc emits it for a match on a type like Coq's `Z`; without it the VM traps and
  the board hangs.  `check_prims.py` does not see this, because it checks C calls and not opcodes.
- `sp += n` in the C_CALL arms becomes `sp <= sp + n`.  Verilator 5.020 loses the blocking form (5.054 does not).

`lsr.patch`, on top of it: `LSRINT` shifted arithmetically, so `(-2) lsr 1` came out negative.

| File | |
|---|---|
| `Stlc.v` | the language, its semantics and type safety |
| `Evaluator.v` | the evaluator and its proofs |
| `Original.v` | the thesis's evaluator and the counterexamples to it |
| `Audit.v` | prints the axioms used: none |
| `main.ml` | printing and tests, handwritten and unproved |
| `coq_fact.ml` | generated: the extracted code plus `main.ml` |
| `sim.cpp` | quick simulation, no trace |

What is proved stops at `Evaluator.v`.  Extraction, ocamlc, `bc2image` and the RTL are trusted and tested.
Do not map Rocq's `Z` to `int` in `Extract.v`: the VM's int is 31 bits and wraps.
The RTL's instructions, all that this program uses but C calls and STOP, and its collector are proved separately, in `../lean`.
