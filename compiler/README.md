# io/comp.ml's code generator, proved in Lean: steps 1 to 3

`phrase_on_rtl` (`../lean/Compiler/Hardware.lean`): take a phrase, `e`, `let x = e` or `let rec f ... = e and ...`, that the code generator
accepts, and code memory holding what it emitted.  When the phrase is called, then after some number of clock cycles **and garbage
collections** the RTL holds a state in which the phrase has returned the value the source means, with the records and the
globals as the source says; or it is at the division that raises Division_by_zero (`DivZero`), or at the RAISE of Match_failure (`Failed`); or, if the phrase never ends, it runs on for ever.  The exceptions are
in `Stopped`: memory runs out (S_OUT_OF_MEMORY), the stack runs out (S_STACK_OVERFLOW), or more than 256 arguments are waiting to be taken,
which the machine's 8-bit extra_args cannot count.  `phrase_must` is the same for the bytecode specification.

| Step | | |
|---|---|---|
| 1 | integers, booleans, variables, operators, `let`, `if`, `&&`, `\|\|`, `;`, `while`, `for`, fields and references that exist already; the whole emitter with its merges | done |
| 2 | functions of any number of arguments, closures, partial and over-application, tail calls, `let rec ... and ...`; collections at any allocation | done |
| 3 | making records and copies of them (`{ r with ... }`), `ref`, tuples, constructors, lists; `match` with nested patterns and `when` | done |
| 4 | exceptions and `try`; arrays | the machine's part, handlers and raising, is proved (`../lean/VmProof/`); the compiler's is not yet |

Two things that the RTL proof left open are proved here for compiled code: that the heap is well formed (`Sound`) whenever the collector
starts, and that **a program cannot tell that its blocks have moved** (`moved_ok`).

Not covered: step 4, floats, strings, externals; the tokenizer, the parser and the type checker.  That the checker refuses every program that
`eval` calls `wrong` is not proved.  That a handler catches Division_by_zero or Match_failure is not proved.

| `../lean/Compiler/` | |
|---|---|
| `Source.lean` | what programs mean.  Read this one first |
| `Emit.lean` | the emitter, `comp`, `comp_fn`, `comp_pending`, ..., transcribed from `io/comp.ml`; and the limits (`Expr.ok`) |
| `World.lean` | what the blocks of the heap stand for (`World`, `Ok`), and why a collection does not disturb it |
| `Heap.lean`, `Rel.lean` | a new block, a write; locals, captured variables, frames; `Must`: whatever the collector does |
| `EmitOk.lean`, `CompExt.lean`, `Code.lean` | the emitter is right |
| `Flow.lean`, `Return.lean`, `Apply.lean`, `Calls.lean`, `Close.lean`, `LetRec.lean`, `Cases.lean` | the forms of expression, one by one |
| `Blocks.lean`, `Match.lean`, `Arms.lean` | new blocks; tests and variables of patterns; the arms, one after another or behind one SWITCH |
| `Main.lean` | every expression (`all_correct`) and every call, however deep (`all_apply`) |
| `Phrase.lean`, `Hardware.lean` | phrases, with the bodies set aside; the RTL |

To trust `phrase_on_rtl`, read `Source.lean`, `Phrase.eval`, `Phrase.ok`, `Called`, `Returned`, `DivZero`, `Failed`, `Ok`, `Stopped`, and the RTL proof's `Spec.lean` and `Rtl.lean`.

Conditions: fewer than 256 parameters in a function and arguments in a call, fewer than 65,000 variables captured, fewer than 65,536 fields in a
block and constant constructors in a type, at most 246 constructors with arguments (comp.ml does not check that last one), globals below slot 8192, code
addresses below 2^24.  At the start the heap must be well formed (`start_ok`); after a phrase, `Returned.ok` and `Ok.grow` say that the next can begin.
The heap's other blocks, such as the compiler's own data, stand for nothing in the theorem: for those, only the collector's own theorem speaks.

## How it is tied to io/comp.ml and to OCaml

`bash lean/compcheck.sh` checks the proofs, compiles 200,000 random phrases with `io/comp.ml` itself and with `Emit.lean` and compares every word
(69,526 compile, to the same 1,552,555 words; both refuse the rest), then compares what `Source.lean` says random programs mean with what `ocamlc` makes of them
(48,000 with functions, data types and `match`: all the same).  On the simulated RTL, with `comp3.patch`, 70 of those with a `match` were typed into the build made by
ocamlc and into the one the compiler made of itself: both gave OCaml's answers for 68 and refused 2 (`type v = V5 of (int * bool)`, one argument that
is a tuple, is read as two arguments).  A session with trees and lists that needs four collections gave OCaml's answers on both too.
**Rerun it whenever the code generator changes.**

`a > b` and `a >= b` evaluate `a` first here and `b` first in ocamlc, and `match (a, b) with` evaluates `b` first here and `a` first in ocamlc; OCaml leaves the order open.

## Patches

All three are applied to `io/comp.ml`; they are kept as a record.

- `comp.patch` (2026-12-26): eight faults; `failures.txt` lists phrases that were compiled wrongly.
- `comp2.patch` (2026-12-28): (a) the limit of a `for` was compiled with the loop variable in scope, so
  `let count i = (for i = 1 to i do c := !c + 1 done)` counted to 1 whatever `i` was; (b) on a 64-bit host, a negative constant merged with a PUSH lost its top bit,
  so images built on the host and on the board could differ in it.
- `comp3.patch` (2026-12-28), found by the proof: when a `match` becomes one SWITCH, a value whose catch-all arm has a false `when` went on to the next arm, whatever
  that arm's constructor was, and nothing checked it.  After `type t = A | B of int | C of int`, `match B 5 with x when false -> 1 | A -> 2 | B n -> n | C n -> n` gave 2;
  if that next arm has arguments, it can read past the end of the block.  With the patch such a match is compiled as one test after another.
