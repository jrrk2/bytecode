# io/comp.ml's code generator, proved in Lean

`phrase_on_rtl` (`../lean/Compiler/Hardware.lean`): take a phrase, `e`, `let x = e` or `let rec f ... = e and ...`, that the code generator
accepts, and code memory holding what it emitted.  When the phrase is called, then after some number of clock cycles **and garbage
collections** the RTL holds a state in which the phrase has returned the value the source means, with the records, the arrays and the
globals as the source says; or, if the source means an exception that the phrase does not handle, the RTL is about to raise it (`Raised`), with the store as the source
says, and with the caller's handler and stack as they were; or, if the phrase never ends, it runs on for ever.  What else can happen is
in `Stopped`: memory runs out (S_OUT_OF_MEMORY), the stack runs out (S_STACK_OVERFLOW), or more than 256 arguments are waiting to be taken,
which the machine's 8-bit extra_args cannot count.  `phrase_must` is the same for the bytecode specification.

| Step | | |
|---|---|---|
| 1 | integers, booleans, variables, operators, `let`, `if`, `&&`, `\|\|`, `;`, `while`, `for`, fields and references that exist already; the whole emitter with its merges | done |
| 2 | functions of any number of arguments, closures, partial and over-application, tail calls, `let rec ... and ...`; collections at any allocation | done |
| 3 | making records and copies of them (`{ r with ... }`), `ref`, tuples, constructors, lists; `match` with nested patterns and `when` | done |
| 4 | `raise`, `try` and handlers, for the predefined exceptions, Division_by_zero and Match_failure included | done |
| 5 | arrays: `[\| ... \|]`, `Array.make`, `length`, `get`, `set`; strings: literals, `String.length`, `s.[i]`, `string_equal`; an index out of bounds | done |

| 6 | strings that are made and changed: `create_bytes`, `bytes_set`, `bytes_get`, `bytes_to_string`, and so `^`, which is a program (`Concat.lean`) | done; the RTL needs `../lean/bytes.patch` and `../lean/bounds.patch`, both applied 2026-12-30 |

`concat_means`: the usual definition of `^`, with its two loops, gives the characters of the one string, then those of the other, in new bytes, and changes nothing that was there.
`bytes_to_string` copies nothing: change the bytes afterwards and the string changes with them.  The theorem covers that too, as OCaml's `Bytes.unsafe_to_string` has it.

Two things that the RTL proof left open are proved here for compiled code: that the heap is well formed (`Sound`) whenever the collector
starts, and that **a program cannot tell that its blocks have moved** (`moved_ok`).

`bytes_get` and `bytes_set` outside the bytes raise Invalid_argument "index out of bounds", like the rest.  `io/comp.ml` still declares them as OCaml's unsafe ones: the RTL does the checking (`../lean/bounds.patch`).

Not covered: floats; the other externals (`vm_io_read`, ...); the tokenizer, the parser and the type checker.  That the checker refuses every program that
`eval` calls `wrong` is not proved.
Stack_overflow and Out_of_memory are raised by the machine itself, and a handler can catch them; the theorem says nothing from there on (`Stopped`).

| `../lean/Compiler/` | |
|---|---|
| `Source.lean` | what programs mean.  Read this one first |
| `Emit.lean` | the emitter, `comp`, `comp_fn`, `comp_pending`, ..., transcribed from `io/comp.ml`; and the limits (`Expr.ok`) |
| `Strings.lean` | how a string is laid out, and that its length, its characters and equality come out right |
| `World.lean` | what the blocks of the heap stand for (`World`, `Ok`), and why a collection does not disturb it |
| `Heap.lean`, `Rel.lean` | a new block, a write; locals, captured variables, frames; `Must`: whatever the collector does |
| `EmitOk.lean`, `CompExt.lean`, `Code.lean` | the emitter is right |
| `Flow.lean`, `Return.lean`, `Apply.lean`, `Calls.lean`, `Close.lean`, `LetRec.lean`, `Cases.lean` | the forms of expression, one by one |
| `Blocks.lean`, `Match.lean`, `Arms.lean` | new blocks; tests and variables of patterns; the arms, one after another or behind one SWITCH |
| `Prims.lean` | arrays and strings: `prim_step` says what each primitive does |
| `Concat.lean` | what `^` means |
| `Exn.lean` | exceptions, `raise`, `try` and its handlers |
| `Main.lean` | every expression (`all_correct`) and every call, however deep (`all_apply`) |
| `Phrase.lean`, `Hardware.lean` | phrases, with the bodies set aside; the RTL |

To trust `phrase_on_rtl`, read `Source.lean`, `Phrase.eval`, `Phrase.ok`, `Called`, `Returned`, `Raised`, `Boot`, `Ok`, `Stopped`, and the RTL proof's `Spec.lean` and `Rtl.lean`.

Conditions: fewer than 256 parameters in a function and arguments in a call, fewer than 65,000 variables captured, fewer than 65,536 fields in a
block and constant constructors in a type, at most 246 constructors with arguments (comp.ml checks that last one since `comp8.patch`), globals in slots 12 to 8190 (comp.ml starts at 2048; 8191 is the machine's), code
addresses below 2^24.  At the start the heap must be well formed, with the twelve predefined exceptions among the image's constants and in globals 0 to 11,
and with the exception that the RTL makes coming out of reset, for an index out of bounds, in global 8191 (`start_ok`, `Boot`; both builds' images, and the RTL's heap after reset, were checked for that); after a phrase, `Returned.ok` and `Ok.grow` say that the next can begin.
A string literal is a global that the compiler fills before it compiles the phrase: `literal_must` proves the four instructions that put it there (`install_literal`), and
`Ctx.lits` says which global holds which text.  If the text there were another one, `eval` would say `wrong`, and the theorem nothing.  The string itself is made by the compiler's own code.
The heap's other blocks, such as the compiler's own data, stand for nothing in the theorem: for those, only the collector's own theorem speaks.

## How it is tied to io/comp.ml and to OCaml

`bash lean/compcheck.sh` checks the proofs, compiles 200,000 random phrases with `io/comp.ml` itself and with `Emit.lean` and compares every word
(82,172 compile, to the same 1,834,530 words; both refuse the rest), then compares what `Source.lean` says random programs mean with what `ocamlc` makes of them
(30,000 with functions, data types, `match`, exceptions, arrays and strings, made and changed ones too: all the same).  On the simulated RTL, with `comp3.patch`, 70 of those with a `match` were typed into the build made by
ocamlc and into the one the compiler made of itself: both gave OCaml's answers for 68 and refused 2 (`type v = V5 of (int * bool)`, one argument that
is a tuple, was read as two arguments until `comp8.patch`).  With exceptions, and `comp4.patch`, 463 random programs in one
session gave OCaml's answers on both builds, but for 5 refused for that same reason and one whose result, -1073741824, is printed as `-,`.  (After 463 the self-compiled
build had no code space left.)  With arrays and strings, and `comp5.patch`, 300 more: OCaml's answers on both builds for 297, and 3 refused for that same reason.
With strings made and changed, and `../lean/bytes.patch`, 70 more: OCaml's answers on both builds for all.
With the index of every byte checked by the RTL (`../lean/bounds.patch`), 90 more, 60 of which end in "index out of bounds": OCaml's answers on both builds for all.
A session with trees and lists that needs four collections gave OCaml's answers on both too.
**Rerun it whenever the code generator changes.**

`a > b` and `a >= b` evaluate `a` first here and `b` first in ocamlc, and `match (a, b) with` evaluates `b` first here and `a` first in ocamlc; OCaml leaves the order open.

## Patches

All eight are applied to `io/comp.ml` and kept as a record.

- `comp.patch` (2026-12-26): eight faults; `failures.txt` lists phrases that were compiled wrongly.
- `comp2.patch` (2026-12-28): (a) the limit of a `for` was compiled with the loop variable in scope, so
  `let count i = (for i = 1 to i do c := !c + 1 done)` counted to 1 whatever `i` was; (b) on a 64-bit host, a negative constant merged with a PUSH lost its top bit,
  so images built on the host and on the board could differ in it.
- `comp3.patch` (2026-12-28), found by the proof: when a `match` becomes one SWITCH, a value whose catch-all arm has a false `when` went on to the next arm, whatever
  that arm's constructor was, and nothing checked it.  After `type t = A | B of int | C of int`, `match B 5 with x when false -> 1 | A -> 2 | B n -> n | C n -> n` gave 2;
  if that next arm has arguments, it can read past the end of the block.  With the patch such a match is compiled as one test after another.
- `comp4.patch` (2026-12-29): the type checker let exceptions pass for strings.  (a) `with e -> ...` gave `e` the type string: `try raise Not_found with e -> raise e`
  was refused, and `with e -> String.length e` read the exception's block as a string and gave -248.  (b) `with Match_failure s -> String.length s` read the
  argument, 0, as a string.  (c) `raise (Failure 3)` was accepted, and its handler read 3 as a string.  (d) So were `raise Failure` and `raise (Not_found 3)`, which the
  handlers for them do not catch.
- `comp5.patch` (2026-12-29): (a) a phrase `let x = e in x` was taken for the definition `let x = e`, and changed `x` for the rest of the session; so was
  `let rec f ... in f`; (b) -1073741824 was printed as `-,`.
- `comp6.patch` (2026-12-29): (a) found by the proof: the last global, 8191, is the machine's, but comp.ml gave it to a definition or a literal like any other,
  and did not stop at the end for literals.  From then on `Array.get a 9` was "uncaught exception" instead of "index out of bounds".  It took some 6,000 definitions and literals in one session or
  image to get there.  (b) `\ddd` in a string was read as the digits: `String.length "\065"` was 3.  (c) `[|-1|]` and `[|!r|]` were syntax errors, unless there was a space after the bar.
  The code that is emitted does not change.
- `comp7.patch` (2026-12-29): floating point, which the proof does not cover.  (a) A literal was not always the nearest double: `1.14` was not `114. /. 100.`, and
  most large powers of ten were off.  Now it is, for any literal (compared with OCaml's `float_of_string` on 224,949).  (b) `0.` and `-0.` shared a slot, so whichever came first stood for both.
  (c) `~-. x` was `0. -. x`, which is 0. for x = 0., not -0.  (d) In an image, `-0.` lost its sign, a number below 2^-1022 came out wrong, and one too large, such as 1e400, never ended.
- `comp8.patch` (2026-12-29): (a) `type t = C of (int * bool)` was read as `C of int * bool`, two arguments, so `let p = (1, true) in C p` and `match v with C p -> ...` were
  refused.  Now it is one argument, a pair.  (b) A type could have more than 246 constructors with arguments, though the tags of blocks end there: with 257, `E257 7` matched `E1 n`.  Now the
  declaration is refused, as OCaml refuses it.  The code that is emitted for a given phrase tree does not change.
