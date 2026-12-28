# The bytecode VM's RTL, proved in Lean: 125 of the 149 instructions, and the garbage collector

Two theorems say that `ocaml4142_vm_rtl` and its fetch unit do what the bytecode specification says, for pc, accu, env,
extra_args, trapsp, sp, hp, and every word of the stack, the globals and the heap:

- `program_correct` (`Refine.lean`): any number of instructions, as long as the heap has room.
- `program_with_collections` (`Resume.lean`): any number of instructions **and collections**, unless memory runs out.

The instructions:

    stack      ACC0-7 ACC PUSH PUSHACC0-7 PUSHACC POP ASSIGN
    calls      PUSH_RETADDR APPLY APPLY1-3 APPTERM APPTERM1-3 RETURN GRAB RESTART
    closures   CLOSURE CLOSUREREC ENVACC1-4 ENVACC PUSHENVACC1-4 PUSHENVACC
               OFFSETCLOSUREM3/0/3 OFFSETCLOSURE and their PUSH forms
    blocks     MAKEBLOCK MAKEBLOCK1-3 ATOM0 ATOM PUSHATOM0 PUSHATOM GETFIELD0-3 GETFIELD SETFIELD0-3 SETFIELD
    globals    GETGLOBAL PUSHGETGLOBAL SETGLOBAL GETGLOBALFIELD PUSHGETGLOBALFIELD
    control    BRANCH BRANCHIF BRANCHIFNOT SWITCH CHECK_SIGNALS BEQ BNEQ BLTINT BLEINT BGTINT BGEINT BULTINT BUGEINT
    exceptions PUSHTRAP POPTRAP RAISE RERAISE RAISE_NOTRACE, and Division_by_zero, raised by DIVINT and MODINT
    integers   CONST0-3 CONSTINT PUSHCONST0-3 PUSHCONSTINT BOOLNOT ISINT NEGINT OFFSETINT EQ NEQ LTINT LEINT GTINT GEINT
               ADDINT SUBINT MULINT DIVINT MODINT ANDINT ORINT XORINT LSLINT LSRINT ASRINT

That is every instruction `coq/coq_fact.ml` compiles to, except C calls and STOP.

The collector (`collection_ok`, `Collection.lean`), with `gc.patch`:

- it ends, the copy always fits, and the image's constants are untouched;
- exactly the blocks that can still be reached are kept, each moved to one place, with the same header and fields, and
  every pointer in the registers, the stack, the globals and the heap follows (`Moved`);
- so different blocks stay different and one block stays one (`Moved.apart`);
- S_OUT_OF_MEMORY is reached only if what can be reached and what is needed do not fit in one half;
- the heap can be collected again afterwards (`moved_sound`), and the interrupted instruction is carried out
  (`instruction_after_collection`).

Also `uncaught_correct`: an exception for which there is no handler stops the machine, with the exception in accu.

| File | |
|---|---|
| `Spec.lean` | what the instructions mean, after interp.c.  Read this one, and `Moved`: the theorems are only as good as they are |
| `Rtl.lean` | the RTL's registers and states, one `cycle` per clock edge, transcribed by hand |
| `Enc.lean`, `Arith.lean`, `Div.lean` | how values are held in words, the datapath, the 32-cycle divider |
| `Steps.lean` | following the machine whatever its fetch unit is doing; fetch and decode |
| `Stack.lean`, `Ints.lean`, `Loops.lean`, `Alloc.lean`, `Closures.lean`, `Refine.lean` | the instructions |
| `Copy.lean` | Cheney's algorithm without the clock: where blocks go, and what memory holds meanwhile |
| `Forward.lean`, `Follow.lean`, `Collect.lean`, `Roots.lean`, `Collection.lean` | the collector's states |
| `Resume.lean` | programs with collections |
| `gc.patch` | the two fixes to the collector, applied to `../ocaml4142_vm_rtl.sv` on 2026-12-26; kept as a record |
| `check.sh` | checks the proofs, then compares the real RTL (Verilator), `Rtl.lean` and `Spec.lean` |

`bash lean/check.sh` needs Lean 4.33.0 (elan), Verilator, and OCaml 4.14 for the compiled test programs.
No `sorry`, no `native_decide`.

## Bugs found on the way

1. **BEQ and BNEQ on a block** (fixed in the RTL, 2026-12-26).  They compared a pointer with the constant as if it were an
   integer, so `B 3 == C192` was true when `B 3` was at heap word 96.  `beq_before_fix_wrong`.
2. **Empty blocks** (`gc.patch`, applied 2026-12-26).  An empty block such as `[||]` was copied again for every reference to it.  So
   `a == a'` could become false in a collection, and live data could grow past its half: 8,400 list cells holding seven
   references each to one `[||]`, 75,619 live words of 131,023, overwrote the image's constants and raised
   Out_of_memory.  ocamlrun runs the same program normally.  The fix leaves the new address in the old header.
3. **Blocks of 65,535 words** (`gc.patch`, applied 2026-12-26).  With DEBUG_TRACE on, as it is by default, a collection never ended if a block of the
   largest size was live, for example `Array.make 65535 0`: the self-check's 16-bit counter cannot pass its size.
   The fix is one more bit.

To undo 2 and 3: `patch -R -p1 < lean/gc.patch` in the repository's root.

The proof of the compiler `io/comp.ml` (so far without exceptions and arrays), which joins this one, is in `Compiler/`: see
`../compiler/README.md`.  For the code it compiles, two things left open below are proved there: the heap stays well formed, and no
program can tell that its blocks have moved.

## What it does not say

- `Rtl.lean` is a transcription, tied to the RTL by testing: compiled OCaml programs, random ones, small heaps that force
  collections, and each allocating instruction with exactly the room it needs and a word less, compared on every
  clock cycle and in every word of memory (48 million cycles and 136 collections with FULL=1 and 25 seeds, all of
  `coq_fact` included).  All 47 planted RTL bugs were caught (29 in the instructions, 18 in
  the collector), after six that got through at first led to better programs.
  **Rerun check.sh whenever the RTL changes.**
- Conditions: pc inside the program, sp at least 256 (the overflow margin), and operands of the right kind.  The
  specification stops ("stuck") where OCaml defines nothing, and where this machine has limits: 256 arguments pending,
  blocks of 65535 words, 255 functions in one `let rec`.
- `program_with_collections` assumes that the heap is well formed (`Sound`) at each collection.  That the collector keeps it
  so is proved; that the instructions do is not, only checked at every collection of every test run.
- A collection moves blocks, so the program goes on from a state equal to the old one up to addresses.  That no
  instruction can tell the difference is not proved.
- Not covered: the exceptions that the hardware raises by itself (Stack_overflow, Out_of_memory, an index out of bounds), C calls (which can also start
  a collection), floats, strings and arrays, ULTINT, UGEINT, OFFSETREF, VECTLENGTH, the order of two blocks (EQ and NEQ on them are covered).
- The memories are ideal: a read returns the last write.
- With `PROTECT` the RTL also has check bits, which `Rtl.lean` does not: `PROTECT=1 bash check.sh` compares that RTL with the same model.  See `../docs/PROTECTION.md`.
