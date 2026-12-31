# The netlist does what the model says

`../VmProof/Rtl.lean` is a model of `ocaml4142_vm_rtl.sv` written by hand, and until now what tied the two together was co-simulation
(`../check.sh`). Here the tie is a proof, for every state, every instruction and every input: the netlist that Verilator makes from the RTL,
and hands to ABC, does on each clock edge what the model says.

    ./run.sh 4                                     # four proofs at a time; allow 3 GB for each
    VERILATOR=/path/to/verilator ./run.sh 4        # and first check that netlist.sv.gz is what Verilator makes from the RTL now
    ./run.sh sim ~/bytecode-work/lean/{empty,int1} # run the translated netlist beside the RTL's traces that ../check.sh leaves

## The theorems (`Chip.lean`)

| | |
|---|---|
| `step` (in the generated `Join.lean`) | One clock edge: if the netlist is in the state that the model `r` says, then after the edge it is in the state that the model says comes next. |
| `follows` | So, started together, they stay together, on every cycle, until the machine stops. |
| `program_on_netlist` | If the specification of OCaml's bytecode goes from `s` to `s'` in `k` instructions, the netlist goes from holding `s` to holding `s'`: registers, stack, globals and heap. (`program_correct`, carried down.) |
| `uncaught_on_netlist` | An exception without a handler: the netlist halts with it in the accumulator. |
| `phrase_on_netlist` | `phrase_on_rtl`, carried down: a phrase of OCaml that comp.ml's code generator accepts does on the netlist what it means. |

They use Lean's three standard axioms and nothing else: no `sorry`, no `native_decide`, no `bv_decide`.

## What the netlist is

`verilator --struct-only-output`, from the `dual-rail2` branch of openXC7/verilator: the text that its ABC pass parses. It is made with
`+define+SYNTHESIS -GEXTERNAL_IMAGE=1`, and the sizes left as they are (stack 2^15, heap 2^18, globals 2^13), as `fpga/vc707-ethmin` has them.
`netlist.sv.gz` is that text, and `rtl.md5` the RTL it came from. 7,000 nets, 121 registers and 3 memories.

## What is assumed

- **Reset and loading are over** (`Run`): the proofs start at the first fetch, with the registers for an opcode and for a state holding the code of one (`Sane`).
- **The fetch unit** is outside the netlist, and is described in `Chip`: a synchronous memory and the address its output came from.
- **The paths that the model leaves out**: the floating-point unit, and the C primitives not in `Rtl.lean`. The model's state for them is OUTSIDE.
  Nothing is said of what the netlist does there, and `Runs` has no such step.
- `PROTECT` is off, as it is on the board.

## What is trusted

- **`struct2lean.py`**, 180 lines, which reads the netlist into Lean. It stops at anything it does not know. `run.sh sim` tests it: the same terms, run
  on programs beside the real RTL, every register in the trace on every cycle and every word of memory at the end.
- **The cells**: that `mux2`, `adder`, `dff_en` and the rest are what `struct2lean.py` says they are, the memories read-before-write among them. ABC and the mapping to
  block RAM have to agree with it.
- Lean's kernel.

Verilator's front end is *not* trusted for this: if it misread the RTL in a way that mattered, the netlist would not do what the model says. What comes after
is not covered either: ABC's mapping. (From the mapped netlist to the layout there is `fasm2netlist`.)

## One line of the model

APPTERM2 and APPTERM3 also store `sp` in `temp_stack_addr`, where nothing reads it before it is written again. `Rtl.lean` left that out. It is the only register
where the two disagreed, and it makes no difference to a program; but a theorem about every register needs it. `model.patch` adds it (two lines, and every
proof of `lean/` goes through as before). If `Rtl.lean` does not have it, `run.sh` works on a copy that does, in `$BYTECODE_WORK/netlist/lean`.

## Tried with faults

Each put in the RTL, and the netlist made from that: `<=` for `<` in the stack margin (S_FETCH), a word too few for a copied block (S_GC_MARK), `>` for `>=` in the
bound of an array (S_ARRBOUND_GET), and an arithmetic shift for LSRINT (opcode 119). The proof of each of those then fails, and the proofs of S_DONE and LSLINT, which
have nothing to do with them, do not.

## How it works

Everything but the files listed here is generated, in `$BYTECODE_WORK/netlist`.

| | |
|---|---|
| `struct2lean.py` | the netlist, as `Net.lean`: a definition for each net, and `next` for a clock edge |
| `geneval.py`, `NetRun.lean` | the same terms evaluated in order, to run them |
| `genrel.py` | `Rel.lean`: which register of the netlist is which of the model (102 equations) |
| `NetLemmas.lean`, `Cat.lean`, `Norm.lean`, `genfld.py`, `gentab.py`, `genimm.py` | rewriting both sides to one form |
| `recipe.py`, `states.py`, `execs.py` | a proof for each state, and for each opcode in S_EXEC |
| `prove.sh`, `genjoin.py` | check them, and join them into `step` |
| `Chip.lean` | the theorems above |

It takes about three and a half hours of processor time, so just over an hour and a half with two at a time and enough memory.

If a proof fails after a change to the RTL, its `.out` file has the registers for which netlist and model differ, and in which case; or it runs out of time (half an hour).
