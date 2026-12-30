# The FPU against IEEE 754

| operation | for every input (`prove.py`) | by simulation (`sim.sh`) |
|---|---|---|
| recoding, `lt` `le` `eq`, `of_int` `to_int`, `neg` `abs` | proved | |
| `add`, `sub` | proved: 323 questions, by how far apart the exponents are, and `sub` is `add` of -b | no difference |
| `mul` | proved, in two steps: below | no difference |
| `div`, `sqrt` | proved: each clock by the solver, what the clocks add up to in Lean (`DivSqrt.lean`) | no difference |
| the state machine | proved for all twelve operations: the right answer, `done` for one clock and not before, ready again | |

Simulation (2026-12-29): 326,016 TestFloat vectors and 10 million random hard cases.  Any NaN counts as equal to any other.

    python3 prove.py conv cmp sub mul     the pieces, but for addition: seconds
    python3 prove.py whole div sqrt       the FPU as it is, with its registers: about four minutes
    python3 prove.py                      everything: about an hour on two cores
    lean DivSqrt.lean                     the rest of division and square root; it needs nothing but Lean (tried with 4.33.0)
    bash sim.sh 1000000                   random hard cases against SpecFloat
    bash sim.sh testfloat GEN             TestFloat's vectors; GEN is Berkeley's testfloat_gen

`prove.py` needs yosys (or `pip install yowasp-yosys`) and `pip install bitwuzla`; the simulation needs verilator, Rocq (tried with 8.18) and zarith.
It works on the RTL as it is: change the FPU and run it again.

## How

yosys makes SMT-LIB out of the Verilog, and Bitwuzla looks for an input where the answer is not the one of SMT-LIB's own theory of floating point.  Not finding one is a proof.

**Multiplication** would be too hard with a 53-bit multiplier in the question, so the product of the two significands is cut out and may be *any* 106-bit number from 2^104 up.
`mul_rounded`: whatever it is, what comes out is prod * 2^(Ea + Eb - 2*2048 - 104), rounded once, to nearest, ties to even (binary128 holds that number exactly).
`mul_significands`: what the core multiplies is 1.f of the two recoded numbers.  `mul_recoded_value`: a number recoded as E and f is 1.f * 2^(E-2048).
Zeros, infinities and NaNs: `mul_special` and `mul_zero_significand`.  The last step, that the product of the two numbers is the product of the significands times the power of two, is not
given to the solver: it is only (m * 2^i) * (n * 2^j) = m n * 2^(i+j).

**The state machine** (`whole.v`, `whole_*`).  `whole_reset`: one clock of reset makes the FPU ready.  Ready, and without `start`, it stays ready and keeps its answer (`whole_waits`).
From ready, with `start`: the answer comes after exactly 3 clocks, or 7 for `add`, `sub` and `mul`, and the FPU is ready again.  For `add`, `sub` and `mul` the answer is said to be that of the
pieces, which the other questions are about.  Whatever is on the inputs in the meantime does not matter.

**Division and square root** take up to 60 clocks, too many for one question.  In three:

- `*_enter`: four clocks after `start` the divider's registers are as `divEnter` and `sqrtEnter` of `DivSqrt.lean` say.
- `*_step`: one clock does what `divStep` and `sqrtStep` say.
- `*_finish`: once the counter is 1, the answer comes two clocks later, and it is X, with a last bit for whether there is a remainder, times the right power of two, rounded once.

Lean has the rest, by induction over the clocks: it does get to 1, X is then the quotient or the root cut off (`2^53 <= X`, which `*_finish` needs), and rounding X with that last bit gives what
rounding the exact quotient or root does.  Zeros, infinities, NaNs and roots of negative numbers take 6 clocks: `div_special`, `sqrt_special`.

**Simulation** compares with `SpecFloat` of Rocq's standard library, run as extracted code.  Flocq proves that model equal to its own IEEE 754 operations; that proof was not run again here.

## What is trusted, and what is not said

- yosys's reading of the Verilog, and Bitwuzla.  No proof object is checked by anything else.
- SMT-LIB's definition of IEEE 754, not Flocq's.
- That `*_enter`, `*_step` and `*_finish` in `prove.py` say the same as `divEnter`, `divStep`, `cut` and so on in `DivSqrt.lean`.  They were written side by side, and nothing compares them.
  Nor is the last link formal: that a / b is A / B * 2^(Ea-Eb), and the root of a that of A or 2A times a power of two.
- `start` while the FPU is busy is ignored, and operations 12 to 15, which nothing uses, are not looked at.
- NaN payloads and signs, the exception flags (not connected), and the other rounding modes (never used).

24 bugs planted in the RTL, one at a time, were each found by the solver: nine in the pieces, five of them in HardFloat's rounding; nine in the divider; six in the state machine.

`main_rtl.patch`, applied and kept as a record: the simulator does these operations with the host's doubles, not with this FPU, and gave 0 for `int_of_float 2147483647.5`, where the FPU
truncates as OCaml does.
