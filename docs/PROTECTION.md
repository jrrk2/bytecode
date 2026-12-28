# Upsets: protected registers, memory parity, dual rail

Three layers, each usable alone.

| Layer | Where | One wrong bit | More |
|---|---|---|---|
| Protected registers | `PROTECT` parameter of `ocaml4142_vm_rtl` | corrected on the next clock | two in one register: the machine stops |
| Memory parity | the same parameter; bits 34:32 of each stack, heap and globals word | the machine stops when the word is read | two or three neighbours: the same; other pairs may pass |
| Dual rail | Verilator's `--map-only-dual-rail` (branch `dual-rail`) | flagged on `rails` | any number in one rail: flagged |

`PROTECT` is off by default, and then nothing changes.

## Protected registers

The 20 registers a program or a collection lives in for longer than an instruction: pc accu env extra_args sp trapsp hp state oo_id, and
heap_lo gc_semi from_lo to_lo hp_limit gc_free gc_scan gc_scan_size gc_i gc_j gc_phase.  Register `X` is kept as `X_q` with check bits `X_c`
(Hsiao's code, 7 bits) and rewritten, corrected, on every clock.  `ecc_fixed` is high in a cycle that corrects something; `ecc_stopped` stays
high once something is beyond repair, and the machine does nothing more until reset.

The state machine assigns `X_d = ...` where it had `X <= ...`.  **Do the same in new code**: an `X <= ...` for a protected
register is a second driver.

## Memory parity

Uses the spare bits of a 36-bit block RAM word; bit 35 is the collector's.  It detects and cannot correct.  A word of zeros is valid, so unwritten memory passes.
Images loaded through the load port or with `+heap=` get their parity on the way in.  **An image put straight into the bitstream (HEAP_INIT, `tools/preload.py`) does not**: with
`PROTECT` it must be packed first, as `mem_pack` does.  The code memory is outside the VM and is not covered.

## Dual rail

    verilator ... --map-only-output top.json --map-only-dual-rail --struct-only-blackbox DUAL_RAIL_ERROR

with one instance of `DUAL_RAIL_ERROR(clk, clear, rails)` whose `rails` is read by something; `2'b01` is good.
`--map-only-dual-rail-single-bram` keeps one copy of each block RAM and compares what is written to it instead: use it with `PROTECT`.

Not covered: the clock, IO, the first flip-flop of a synchronizer, and a configuration upset that shorts one rail to the other.  Nothing keeps the rails
apart in placement yet; the cells carry an attribute `DUAL_RAIL` (1, 2, check, single) for that.

## Checks

- `lean/Protect/Ecc.lean`: one wrong bit is put right, two are always noticed; what the parity catches.  `lean/Protect/DualRail.lean`: the rails agree for ever if
  nothing is wrong, and where they agree neither can be wrong because of faults in one of them.  Both are about the rules, transcribed by hand, not about the RTL or the C++.
- `PROTECT=1 UPSETS=1 bash lean/check.sh`: the RTL against the Lean model on every clock, with a bit of a protected register flipped in three cycles out of four.
- `tools/netsim/faults.cpp single.json dual.json top cycles trials`: a mapped netlist with and without the second rail, then with faults in its cells.  `vmtop.sv` is the VM with small memories.
