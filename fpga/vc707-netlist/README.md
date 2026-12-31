# VC707 bitstream of the proved netlist

`vc707_vm_top.bit` holds the OCaml VM netlist that `lean/netlist` proves, running `fact.ml` at 12.5 MHz. `build.sh synth` stops if the VM in the build differs from `lean/netlist/netlist.sv.gz` in anything but its module name.

    build.sh                    # synth gates pnr bit verify
    build.sh sim                # the RTL of the whole board top, in simulation
    PROG=../../test_gc.ml build.sh
    build.sh flash              # openFPGALoader, Digilent cable; the serial port is 115200 8N1

Set `VL` (Verilator, branch dual-rail2), `XTOOLS` (xc7-bitstream-tools, built with the xc7vx485t chipdb) and, if you like, `BUILD`.

## What differs from vc707-svs

Only `vc707_vm_core.v`, the logic around the VM:

- The VM keeps its default sizes. They are the ones that were proved.
- The code ROM is read on the clock, and each word comes with the address it was read from, as `Chip` in `lean/netlist/Chip.lean` says.
- The loader writes all 8192 globals.

## What is checked, and how

| Step | Check |
|---|---|
| ML source to netlist | Lean, `lean/netlist` |
| netlist to 7-series cells (Verilator's mapping, then ABC) | **not proved.** `gates` simulates the cells: fact, test_gc, test_ops and array print the same and take the same number of cycles as the RTL |
| cells to layout (nextpnr) | SAT: `fasm2netlist` reads the netlist back from the FASM and `lvs_equiv` compares it |
| FASM to `.bit` | prjxray, trusted |

`lvs_equiv` proves 31,140 comparisons and reports 20 differences. They are the clock polarity and the pattern-detector mask of the ten DSPs. `dontcare.py` confirms that these DSPs have no registers, no clock and no pattern output in use, and fails on any other difference.

`lvs_equiv` does not compare the contents of distributed RAM, a flip-flop's value at power-up and some other settings. `lutram.py` and `settings.py` do, and `build.sh verify` runs them. `faults/` says how that was found.

Not covered by the proof: the loader, the UART, the clock divider and the reset in `vc707_vm_core.v`, and what `fact.ml` prints through its I/O primitives.

## Place and route

Use `--placer static`. With HeAP the router stalls at about 330 overused wires and then gets worse; with the static placer it finishes in 34 passes. Timing: 41 MHz for a 12.5 MHz clock, no hold violations.

Making the xc7vx485t chipdb takes over 8 GB of memory. `nextpnr-chipdb-memory.patch` brings that under 3 GB. The database it makes for the xc7a50t is byte for byte the original's.
