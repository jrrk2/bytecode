# Is the layout check right?

`mini.v` is a small design with every kind of cell the VM uses. `mutate.py` draws single faults at random in its routed layout, only where configuration bits are set, and `campaign.py` puts each through `lvs_equiv` (3 seconds each).

| Set | Faults | Reported by `lvs_equiv` | By `settings.py` or `lutram.py` | No effect | Not covered |
|---|---|---|---|---|---|
| 1, all kinds (seed 1) | 434 | 267 | 45 | 112 | 10 |
| 2, settings only (seed 2) | 110 | 64 | 31, and 3 more after `settings.py` was extended | 11 | 1 |
| 3, settings only (seed 3) | 110 | 60 | 38 | 12 | 0 |

Not covered: enables of the clock buffers (6), electrical settings of the pads (3), one register setting of a DSP (1, the same one in both sets).

"No effect" was judged without `lvs_equiv`: the configuration bits do not change (`classify.py`), or the circuit extracted from the layout behaves the same in 200,000 simulated clocks (`simfaults.py` with `sim.cpp`), or the setting is of an unused cell or a tied input (by inspection).

`certsat.sh` is a solver for `lvs_equiv --format dimacs --solver`: CaDiCaL answers, and an answer of "no difference" counts only if `cake_lpr`, a checker verified in CakeML, accepts the proof. 931 questions of the `comp.ml` layout were certified this way, 36 of them drawn at random. All 26,698 would take about a day.

The scripts have the paths of the machine they ran on. `results-1.jsonl` to `results-3.jsonl` have every fault and what became of it.
