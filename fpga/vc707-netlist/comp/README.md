# comp.ml on the VC707, around the proved netlist

`vc707_ethmin_vm_checked.bit` starts `io/comp.ml`, the compiler that the proofs in `lean/Compiler` are about, on the netlist that `lean/netlist` proves. The board is `../../vc707-ethmin`: serial port, Ethernet and SD card.

    openFPGALoader --cable digilent --freq 15000000 vc707_ethmin_vm_checked.bit

The serial port is 115200 8N1. To have the compiler compile itself, put `io/comp.ml` in the NFS server's export and type

    nfs_server "192.168.1.106" "/nfs"
    #image /nfs/stage2.img /nfs/comp.ml

It should report `751 phrases, 342320 bytes`. `stage2.img` should have the SHA-256 that `tools/selfhost_nodisk.sh` gets on the host:

    113ef36c619992a066bd5ae494da4ae439cbb176d065ddf90ed29cee3ff3f01b

## The bitstreams

| File | `io/comp.ml` in it | On the board |
|---|---|---|
| `vc707_ethmin_vm_checked.bit` | the current one: a ring of 8,192 words, and `not written` if a patch reaches back past the ring | 31 December 2026: compiled its own source to 751 phrases, 342320 bytes, with the SHA-256 above, the same as the host's. `io_read 4106` gave 930610188, this file's `BUILD_ID` |
| `vc707_ethmin_vm_ring8192.bit` | the one of commit 861edcf with the ring of 8,192 words | 31 December 2026: compiled `io/comp.ml` of 861edcf to 749 phrases, 341820 bytes, SHA-256 `e6586be0bd44041e237f38cfd784c97b63696f9449ecd5b84dcb97257d74aab4`, the same as the host's |
| `vc707_ethmin_vm.bit` | the one of commit 861edcf | 31 December 2026: runs, and stops with `out of memory` when it compiles `io/comp.ml` |

The last two start with the label `vivado`. That is a mistake in their `BUILD_ID`: Vivado was not used. `vc707_ethmin_vm_ring8192.bit` was made from the routed design of `vc707_ethmin_vm.bit` by changing two words of the code ROM (`patchrom.py`).

With the ring of 16,384 words that commit 861edcf has, the self-compile stopped with `out of memory` at `comp`: with no RAM disk the ring is in the heap. The longest backward patch in `comp.ml` is 6,894 words, so the ring needs 7,168.

## What differs from vc707-ethmin

Only `ethmin_vm_core.v`, which has the `PRELOAD_COMP` change of the 29 December build: the code RAM starts with `comp.ml` in it. The VM already had the sizes that were proved. `PROTECT` and the dual-rail checkers of that build are left out, because the proved netlist has neither.

The VM's clock is 33.3 MHz, and `CLK_HZ` agrees with it, so the serial port and the millisecond counter are right.

## What is checked, and how

| Step | Check |
|---|---|
| VM in this build | the same as `lean/netlist/netlist.sv.gz`, 44,568 lines; `build.sh synth` stops if not |
| netlist to 7-series cells (Verilator's mapping, then ABC) | **not proved.** `gates` maps the core without the Ethernet PHY and types `sim.lines` at it: the same answers as the RTL, in the same 47,064,411 clocks |
| cells to layout (nextpnr) | SAT, `lvs_equiv`: 71,399 comparisons proved, 0 differ. It does not check the transceiver's reference clock buffer or the two SGMII transmit pins |
| FASM to `.bit` | prjxray, trusted |

The SAT figures are the same for all three; `gates` was run with the `io/comp.ml` of 861edcf only. `settings.py` and `lutram.py` compare what `lvs_equiv` leaves out, and find no difference in any.

Timing of `vc707_ethmin_vm_checked.bit`: the VM's clock reaches 38.3 MHz for 33.3 MHz; Ethernet receive 147 MHz and transmit 301 MHz for 125 MHz; no hold violations. In the other two the VM's clock reaches 35.8 MHz.

Not covered by the proofs: everything around the VM (boot sequencer, code RAM, UART, Ethernet, SD, floating-point unit).

## Place and route

- Use nextpnr `main` 23853bb4 or later. With 23576ba9 this design either fails placement or fails to route, twice at the same few cells.
- Use `-o bram-place=off`. Otherwise nextpnr places everything again with HeAP after the static placer has finished.
