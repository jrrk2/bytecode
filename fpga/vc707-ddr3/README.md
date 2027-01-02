# vc707-ddr3: the processor with its heap in 1 GB of DDR3

The bytecode processor's heap in the VC707's SODIMM: 64 bits, 1 GB, behind a cache, with wait states; calibrated by the
boot loader in OCaml.  The controller and PHY are LiteDRAM's, with the settings of `vc707-litex-romlinux`
(xc7-bitstream-tools, branch `verilator-synth`).  There is no other processor.  The flow is the open one of `../vc707-netlist/comp`.

## On the board, 2027-01-01

Calibration passed (34,045 ms; the simulation said 34,093), and so did the memory test.  `hol.img` (HOL Light's kernel, `test/hol_kernel.ml`) and
`big.img` (a million list cells, 12 MB live, and then collections) print what `ocamlrun` prints.

`vc707_ddr3_vm_comp.bit` starts `io/comp.ml` by itself (`mem(0,0)` at the boot prompt, or wait).  Its image is in the staging RAM and is copied out afresh
at every boot, so a reset brings the compiler back, whatever it had done to its own code.

`vc707_ddr3_vm_comp_ctrlc.bit` has Ctrl-C as well.  `mkcore.py` makes the next fetch above the end of the booted program "outside the program", once: the
processor raises its usual exception, and nothing in the processor is changed.  Only code compiled since the boot can be interrupted, never the compiler in the
middle of something.  `loader/mkcomp.py` is `comp.ml`'s half: it says "interrupted", stops a long printout, and clears a line being typed.
Programs that handle every exception themselves (`try ... with _`) can swallow it.  It is the serial console's Ctrl-C, not telnet's.
On the board, 2027-01-02: it stops an endless loop and the printing of a 300,000-element list.

## How it works

| words | memory |
|---|---|
| below 2^18 (1 MB) | block RAM: a program's constants, and the loader's own heap while there is no DDR3 yet |
| 2^18 to 2^28 | DDR3, through a 128 KiB direct-mapped write-back cache of 64-byte lines |

Code, stack and globals stay in block RAM.  The DDR3's own first megabyte is hidden by the block RAM.

- **Wait states** (`vm_heap.v`).  The processor's clock is gated (a BUFGCE beside clk_sys's BUFG).  It gets no edge until its heap
  access is done, so to its logic every access takes one cycle, as before.  A hit holds it for 1 clock, a miss for about 21.
- **The processor** (`vm_ext_heap.patch`).  Under `VM_EXT_HEAP` the heap's port leaves the module.  The one change to what it computes: an empty block
  that has been copied is marked in the header's colour byte and not in bit 35, which DDR3 has not got.  Without the define the source is the old one.
- **Clocks** (`ddr_bridge.v`).  The controller's 100 MHz and the processor's 33.3 MHz are unrelated: one toggle each way, two flip-flops.
- **Calibration** (`loader/ddr3.ml`).  LiteX's `sdram.c` and `accessors.c` (BSD licence) in OCaml, put into `io/netboot.ml` at build time.
- **I/O space**: 0x3000..0x300b and 0x4000..0x4FFF; see the head of the core that `mkcore.py` writes.

## Building

`build.sh` does it all, in a work directory; no file of the repository is changed.  `verify` needs about 9 GB of memory.
`build.sh preload <image> <out.bit>` puts a program in the staging RAM of a finished layout: it starts by itself if there is no SD card.
`tftpserve.py` serves images over the network without sudo: `tftp(169,0)hol.img` at the prompt, for a server at .169.
`gen_litedram.py` makes `litedram_core.v` again (litex c70c9c5, litedram 3cf585a, migen e19524c, litex-boards b8424ee).

## Checked

- The OCaml calibration against LiteX's C on a model of the PHY (`test/phymodel.h`): 208 random boards, some with noise or a dead lane: the same 3.1 million
  register accesses in the same order, and the same text.  The same on the processor's RTL.
- The cache against an ideal memory: 24 million random operations; with the bridge and LiteDRAM's controller, 0.9 million at three clock ratios.
- Whole-machine simulation: every heap read compared with an ideal memory.

- The layout of the plain bitstream, read back, against the mapped netlist (`verify`): 76,242 points proved equal, 0 differ.  Not checked by it: the
  IDELAYCTRL and the transceiver's clock buffer, which its model lacks; the serialisers and delay lines are compared at their boundary.
- The loader's memory test with one address line stuck: lines 0, 3, 13 and 23 (of the 24 of a 64-byte line) tried, all caught.

## Not done

- **The Lean proof does not cover this processor yet.**  It is about an 18-bit heap address and the old mark for empty blocks.  Needed: those two
  changes carried through, a stuttering argument for the gated clock, and a proof that the cache is a memory.
- nextpnr reports no hold analysis between clk_sys and the gated clock.  They are neighbours with one source, and the board runs, but nothing proves it.
- The memory test samples the DDR3: 256 KB in full, then a word every 32 KB.  A fault in a single cell elsewhere would be missed.
- The loader's NFS path is fixed at `/srv/nfs/vc707`.  The bitstream of 2027-01-01 says "vivado" in its banner: its build stamp was wrong; `build.sh` has it right, and so does the one with Ctrl-C.
- Calibration is as thorough as the C, and takes 34 s after every reset.
