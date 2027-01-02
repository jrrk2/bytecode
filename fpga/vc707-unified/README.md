# vc707-unified: everything the processor writes is in DDR3

The successor of `../vc707-ddr3`, where only the heap was in the SODIMM.  Here the heap, the stack, the globals, the program's code, the staging
RAM and the RAM disk are all regions of one memory, the 1 GB of DDR3, each behind a cache.  What is left in block RAM: the boot loader
(a ROM), a ROM with a program to start, the caches, and the packet and trace buffers.

| bytes of DDR3 | region | size before | size now | cache |
|---|---|---|---|---|
| 0x00000000 | heap (constants, then two semi-spaces) | 1 GB less 1 MB | 704 MB | 128 KB |
| 0x2C000000 | RAM disk | 512 KB | 256 MB | the heap's |
| 0x3C000000 | program code | 512 KB | 16 MB | 64 KB |
| 0x3D000000 | stack | 32K words | 256K words | 64 KB |
| 0x3E000000 | globals | 8K words | 8K words | 64 KB |
| 0x3F000000 | staging RAM | 256 KB | 960 KB | the heap's |

A program sees the disk at 0x10000000 of the I/O space, and the code at 0x200000 as before.  `io/comp.ml` needs the changes in `loader/mkcomp.py` for that.

## How it works

- **No coherence problem.**  Each region belongs to one cache, whoever asks: the processor, the I/O space or the boot sequencer.  So no two caches hold
  the same line, and code that a program writes (the compiler does) is seen by the fetch unit.
- **The caches** (`mcache.v`) are direct-mapped, write-back, with 64-byte lines: the one that has been on the board since 2027-01-01, with bytes on its side port.
  `line_arb` shares the DDR3 among the four.
- **Wait states.**  The processor's clock is gated, as before.  It now also waits for the code: `S_DECIDE_IMM` takes the word after an opcode
  without asking whether it has come, which was safe with block RAM.
- **Before there is a DDR3** the loader has to run somewhere, to calibrate it.  Until then the caches never write back: they are the memory.  When the DDR3 has passed
  its test the loader starts itself again with all of it.  Register 0x300f says whether anything was lost in between.
- **The processor** (`mkvm.py`): under `VM_EXT_MEM` the stack and the globals leave the module as the heap did.  Without the defines the source is the repository's, token for token.

## Building

`build.sh` does it all in a work directory and changes no file of the repository.  It needs `../vc707-ddr3` beside it.  `build.sh comp` makes the compiler's
image, `build.sh preload comp.img out.bit` puts an image in the finished layout, `build.sh sim test/session_gc.txt` simulates the machine (`FAST=1` leaves the calibration out).

## Checked

In simulation of the whole machine, every read of the heap, the stack, the globals, the code and the disk is compared with an ideal memory:

- A cold start: the real calibration (37,283 ms; the code now comes through a cache), the memory test, the restart with all memory, and the compiler.  191 million reads, 0 wrong.
- Compiler sessions (`test/session_*.txt`): lists, trees, floats, files, garbage collection with small semi-spaces, a stack overflow, Ctrl-C.  0 wrong.
- A reset after the compiler has changed its own code: it comes back and compiles.  The only reads that differ there are of the old disk's directory: that simulation skips
  the calibration, after which the loader would have cleared it.
- HOL Light's kernel and the program with a million list cells print what `ocamlrun` prints.
- The cache unit alone (`test/tb_cache.cpp`): 12 million random operations, with and without a DDR3 behind it.

The layout:

- Timing is met on every clock: the processor's reaches 63 MHz and needs 33.
- Read back and compared with the mapped netlist (`verify`): 45,933 points proved equal, 28,113 more identical as they stand, 0 differ.  Not checked by it: the IDELAYCTRL and the transceiver's clock
  buffer, which its model lacks.  That is the layout without an image; `vc707_unified_comp.bit` is the same one with the image's block RAM contents put in.
- `test/readrom.py` reads the loader and the image back out of the finished layout: no bit differs from the files that were simulated.

Not yet run on the board (2027-01-02).

## To know

- After a reset everything in the DDR3 counts as lost, the disk included: the caches forget what they had not written back.  A program that starts another (0x1007, 0x100e, 0x100f) keeps the disk.
- The preloaded image is now copied out of a ROM and checked before it starts: about 5 s more at boot, after the 34 s of calibration.
- An array still has at most 65,535 elements, and a program 8K globals: those are the processor's limits.
- The same programs take 8 to 9% longer than on `../vc707-ddr3`, where code and stack never waited.

## Not done

- **The Lean proof does not cover this processor.**  As for `../vc707-ddr3`, and now for the stack, the globals and the code as well: a stuttering argument for the gated clock, and a proof that the
  caches are a memory.
- nextpnr reports no hold analysis between clk_sys and the gated clock; see `../vc707-ddr3/README.md`.
