# mkloader.py <netboot.ml> <ddr3.ml> <ddr3_boot.ml> <out.ml> [fast]: the loader for the board with one memory.  It calibrates the DDR3 first, with the caches for its
# memory, and starts itself again with all of it.  fast is for simulation: it takes the calibration as done.
import sys
n,d,b,o=sys.argv[1:5]; s=open(n).read(); b=open(b).read()
def r(a,c,k=1):
    global s
    assert s.count(a)==k,(s.count(a),a); s=s.replace(a,c)
def rb(a,c,k=1):
    global b
    assert b.count(a)==k,(b.count(a),a); b=b.replace(a,c)
# the test: above what this program itself has in the caches, and below the other regions, which are other caches' (the heap's region only)
rb("from 1 MB up: below that an\n   address is block RAM, and this program's own heap *)","from 256 KB up, below\n   which is this program's own heap, to the end of the heap's region: the rest is other caches' *)")
rb("ref 4 and","ref 1 and"); rb("hi := 4;","hi := 1;"); rb("ddr_test 32736 8192;","ddr_test 22520 8192;"); rb("to the top of the 1 GB","to 704 MB")
i=b.index("  if !ddr_bad = 0 && dd_read 0x3004 < 2"); b=b[:i].rstrip()
assert b.endswith("end\n  end;"); b=b[:-len("\n  end;")]+""";
    (* an empty RAM disk: no file system in it, and nothing in its last byte, where comp.ml looks for a flag *)
    for i = 0 to 15 do dd_write (0x10000000 + i) 0; dd_write (0x1FFFFFF0 + i) 0 done;
    if dd_read 0x300f <> 0 then dd_puts "DDR3: the loader did not fit in the caches\\n";
    if !ddr_bad = 0 then begin dd_write 0x100f 1; while true do () done end;       (* again from the start, with all the memory *)
    dd_puts "DDR3: not used\\n"
  end
  else dd_puts "memory: 1 GB of DDR3: heap 704 MB, disk 256 MB, code 16 MB\\n"
"""
if len(sys.argv)>5: rb("    ddr3_init ();","    csr_w init_done 1;"); rb("ddr_test 65536 1;","ddr_test 3000 1;"); rb("ddr_test 22520 8192;","ddr_test 500 8192;")
m="let () =\n  io_write leds 1;\n"; r(m,open(d).read()+b+"\nlet () = ddr3_boot ()\n\n"+m)
r("let stage_size = 0x40000   (* 256 KiB of staging RAM *)","let stage_size = 0xF0000   (* 960 KiB of staging RAM *)")
r("let stage_limit = 0x40000        (* the staging RAM: 256 KiB *)","let stage_limit = 0xF0000")
r("let nfs_limit = ref 0x40000","let nfs_limit = ref 0xF0000"); r("nfs_limit := 0x100000 end","nfs_limit := 0xFFFFFF end"); r("fat_limit := 0x100000","fat_limit := 0xFFFFFF")
r("let disk_ram = 0x100000","let disk_ram = 0x10000000")
r("let code_max = 131071","let code_max = 4194303"); r("let heap_max = 24576         (* heap image words: a semi-space is 32768, and the program has to live in it *)","let heap_max = 4194303")
r("""let preload_at = 0x3FFF0
let try_preload (force : bool) =
  if byte preload_at = 0x50 && byte (preload_at + 1) = 0x52 && byte (preload_at + 2) = 0x45 && byte (preload_at + 3) = 0x4C
     &&""","""let preload_at = 0x3FFF0
let rom i = io_read (0x20000000 + i)          (* not in the staging RAM but in the boot ROM's spare part: it goes where a fetched file would *)
let try_preload (force : bool) =
  if rom preload_at = 0x50 && rom (preload_at + 1) = 0x52 && rom (preload_at + 2) = 0x45 && rom (preload_at + 3) = 0x4C
     &&""")
r("    img_len := small (preload_at + 4);\n","    img_len := rom (preload_at + 4) lor (rom (preload_at + 5) lsl 8) lor (rom (preload_at + 6) lsl 16);\n    img_start (); for i = 0 to !img_len - 1 do img_put i (rom i) done;\n")
if len(sys.argv)>5: r("<> (byte 24 lor (byte 25 lsl 8)) then reject","< 0 then reject"); r("crc16_inplace code (4 * (heap + globals))","1"); r("for i = 0 to !img_len - 1 do img_put i (rom i) done","for i = 0 to 31 do img_put i (rom i) done")
open(o,'w').write(s)
