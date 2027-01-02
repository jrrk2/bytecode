# mkcomp.py <comp.ml with Ctrl-C> <out.ml>: the compiler for the board with one memory: where the disk is, 4-byte offsets in its file system, and 16 MB of code
import sys
s=open(sys.argv[1]).read()
def r(a,b,n=1):
    global s
    assert s.count(a)==n,(s.count(a),a); s=s.replace(a,b)
n=s.count("(0x100000 + "); s=s.replace("(0x100000 + ","(0x10000000 + "); print(n,"places")
r("let a = 0x100000 + !img_at","let a = 0x10000000 + !img_at"); r("iw_base := 0x100000 + ","iw_base := 0x10000000 + ",2); r("let disk = 0x100000\n","let disk = 0x10000000\n")
r("let d32 i = db i lor (db (i + 1) lsl 8) lor (db (i + 2) lsl 16)\n","let d32 i = db i lor (db (i + 1) lsl 8) lor (db (i + 2) lsl 16) lor (db (i + 3) lsl 24)   (* below 2^30: the disk is 2^28 bytes *)\n")
r("db_set (i + 2) ((v lsr 16) land 0xFF); db_set (i + 3) 0\n","db_set (i + 2) ((v lsr 16) land 0xFF); db_set (i + 3) ((v lsr 24) land 0x3F)\n")
r("if here () >= 131000 then","if here () >= 4194000 then"); r("code > 131071 || heap > 24576","code > 4194303 || heap > 4194303")
open(sys.argv[2],'w').write(s)
