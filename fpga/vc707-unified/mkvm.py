# the processor of ../vc707-ddr3 (VM_EXT_HEAP) with its stack and globals outside as well, under VM_EXT_MEM
import sys
s=open(sys.argv[1]).read()
def r(a,b,n=1):
    global s
    assert s.count(a)==n,(s.count(a),a); s=s.replace(a,b)
r("    input  logic [HEAP_AW:0]    xh_base, xh_semi,\n`endif\n","""    input  logic [HEAP_AW:0]    xh_base, xh_semi,
`endif
`ifdef VM_EXT_MEM
    // and so are the stack and the globals, each in the same way
    output logic                xs_req, xs_re_a, xs_re_b, xs_we_a,
    output logic [STACK_AW-1:0] xs_addr_a, xs_addr_b,
    output logic [VALUEW-1:0]   xs_wd_a,
    input  logic [VALUEW-1:0]   xs_rd_a, xs_rd_b,
    output logic                xg_req, xg_re_a, xg_re_b, xg_we_a,
    output logic [GLOBALS_AW-1:0] xg_addr_a, xg_addr_b,
    output logic [VALUEW-1:0]   xg_wd_a,
    input  logic [VALUEW-1:0]   xg_rd_a, xg_rd_b,
`endif
""")
r("  logic [  VALUEW-1:0] stack_mem[0:(1<<STACK_AW)-1];\n","`ifndef VM_EXT_MEM\n  logic [  VALUEW-1:0] stack_mem[0:(1<<STACK_AW)-1];\n`endif\n")
r("  logic [VALUEW-1:0] globals_mem[0:(1<<GLOBALS_AW)-1];\n","`ifndef VM_EXT_MEM\n  logic [VALUEW-1:0] globals_mem[0:(1<<GLOBALS_AW)-1];\n`endif\n")
r('    if (GLOBALS_INIT != "") $readmemh(GLOBALS_INIT, globals_mem);\n','`ifndef VM_EXT_MEM\n    if (GLOBALS_INIT != "") $readmemh(GLOBALS_INIT, globals_mem);\n`endif\n')
r("    if (st_we_a) stack_mem[st_addr_a] <= mem_pack(st_wd_a)`MEM_UPSET;\n    if (st_re_a) st_ra_q <= stack_mem[st_addr_a];\n    if (st_re_b) st_rb_q <= stack_mem[st_addr_b];\n","""`ifdef VM_EXT_MEM
    xs_re_a <= st_re_a; xs_re_b <= st_re_b; xs_we_a <= st_we_a;
    if (st_re_a || st_we_a) xs_addr_a <= st_addr_a;
    if (st_re_b) xs_addr_b <= st_addr_b;
    if (st_we_a) xs_wd_a <= mem_pack(st_wd_a)`MEM_UPSET;
    if (st_re_a || st_re_b || st_we_a) xs_req <= !xs_req;
    xg_re_a <= gm_re_a; xg_re_b <= gm_re_b; xg_we_a <= gm_we_a;
    if (gm_re_a || gm_we_a) xg_addr_a <= gm_addr_a;
    if (gm_re_b) xg_addr_b <= gm_addr_b;
    if (gm_we_a) xg_wd_a <= mem_pack(gm_wd_a)`MEM_UPSET;
    if (gm_re_a || gm_re_b || gm_we_a) xg_req <= !xg_req;
`else
    if (st_we_a) stack_mem[st_addr_a] <= mem_pack(st_wd_a)`MEM_UPSET;
    if (st_re_a) st_ra_q <= stack_mem[st_addr_a];
    if (st_re_b) st_rb_q <= stack_mem[st_addr_b];
`endif
""")
r("    if (gm_we_a) globals_mem[gm_addr_a] <= mem_pack(gm_wd_a)`MEM_UPSET;\n    if (gm_re_a) gm_ra_q <= globals_mem[gm_addr_a];\n    if (gm_re_b) gm_rb_q <= globals_mem[gm_addr_b];\n","""`ifndef VM_EXT_MEM
    if (gm_we_a) globals_mem[gm_addr_a] <= mem_pack(gm_wd_a)`MEM_UPSET;
    if (gm_re_a) gm_ra_q <= globals_mem[gm_addr_a];
    if (gm_re_b) gm_rb_q <= globals_mem[gm_addr_b];
`endif
""")
r("  assign st_rd_a = mem_unpack(st_ra_q);\n","""`ifdef VM_EXT_MEM
  initial begin xs_req = 1'b0; xg_req = 1'b0; end
  assign st_ra_q = xs_rd_a;
  assign st_rb_q = xs_rd_b;
  assign gm_ra_q = xg_rd_a;
  assign gm_rb_q = xg_rd_b;
`endif
  assign st_rd_a = mem_unpack(st_ra_q);
""")
i=s.index("        gm_we_a = 1'b1;\n        gm_addr_a = load_addr[GLOBALS_AW-1:0];"); j=s.index("\n",s.index("gm_wd_a",i))+1
s=s[:i]+"`ifndef VM_EXT_MEM\n"+s[i:j]+"`endif\n"+s[j:]
open(sys.argv[2],'w').write(s)
