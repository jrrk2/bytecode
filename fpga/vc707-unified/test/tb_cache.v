// two data caches and the code cache on one DDR3 port
module tb (input wire clk, resetn, ready, output wire vm_ce, lost,
  input wire [1:0] q, rea, reb, wea, input wire [27:0] aa0, ab0, aa1, ab1, input wire [31:0] wd0, wd1, output wire [31:0] ra0, rb0, ra1, rb1,
  input wire [2:0] sreq, input wire swe, input wire [3:0] sbe, input wire [27:0] saddr, input wire [31:0] swd, output wire [31:0] srd, output wire sack,
  input wire [27:0] f_addr, output wire [31:0] f_q, output wire f_hit, input wire f_want,
  output wire l_req, l_we, output wire [23:0] l_addr, output wire [511:0] l_wdata, input wire [511:0] l_rdata, input wire l_ack);
  wire [1:0] ce, lo; wire [2:0] ack; wire [31:0] r0,r1,r2; wire [3:0] lr,lw,la; wire [95:0] lad; wire [2047:0] lwd; assign lr[3]=0, lw[3]=0, lad[95:72]=0, lwd[2047:1536]=0;
  assign vm_ce=&ce, lost=|lo, sack=|ack, srd=ack[0]?r0:ack[1]?r1:r2;
  mcache #(.IDX(10)) c0 (.clk(clk),.resetn(resetn),.ready(ready),.lost(lo[0]),.vm_ce(ce[0]),.xh_req(q[0]),.xh_re_a(rea[0]),.xh_re_b(reb[0]),.xh_we_a(wea[0]),.xh_addr_a(aa0),.xh_addr_b(ab0),.xh_wd_a(wd0),.xh_rd_a(ra0),.xh_rd_b(rb0),.io_req(sreq[0]),.io_we(swe),.io_be(sbe),.io_addr(saddr),.io_wdata(swd),.io_rdata(r0),.io_ack(ack[0]),.l_req(lr[0]),.l_we(lw[0]),.l_addr(lad[23:0]),.l_wdata(lwd[511:0]),.l_rdata(l_rdata),.l_ack(la[0]),.misses(),.writebacks());
  mcache #(.IDX(10)) c1 (.clk(clk),.resetn(resetn),.ready(ready),.lost(lo[1]),.vm_ce(ce[1]),.xh_req(q[1]),.xh_re_a(rea[1]),.xh_re_b(reb[1]),.xh_we_a(wea[1]),.xh_addr_a(aa1),.xh_addr_b(ab1),.xh_wd_a(wd1),.xh_rd_a(ra1),.xh_rd_b(rb1),.io_req(sreq[1]),.io_we(swe),.io_be(sbe),.io_addr(saddr),.io_wdata(swd),.io_rdata(r1),.io_ack(ack[1]),.l_req(lr[1]),.l_we(lw[1]),.l_addr(lad[47:24]),.l_wdata(lwd[1023:512]),.l_rdata(l_rdata),.l_ack(la[1]),.misses(),.writebacks());
  icache #(.IDX(10)) c2 (.clk(clk),.resetn(resetn),.f_addr(f_addr),.f_q(f_q),.f_hit(f_hit),.f_want(f_want),.io_req(sreq[2]),.io_we(swe),.io_be(sbe),.io_addr(saddr),.io_wdata(swd),.io_rdata(r2),.io_ack(ack[2]),.l_req(lr[2]),.l_we(lw[2]),.l_addr(lad[71:48]),.l_wdata(lwd[1535:1024]),.l_rdata(l_rdata),.l_ack(la[2]),.misses());
  line_arb arb(.clk(clk),.resetn(resetn),.req(lr),.we(lw),.addr(lad),.wdata(lwd),.ack(la),.l_req(l_req),.l_we(l_we),.l_addr(l_addr),.l_wdata(l_wdata),.l_ack(l_ack));
endmodule
