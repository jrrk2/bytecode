// mcache.v: the caches between the processor and the DDR3.
//
// mcache: a direct-mapped write-back cache of 2^IDX lines of 64 bytes for two ports of the processor (A reads or writes, B reads) and a side port
// (the I/O space and the boot sequencer, a word or some of its bytes).  Each region of memory belongs to one cache, so no two hold the same line.
//
// The processor's clock is clk gated by the AND of every cache's vm_ce.  A request appears just after an edge of it, and it gets no other until all
// have answered, so to the processor every access takes one of its cycles: the memory it was proved with.  A hit holds it for one clock.
//
// Until ready (the DDR3 is calibrated) a miss makes a line of zeros and reads nothing: the cache IS the memory, for a program that keeps within it.
// Throwing away a line that had been written would lose it: lost says it happened.
`default_nettype none
module mcache #(
	parameter integer AW = 28,         // words: 2^28 is the 1 GB
	parameter integer IDX = 11         // 2^11 lines: 128 KiB; at least 10, or its block RAMs are not full
) (
	input  wire          clk, resetn, ready,
	output reg           lost,
	output wire          vm_ce,
	input  wire          xh_req, xh_re_a, xh_re_b, xh_we_a,
	input  wire [AW-1:0] xh_addr_a, xh_addr_b,
	input  wire [31:0]   xh_wd_a,
	output wire [31:0]   xh_rd_a, xh_rd_b,
	// the side port, while the processor waits for the I/O or is in reset.  Hold io_req until io_ack
	input  wire          io_req, io_we,
	input  wire [3:0]    io_be,
	input  wire [AW-1:0] io_addr,
	input  wire [31:0]   io_wdata,
	output wire [31:0]   io_rdata,
	output wire          io_ack,
	// lines, to ddr_bridge.v: one at a time, req until ack
	output reg           l_req, l_we,
	output reg  [AW-5:0] l_addr,
	output reg  [511:0]  l_wdata,
	input  wire [511:0]  l_rdata,
	input  wire          l_ack,
	output reg  [31:0]   misses, writebacks
);
	localparam integer TAG = AW - 4 - IDX;
	localparam [2:0] INIT = 3'd0, READ = 3'd1, LOOK = 3'd2, VICTIM = 3'd3, OUT = 3'd4, FILL = 3'd5, PUT = 3'd6;
	reg  [2:0] st;
	reg        served;                 // equal to xh_req when there is nothing to do
	reg        have_a, have_b, io_turn; // that port's word is already in its hold register; this is the I/O window's access
	reg        port_b;                 // whose miss it is
	reg [IDX-1:0] sweep;

	wire          pend  = xh_req != served;
	wire          start = pend || io_req;
	wire          use_io = io_turn || (!pend && io_req);
	wire [AW-1:0] a = use_io ? io_addr : xh_addr_a;
	wire [AW-1:0] b = xh_addr_b;
	wire          we = use_io ? io_we : xh_we_a;
	wire          need_a = use_io || ((xh_re_a || xh_we_a) && !have_a);
	wire          need_b = !use_io && xh_re_b && !have_b;

	wire          done;

	// ─── the cache: 16 memories of 32-bit words and, twice, the tags ─────
	wire [IDX-1:0] miss_idx = port_b ? b[IDX+3:4] : a[IDX+3:4];
	wire           lines = st == VICTIM || st == OUT || st == FILL || st == PUT;    // port A is the line's, not the word's
	wire [IDX-1:0] ia = st == INIT ? sweep : lines ? miss_idx : a[IDX+3:4], ib = b[IDX+3:4];
	wire [511:0]   qa, qb;
	wire [TAG+1:0] ta, tb;             // {dirty, valid, tag}
	wire           hit_a = ta[TAG] && ta[TAG-1:0] == a[AW-1:IDX+4], hit_b = tb[TAG] && tb[TAG-1:0] == b[AW-1:IDX+4];
	wire           ok_a = !need_a || hit_a, ok_b = !need_b || hit_b;
	assign done = ok_a && ok_b;
	wire           put = st == PUT, wr = st == LOOK && done && we;
	wire [31:0]    now_a = qa[32*a[3:0] +: 32], now_b = qb[32*b[3:0] +: 32];
	// the word there is at hand when one is written: the bytes not written are put back
	wire [31:0]    wd = !use_io ? xh_wd_a : {io_be[3] ? io_wdata[31:24] : now_a[31:24], io_be[2] ? io_wdata[23:16] : now_a[23:16],
	                                          io_be[1] ? io_wdata[15:8] : now_a[15:8], io_be[0] ? io_wdata[7:0] : now_a[7:0]};
	reg            zero;               // the line to put is one of zeros
	genvar i;
	generate for (i = 0; i < 16; i = i + 1) begin : bank
		cache_bram #(.AW(IDX)) d (.clk(clk), .we(put || (wr && a[3:0] == i)), .wa(ia), .wd(put ? (zero ? 32'd0 : l_rdata[32*i +: 32]) : wd), .ra(ib), .qa(qa[32*i +: 32]), .qb(qb[32*i +: 32]));
	end endgenerate
	wire [TAG+1:0] tw = st == INIT ? {TAG+2{1'b0}} : put ? {2'b01, port_b ? b[AW-1:IDX+4] : a[AW-1:IDX+4]} : {2'b11, a[AW-1:IDX+4]};
	cache_bram #(.AW(IDX), .W(TAG+2)) tags (.clk(clk), .we(st == INIT || put || wr), .wa(ia), .wd(tw), .ra(ib), .qa(ta), .qb(tb));

	// ─── answers: from the memories in LOOK, kept from then on ───────────
	reg  [31:0] hold_a, hold_b;
	wire        fresh_a = st == LOOK && !use_io && xh_re_a && !have_a, fresh_b = st == LOOK && !use_io && xh_re_b && !have_b;
	assign xh_rd_a = fresh_a ? now_a : hold_a;
	assign xh_rd_b = fresh_b ? now_b : hold_b;
	assign io_rdata = now_a;
	assign io_ack = st == LOOK && use_io && done;
	assign vm_ce = !pend || (st == LOOK && !use_io && done);

	reg victim_wait;
	always @(posedge clk) victim_wait <= st == VICTIM && !victim_wait;
	always @(posedge clk) if (!resetn) begin
		st <= INIT; sweep <= 0; served <= xh_req; have_a <= 1'b0; have_b <= 1'b0; io_turn <= 1'b0; l_req <= 1'b0; misses <= 0; writebacks <= 0; port_b <= 1'b0; lost <= 1'b0;
	end else case (st)
		INIT: begin sweep <= sweep + 1'b1; if (&sweep) st <= READ; end
		READ: if (start) begin io_turn <= use_io; st <= LOOK; end      // the memories are being read
		LOOK: begin
			if (fresh_a && ok_a) begin hold_a <= now_a; have_a <= 1'b1; end
			if (fresh_b && ok_b) begin hold_b <= now_b; have_b <= 1'b1; end
			if (done) begin
				if (!use_io) served <= xh_req;
				have_a <= 1'b0; have_b <= 1'b0; io_turn <= 1'b0; st <= READ;
			end else begin
				misses <= misses + 1; port_b <= ok_a; st <= VICTIM;
			end
		end
		VICTIM: begin                          // the line there now: on qa after one more clock if the miss is B's
			l_addr <= {ta[TAG-1:0], miss_idx}; l_wdata <= qa;
			zero <= !ready;
			if (victim_wait && !ready) begin if (ta[TAG+1] && ta[TAG]) lost <= 1'b1; st <= PUT; end
			else if (victim_wait) begin
				l_we <= ta[TAG+1] && ta[TAG]; l_req <= 1'b1;
				if (ta[TAG+1] && ta[TAG]) begin writebacks <= writebacks + 1; st <= OUT; end
				else begin l_addr <= port_b ? b[AW-1:4] : a[AW-1:4]; st <= FILL; end
			end
		end
		OUT: if (l_ack) begin l_req <= 1'b0; end
		     else if (!l_req) begin l_req <= 1'b1; l_we <= 1'b0; l_addr <= port_b ? b[AW-1:4] : a[AW-1:4]; st <= FILL; end
		FILL: if (l_ack) begin l_req <= 1'b0; st <= PUT; end
		PUT: st <= READ;                       // written; then look again
		default: st <= INIT;
	endcase
endmodule

// icache: the same for program code.  The fetch unit reads word f_addr every clock and has it, and whether it was there, the clock after: a hit costs
// nothing.  f_want says that the word last read is needed and was not there.  The side port is how a program is loaded, and how one writes its own code.
module icache #(
	parameter integer AW = 28,
	parameter integer IDX = 10
) (
	input  wire          clk, resetn,
	input  wire [AW-1:0] f_addr,
	output wire [31:0]   f_q,
	output wire          f_hit,
	input  wire          f_want,
	input  wire          io_req, io_we,
	input  wire [3:0]    io_be,
	input  wire [AW-1:0] io_addr,
	input  wire [31:0]   io_wdata,
	output wire [31:0]   io_rdata,
	output wire          io_ack,
	output reg           l_req, l_we,
	output reg  [AW-5:0] l_addr,
	output reg  [511:0]  l_wdata,
	input  wire [511:0]  l_rdata,
	input  wire          l_ack,
	output reg  [31:0]   misses
);
	localparam integer TAG = AW - 4 - IDX;
	localparam [2:0] INIT = 3'd0, IDLE = 3'd1, LOOK = 3'd2, VICTIM = 3'd3, OUT = 3'd4, FILL = 3'd5, PUT = 3'd6, READ2 = 3'd7;
	reg [2:0]     st;
	reg [IDX-1:0] sweep;
	reg [AW-1:0]  f_q_addr, a;         // the word last fetched; the word this is about
	reg           io_turn, wrote, second;
	wire [511:0]  qa, qb;
	wire [TAG+1:0] ta, tb;
	wire          hit_a = ta[TAG] && ta[TAG-1:0] == a[AW-1:IDX+4];
	// what was read in the clock of a write may be neither the old word nor the new: read it again
	assign f_hit = tb[TAG] && tb[TAG-1:0] == f_q_addr[AW-1:IDX+4] && !wrote;
	assign f_q = qb[32*f_q_addr[3:0] +: 32];
	wire [31:0]   now = qa[32*a[3:0] +: 32];
	wire [31:0]   wd = {io_be[3] ? io_wdata[31:24] : now[31:24], io_be[2] ? io_wdata[23:16] : now[23:16],
	                    io_be[1] ? io_wdata[15:8] : now[15:8], io_be[0] ? io_wdata[7:0] : now[7:0]};
	wire          put = st == PUT, wr = st == LOOK && hit_a && io_turn && io_we;
	wire [IDX-1:0] ia = st == INIT ? sweep : st == IDLE ? io_addr[IDX+3:4] : a[IDX+3:4];
	genvar i;
	generate for (i = 0; i < 16; i = i + 1) begin : bank
		cache_bram #(.AW(IDX)) d (.clk(clk), .we(put || (wr && a[3:0] == i)), .wa(ia), .wd(put ? l_rdata[32*i +: 32] : wd), .ra(f_addr[IDX+3:4]), .qa(qa[32*i +: 32]), .qb(qb[32*i +: 32]));
	end endgenerate
	wire [TAG+1:0] tw = st == INIT ? {TAG+2{1'b0}} : {wr, 1'b1, a[AW-1:IDX+4]};
	cache_bram #(.AW(IDX), .W(TAG+2)) tags (.clk(clk), .we(st == INIT || put || wr), .wa(ia), .wd(tw), .ra(f_addr[IDX+3:4]), .qa(ta), .qb(tb));
	assign io_rdata = now;
	assign io_ack = st == LOOK && hit_a && io_turn;
	always @(posedge clk) begin
		f_q_addr <= f_addr; wrote <= st == INIT || put || wr;
		if (!resetn) begin st <= INIT; sweep <= 0; io_turn <= 1'b0; l_req <= 1'b0; misses <= 0; second <= 1'b0; end
		else case (st)
			INIT: begin sweep <= sweep + 1'b1; if (&sweep) st <= IDLE; end
			IDLE: if (io_req) begin a <= io_addr; io_turn <= 1'b1; st <= LOOK; end
			      else if (f_want) begin a <= f_q_addr; io_turn <= 1'b0; second <= 1'b0; misses <= misses + 1; st <= VICTIM; end
			LOOK: if (hit_a) begin io_turn <= 1'b0; st <= IDLE; end else begin second <= 1'b0; st <= VICTIM; end
			VICTIM: begin                  // the line there now is on qa the clock after next
				second <= 1'b1; l_addr <= {ta[TAG-1:0], a[IDX+3:4]}; l_wdata <= qa;
				if (second) begin
					l_req <= 1'b1; l_we <= ta[TAG+1] && ta[TAG];
					if (ta[TAG+1] && ta[TAG]) st <= OUT; else begin l_addr <= a[AW-1:4]; st <= FILL; end
				end
			end
			OUT: if (l_ack) l_req <= 1'b0;
			     else if (!l_req) begin l_req <= 1'b1; l_we <= 1'b0; l_addr <= a[AW-1:4]; st <= FILL; end
			FILL: if (l_ack) begin l_req <= 1'b0; st <= PUT; end
			PUT: begin second <= 1'b0; st <= io_turn ? READ2 : IDLE; end
			READ2: st <= LOOK;
			default: st <= INIT;
		endcase
	end
endmodule

// line_arb: four caches, one DDR3
module line_arb (
	input  wire         clk, resetn,
	input  wire [3:0]   req, we,
	input  wire [95:0]  addr,
	input  wire [2047:0] wdata,
	output wire [3:0]   ack,
	output wire         l_req, l_we,
	output wire [23:0]  l_addr,
	output wire [511:0] l_wdata,
	input  wire         l_ack
);
	reg busy; reg [1:0] who;
	assign l_req = busy && req[who] , l_we = we[who], l_addr = addr[24*who +: 24], l_wdata = wdata[512*who +: 512];
	assign ack = (busy && l_ack) ? 4'd1 << who : 4'd0;
	always @(posedge clk) if (!resetn) begin busy <= 1'b0; who <= 2'd0; end
		else if (!busy) begin if (req != 0) begin busy <= 1'b1; who <= req[0] ? 2'd0 : req[1] ? 2'd1 : req[2] ? 2'd2 : 2'd3; end end
		else if (l_ack) busy <= 1'b0;
endmodule

// one word written or read at wa, another read at ra
module cache_bram #(parameter integer AW = 11, parameter integer W = 32) (
	input wire clk, input wire we, input wire [AW-1:0] wa, input wire [W-1:0] wd, input wire [AW-1:0] ra, output reg [W-1:0] qa, output reg [W-1:0] qb);
	(* ram_style = "block" *) reg [W-1:0] mem [0:(1<<AW)-1];
	always @(posedge clk) begin
		if (we) mem[wa] <= wd; else qa <= mem[wa];
		qb <= mem[ra];
	end
endmodule
`default_nettype wire
