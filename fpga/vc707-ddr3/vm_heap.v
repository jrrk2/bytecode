// vm_heap.v: the processor's heap outside the processor.  Words below 2^BRAM_AW are block RAM (a program's constants, and the whole heap until
// the DDR3 works); the rest are the DDR3, through a direct-mapped write-back cache of 2^IDX lines of 64 bytes.
//
// The processor's clock is clk gated by vm_ce.  A request appears just after an edge of it, and it gets no other until the request is
// done, so to the processor every access takes one of its cycles: the memory it was proved with.  A hit holds it for one clock, a miss for as
// long as the DDR3 takes.  The two read ports are answered one at a time if both miss: two lines that want the same place are no deadlock.
//
// The processor's words are 36 bits and these are 32: the top four read as 0.  Nothing in it uses them with VM_EXT_HEAP.
`default_nettype none
module vm_heap #(
	parameter integer AW = 28,         // words: 2^28 is the 1 GB
	parameter integer BRAM_AW = 18,
	parameter integer IDX = 11         // 2^11 lines: 128 KiB
) (
	input  wire          clk, resetn,
	output wire          vm_ce,
	input  wire          xh_req, xh_re_a, xh_re_b, xh_we_a,
	input  wire [AW-1:0] xh_addr_a, xh_addr_b,
	input  wire [35:0]   xh_wd_a,
	output wire [35:0]   xh_rd_a, xh_rd_b,
	// a program's image, while the processor is in reset
	input  wire          load_we,
	input  wire [BRAM_AW-1:0] load_addr,
	input  wire [31:0]   load_data,
	// the boot loader's window: one word of the DDR3, while the processor waits for the I/O.  Hold io_req until io_ack
	input  wire          io_req, io_we,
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
	wire [31:0]   wd = use_io ? io_wdata : xh_wd_a[31:0];
	wire          low_a = a[AW-1:BRAM_AW] == 0, low_b = b[AW-1:BRAM_AW] == 0;

	// ─── the block RAM at the bottom ─────────────────────────────────────
	wire [31:0] low_qa, low_qb;
	wire        done;
	heap_bram #(.AW(BRAM_AW)) low (.clk(clk),
		.we(load_we || (st == LOOK && done && we && low_a)), .wa(load_we ? load_addr : a[BRAM_AW-1:0]), .wd(load_we ? load_data : wd),
		.ra(b[BRAM_AW-1:0]), .qa(low_qa), .qb(low_qb));

	// ─── the cache: 16 memories of 32-bit words and, twice, the tags ─────
	wire [IDX-1:0] miss_idx = port_b ? b[IDX+3:4] : a[IDX+3:4];
	wire           lines = st == VICTIM || st == OUT || st == FILL || st == PUT;    // port A is the line's, not the word's
	wire [IDX-1:0] ia = st == INIT ? sweep : lines ? miss_idx : a[IDX+3:4], ib = b[IDX+3:4];
	wire [511:0]   qa, qb;
	wire [TAG+1:0] ta, tb;             // {dirty, valid, tag}
	wire           hit_a = ta[TAG] && ta[TAG-1:0] == a[AW-1:IDX+4], hit_b = tb[TAG] && tb[TAG-1:0] == b[AW-1:IDX+4];
	wire           ok_a = !need_a || low_a || hit_a, ok_b = !need_b || low_b || hit_b;
	assign done = ok_a && ok_b;
	wire           put = st == PUT, wr = st == LOOK && done && we && !low_a;
	genvar i;
	generate for (i = 0; i < 16; i = i + 1) begin : bank
		heap_bram #(.AW(IDX)) d (.clk(clk), .we(put || (wr && a[3:0] == i)), .wa(ia), .wd(put ? l_rdata[32*i +: 32] : wd), .ra(ib), .qa(qa[32*i +: 32]), .qb(qb[32*i +: 32]));
	end endgenerate
	wire [TAG+1:0] tw = st == INIT ? {TAG+2{1'b0}} : put ? {2'b01, port_b ? b[AW-1:IDX+4] : a[AW-1:IDX+4]} : {2'b11, a[AW-1:IDX+4]};
	heap_bram #(.AW(IDX), .W(TAG+2)) tags (.clk(clk), .we(st == INIT || put || wr), .wa(ia), .wd(tw), .ra(ib), .qa(ta), .qb(tb));

	// ─── answers: from the memories in LOOK, kept from then on ───────────
	reg  [31:0] hold_a, hold_b;
	wire [31:0] now_a = low_a ? low_qa : qa[32*a[3:0] +: 32], now_b = low_b ? low_qb : qb[32*b[3:0] +: 32];
	wire        fresh_a = st == LOOK && !use_io && xh_re_a && !have_a, fresh_b = st == LOOK && !use_io && xh_re_b && !have_b;
	assign xh_rd_a = {4'd0, fresh_a ? now_a : hold_a};
	assign xh_rd_b = {4'd0, fresh_b ? now_b : hold_b};
	assign io_rdata = now_a;
	assign io_ack = st == LOOK && use_io && done;
	assign vm_ce = !pend || (st == LOOK && !use_io && done);

	reg victim_wait;
	always @(posedge clk) victim_wait <= st == VICTIM && !victim_wait;
	always @(posedge clk) if (!resetn) begin
		st <= INIT; sweep <= 0; served <= xh_req; have_a <= 1'b0; have_b <= 1'b0; io_turn <= 1'b0; l_req <= 1'b0; misses <= 0; writebacks <= 0; port_b <= 1'b0;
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
			if (victim_wait) begin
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

// one word written or read at wa, another read at ra
module heap_bram #(parameter integer AW = 11, parameter integer W = 32) (
	input wire clk, input wire we, input wire [AW-1:0] wa, input wire [W-1:0] wd, input wire [AW-1:0] ra, output reg [W-1:0] qa, output reg [W-1:0] qb);
	(* ram_style = "block" *) reg [W-1:0] mem [0:(1<<AW)-1];
	always @(posedge clk) begin
		if (we) mem[wa] <= wd; else qa <= mem[wa];
		qb <= mem[ra];
	end
endmodule
`default_nettype wire
