# mkcore.py <vc707-ddr3's core> <out>: every RAM a program can see is in the DDR3, behind mcache.v
import sys
s=open(sys.argv[1]).read()
def r(a,b,n=1):
    global s
    assert s.count(a)==n,(s.count(a),a); s=s.replace(a,b)
def cut(a,b,new,keep_b=True):
    global s
    assert s.count(a)==1,(s.count(a),a); i=s.index(a); j=s.index(b,i); s=s[:i]+new+s[j if keep_b else j+len(b):]
# ---- the head: what moved
i=s.index("//   0x3000, 0x3001"); s=s[:i]+"""//   MEMORY.  One gigabyte of DDR3, 2^28 words, holds everything a program can write; mcache.v is in front of it:
//     words 0x0000000  the heap: a program's constants, then two semi-spaces       704 MB
//           0xB000000  the RAM disk                                                256 MB   bytes 0x10000000..0x1FFFFFFF of this space
//           0xF000000  the program's code                                           16 MB   bytes 0x200000..0x11FFFFF
//           0xF400000  the stack (256K words of it are used)                        16 MB
//           0xF800000  the globals (8K words)                                       16 MB
//           0xFC00000  the staging RAM                                              16 MB   bytes 0x10000..0xFFFFF
//     Where the text here gives other places or sizes for the code, the disk or the staging RAM, it is of the board before this one.
//   0x20000000..0x2003FFFF  the boot ROM's spare part: a program image put in the bitstream (preload.py)
//   0x300c  w  whose misses 0x3008 counts: 0 heap, 1 stack, 2 globals, 3 code
//   0x300f  r  1: a cache lost something before there was a DDR3 to put it in
"""+s[i:]
# ---- sizes
cut("	localparam integer DISK_WORDS  = 0;","	// 36 bits, not 32","""	localparam [27:0] AT_DISK = 28'hB000000, AT_CODE = 28'hF000000, AT_STACK = 28'hF400000, AT_GLOBALS = 28'hF800000, AT_STAGE = 28'hFC00000;
	localparam integer STACK_AW = 18;
	localparam integer GLOBALS_AW  = 13;      // see the VM instantiation

""")
r("	reg [31:0] disk_ram  [0:DISK_ALLOC-1];\n","")
r("	reg  [17:0] prog_words /*verilator public_flat_rd*/;   // 18 bits: 131072 does not fit in 17\n","	reg  [23:0] prog_words /*verilator public_flat_rd*/;\n")
# ---- the sequencer: a word at a time from wherever it is to wherever it goes, through the caches
cut("	reg        seq_data_ready; ","	reg        code_inplace;","""	reg [1:0]  seq_ph;                 // reading the word, having it, writing it
	reg        seq_req, seq_we;
	reg [27:0] seq_at;
	reg [31:0] seq_w;
	reg [23:0] seq_i, seq_n;           // word index within the current section, its length
	reg [23:0] stage_code, stage_heap, stage_globals;   // section lengths in words, set by the loader
""")
r("	reg [17:0] inplace_words;\n	reg [16:0] base_code, base_heap, base_globals;","	reg [23:0] inplace_words;\n	reg [25:0] base_code, base_heap, base_globals;")
cut("	reg        load_we, load_globals;\n","	reg        boot_req;\n","	reg [XAW-1:0] image_words;\n")
r("	reg [17:0] desc_val;\n	reg [17:0] set_pw_val;\n","	reg [25:0] desc_val;\n	reg [23:0] set_pw_val;\n")
cut("	reg  [31:0] disk_q;\n","	wire vm_reset = !resetn || vm_hold;","""	wire       sb_ack;
	wire [31:0] sb_rdata;
	wire [27:0] seq_src = (seq_from_disk ? AT_DISK : AT_STAGE) + {2'd0, seq_i} + {2'd0, (seq_state == SEQ_CODE) ? base_code : (seq_state == SEQ_HEAP) ? base_heap : base_globals};
	wire [27:0] seq_dst = {2'd0, seq_i} + ((seq_state == SEQ_CODE) ? AT_CODE : (seq_state == SEQ_HEAP) ? 28'd0 : AT_GLOBALS);
	wire        seq_fill = seq_state == SEQ_GLOBALS && seq_i >= {8'd0, glob_count};        // a global slot the image does not give: Val_int(0)
	always @(posedge clk_sys) begin
		if (set_pw) prog_words <= set_pw_val;
		if (desc_we) case (desc_sel)
			3'd0: stage_code    <= desc_val[23:0];
			3'd1: stage_heap    <= desc_val[23:0];
			3'd2: stage_globals <= desc_val[23:0];
			3'd3: base_code     <= desc_val;
			3'd4: base_heap     <= desc_val;
			3'd5: base_globals  <= desc_val;
			3'd6: begin inplace_words <= desc_val[23:0]; code_inplace <= 1'b1; end   // 0x1016: the code is already where it runs
			default: ;
		endcase
		if (!resetn) begin
			seq_state <= SEQ_RESIDENT; seq_from_stage <= 1'b0; seq_i <= 24'd0; seq_ph <= 2'd0; seq_req <= 1'b0; vm_hold <= 1'b1;
			code_bank <= 1'b0; seq_from_disk <= 1'b0; resident_pending <= 1'b0; code_inplace <= 1'b0;
		end else case (seq_state)
			SEQ_RESIDENT: begin             // the ROM's three-word description, then the heap copy
				rh_i <= 3'd0; seq_i <= 24'd0; seq_ph <= 2'd0; seq_state <= SEQ_RHDR;
			end
			SEQ_RHDR: begin                 // word k is in rom_q the cycle after its address
				rh_i <= rh_i + 3'd1;
				case (rh_i)
					3'd1: res_heap <= rom_q[15:0];
					3'd2: res_glob <= rom_q[15:0];
					3'd3: begin res_prog <= rom_q[15:0]; seq_n <= {8'd0, res_heap}; seq_state <= SEQ_HEAP; end
					default: ;
				endcase
			end
			SEQ_CODE, SEQ_HEAP, SEQ_GLOBALS: case (seq_ph)
				2'd0: if (seq_i == seq_n) begin            // section done: the next
					seq_i <= 24'd0;
					case (seq_state)
						SEQ_CODE: begin seq_n <= stage_heap; seq_state <= SEQ_HEAP; end
						SEQ_HEAP: begin   // every global slot: no stale pointers for the GC
							seq_n <= 24'd1 << GLOBALS_AW;
							glob_count <= seq_from_stage ? stage_globals[15:0] : res_glob;
							seq_state <= SEQ_GLOBALS;
						end
						default: seq_state <= SEQ_START;
					endcase
				end else begin                             // the ROM's word is in rom_q next clock; the caches say when
					seq_at <= seq_src; seq_we <= 1'b0; seq_req <= seq_from_stage && !seq_fill; seq_ph <= 2'd1;
				end
				2'd1: if (!seq_req || sb_ack) begin
					seq_w <= seq_fill ? 32'd1 : seq_from_stage ? sb_rdata : rom_q;
					seq_req <= 1'b0; seq_ph <= 2'd2;
				end
				2'd2: begin seq_at <= seq_dst; seq_we <= 1'b1; seq_req <= 1'b1; seq_ph <= 2'd3; end
				default: if (sb_ack) begin seq_req <= 1'b0; seq_i <= seq_i + 24'd1; seq_ph <= 2'd0; end
			endcase
			SEQ_START: begin
				brk_base <= code_inplace ? inplace_words : stage_code;
				image_words <= seq_from_stage ? {4'd0, stage_heap} : {12'd0, res_heap};
				code_bank   <= seq_from_stage;
				prog_words  <= code_inplace ? inplace_words : stage_code;
				code_inplace <= 1'b0;
				seq_state   <= SEQ_RUN;         // the VM leaves reset next cycle
			end
			SEQ_RUN: begin
				vm_hold <= 1'b0;
				if (resident_req) resident_pending <= 1'b1;
				if (resident_pending && uart_idle) begin   // back to what a reset brings, with the disk as it is
					resident_pending <= 1'b0; vm_hold <= 1'b1; seq_from_stage <= 1'b0; seq_from_disk <= 1'b0; code_bank <= 1'b0;
					seq_i <= 24'd0; seq_ph <= 2'd0; seq_state <= SEQ_RESIDENT;
				end else if (boot_req || boot_disk_req) begin
					vm_hold <= 1'b1; seq_from_stage <= 1'b1; seq_from_disk <= boot_disk_req;
					seq_n <= stage_code; seq_i <= 24'd0; seq_ph <= 2'd0; seq_state <= SEQ_CODE;
				end
			end
			default: seq_state <= SEQ_RUN;
		endcase
	end
""")
# ---- fetching
r("	wire [31:0] code_prog_q;   // one registered output each: the block RAM's\n","	wire [31:0] code_prog_q;   // and whether the code cache had it\n	wire        code_hit;\n")
r("	wire        code_valid = code_q_valid && code_q_pc == pc;\n","	wire        code_here  = code_q_valid && code_q_pc == pc;\n	wire        code_valid = code_here && (!code_bank || !fetch_in_range || code_hit);\n")
r("	reg  [17:0] brk_base;\n","	reg  [23:0] brk_base;\n"); r("pc >= {6'd0, brk_base}","pc >= brk_base")
r("(fetch_pc < {6'd0, prog_words})","(fetch_pc < prog_words)")
r("		code_q_valid <= !vm_reset && !code_wr;\n","		code_q_valid <= !vm_reset;\n")
# a word once offered stays until the processor goes on to another.  The fetch unit read ahead past it and had it only every other clock: the processor
# looks every other clock too in one state (S_ALLOC_FIELD), and a miss could put the two out of step for ever
r("	wire        code_valid = code_here && (!code_bank || !fetch_in_range || code_hit);\n","""	wire        code_now   = code_here && (!code_bank || !fetch_in_range || code_hit);
	reg  [23:0] keep_pc;
	reg  [31:0] keep_q;
	reg         keep_valid, keep_in;
	wire        code_kept  = keep_valid && keep_pc == pc;
	wire        code_valid = code_kept || code_now;
""")
r("	wire [31:0] code_rdata = !fetch_in_range ?","	wire [31:0] code_rdata = code_kept ? keep_q : !fetch_in_range ?")
r("		code_q_valid <= !vm_reset;\n","""		code_q_valid <= !vm_reset;
		// not across a change to the code: any write to it forgets the word
		if (vm_reset || (xio_req && xio_we)) keep_valid <= 1'b0;
		else if (code_now && !code_kept) begin keep_valid <= 1'b1; keep_pc <= pc; keep_q <= code_rdata; keep_in <= fetch_in_range; end
""")
r(".code_oob(!fetch_in_range || brk_hit)",".code_oob(!(code_kept ? keep_in : fetch_in_range) || brk_hit)")
# and the processor's clock waits for its code as it does for its data: S_DECIDE_IMM takes the word after an opcode without asking whether it has come
r("		.trap_ready(trap_ready), .trap_result(trap_result),\n","		.trap_ready(trap_answer), .trap_result(trap_result),\n")
r("	reg         trap_ready;\n","""	reg         trap_ready, trap_kept;
	wire        trap_answer = trap_ready || trap_kept;      // until the processor has had a clock to take it
	always @(posedge clk_sys) trap_kept <= trap_answer && !vm_ce && !vm_reset;
""")
# ---- the processor
r("	wire [14:0] vm_sp;\n","	wire [STACK_AW-1:0] vm_sp;\n"); r(".sp(vm_sp), .accu(vm_accu)",".sp(vm_sp[14:0]), .accu(vm_accu)")
r("		.STACK_AW      (15),\n","		.STACK_AW      (STACK_AW),\n")
i=s.index("		.load_we(load_we && load_globals)"); j=s.index("	reg [1:0] ddr_done_s",i)
s=s[:i]+"""		.xs_req(xs_req), .xs_re_a(xs_re_a), .xs_re_b(xs_re_b), .xs_we_a(xs_we_a), .xs_addr_a(xs_addr_a), .xs_addr_b(xs_addr_b), .xs_wd_a(xs_wd_a), .xs_rd_a({4'd0, xs_rd_a}), .xs_rd_b({4'd0, xs_rd_b}),
		.xg_req(xg_req), .xg_re_a(xg_re_a), .xg_re_b(xg_re_b), .xg_we_a(xg_we_a), .xg_addr_a(xg_addr_a), .xg_addr_b(xg_addr_b), .xg_wd_a(xg_wd_a), .xg_rd_a({4'd0, xg_rd_a}), .xg_rd_b({4'd0, xg_rd_b}),
		.load_we(1'b0), .load_globals(1'b0), .load_addr({XAW{1'b0}}), .load_data(36'd0), .image_heap_words(image_words));

	// ─── memory ──────────────────────────────────────────────────────────
	// The processor's clock stops while an access is not finished; nothing else does.
	wire vm_ce, clk_vm;
`ifdef DDR_SIM
	assign clk_vm = clk_vm_sim; assign vm_ce_sim = vm_ce;       // the testbench gates it: no race between the two clocks
`else
	// from the clock generator itself, beside clk_sys's own buffer: fed from clk_sys it would be late, and take what clk_sys has just changed
	BUFGCE vm_clock (.I(clk_sys_raw), .CE(vm_ce), .O(clk_vm));
`endif
	wire ready;                        // the DDR3 is calibrated: until then the caches are all the memory there is
	wire xh_req, xh_re_a, xh_re_b, xh_we_a, xs_req, xs_re_a, xs_re_b, xs_we_a, xg_req, xg_re_a, xg_re_b, xg_we_a;
	wire [XAW-1:0] xh_addr_a, xh_addr_b;
	wire [STACK_AW-1:0] xs_addr_a, xs_addr_b;
	wire [GLOBALS_AW-1:0] xg_addr_a, xg_addr_b;
	wire [35:0] xh_wd_a, xs_wd_a, xg_wd_a;
	wire [31:0] xh_rd_a, xh_rd_b, xs_rd_a, xs_rd_b, xg_rd_a, xg_rd_b;
	// where the dynamic heap starts and how long each semi-space is: each stops short of the top, as in ocaml4142_vm_rtl.sv.
	// With no DDR3 yet both have to be within the heap's cache, 32K words
	reg  [27:0] semi_set;              // 0x3006
	wire [XAW:0] xh_base = (image_words == 0) ? 29'd1 : {1'b0, image_words};
	wire [XAW:0] xh_semi = (ready && semi_set != 0) ? {1'b0, semi_set} : ((ready ? {1'b0, AT_DISK} : 29'h8000) - 29'd1 - xh_base) >> 1;

	// the side port: the sequencer's while the processor is in reset, the I/O space's otherwise; the address says whose cache
	reg         xio_req, xio_we;
	reg  [3:0]  xio_be;
	reg  [27:0] xio_at, xio_addr;
	reg  [31:0] xio_wdata, xio_w;
	reg  [15:0] xio_hi;
	wire        sb_req = seq_req || xio_req, sb_we = seq_req ? seq_we : xio_we;
	wire [3:0]  sb_be = seq_req ? 4'hF : xio_be;
	wire [27:0] sb_addr = seq_req ? seq_at : xio_at;
	wire [31:0] sb_wdata = seq_req ? seq_w : xio_w;
	wire [3:0]  sb_sel = (sb_addr[27:22] == 6'h3C) ? 4'd8 : (sb_addr[27:22] == 6'h3D) ? 4'd2 : (sb_addr[27:22] == 6'h3E) ? 4'd4 : 4'd1, ack4, l4_req, l4_we, l4_ack;
	wire [31:0] rd_h, rd_s, rd_g, rd_c;
	wire [95:0] l4_addr; wire [2047:0] l4_wdata;
	assign sb_ack = ack4 != 0;
	assign sb_rdata = ack4[0] ? rd_h : ack4[1] ? rd_s : ack4[2] ? rd_g : rd_c;
	wire [2:0] ce, lost;
	assign vm_ce = &ce && (code_valid || vm_reset);
	wire [31:0] miss_h, miss_s, miss_g, miss_c, wb_h, wb_s, wb_g;
	wire [511:0] l_rdata, l_wdata; wire l_req, l_we, l_ack; wire [23:0] l_addr;
	mcache #(.IDX(11)) heap (.clk(clk_sys), .resetn(resetn), .ready(ready), .lost(lost[0]), .vm_ce(ce[0]), .xh_req(xh_req), .xh_re_a(xh_re_a), .xh_re_b(xh_re_b), .xh_we_a(xh_we_a),
		.xh_addr_a(xh_addr_a), .xh_addr_b(xh_addr_b), .xh_wd_a(xh_wd_a[31:0]), .xh_rd_a(xh_rd_a), .xh_rd_b(xh_rd_b),
		.io_req(sb_req && sb_sel[0]), .io_we(sb_we), .io_be(sb_be), .io_addr(sb_addr), .io_wdata(sb_wdata), .io_rdata(rd_h), .io_ack(ack4[0]),
		.l_req(l4_req[0]), .l_we(l4_we[0]), .l_addr(l4_addr[23:0]), .l_wdata(l4_wdata[511:0]), .l_rdata(l_rdata), .l_ack(l4_ack[0]), .misses(miss_h), .writebacks(wb_h));
	mcache #(.IDX(10)) stack (.clk(clk_sys), .resetn(resetn), .ready(ready), .lost(lost[1]), .vm_ce(ce[1]), .xh_req(xs_req), .xh_re_a(xs_re_a), .xh_re_b(xs_re_b), .xh_we_a(xs_we_a),
		.xh_addr_a(AT_STACK | {{XAW-STACK_AW{1'b0}}, xs_addr_a}), .xh_addr_b(AT_STACK | {{XAW-STACK_AW{1'b0}}, xs_addr_b}), .xh_wd_a(xs_wd_a[31:0]), .xh_rd_a(xs_rd_a), .xh_rd_b(xs_rd_b),
		.io_req(sb_req && sb_sel[1]), .io_we(sb_we), .io_be(sb_be), .io_addr(sb_addr), .io_wdata(sb_wdata), .io_rdata(rd_s), .io_ack(ack4[1]),
		.l_req(l4_req[1]), .l_we(l4_we[1]), .l_addr(l4_addr[47:24]), .l_wdata(l4_wdata[1023:512]), .l_rdata(l_rdata), .l_ack(l4_ack[1]), .misses(miss_s), .writebacks(wb_s));
	// (the processor never reads two globals at once: its second port stays tied off)
	mcache #(.IDX(10)) globals (.clk(clk_sys), .resetn(resetn), .ready(ready), .lost(lost[2]), .vm_ce(ce[2]), .xh_req(xg_req), .xh_re_a(xg_re_a), .xh_re_b(1'b0), .xh_we_a(xg_we_a),
		.xh_addr_a(AT_GLOBALS | {{XAW-GLOBALS_AW{1'b0}}, xg_addr_a}), .xh_addr_b(AT_GLOBALS), .xh_wd_a(xg_wd_a[31:0]), .xh_rd_a(xg_rd_a), .xh_rd_b(xg_rd_b),
		.io_req(sb_req && sb_sel[2]), .io_we(sb_we), .io_be(sb_be), .io_addr(sb_addr), .io_wdata(sb_wdata), .io_rdata(rd_g), .io_ack(ack4[2]),
		.l_req(l4_req[2]), .l_we(l4_we[2]), .l_addr(l4_addr[71:48]), .l_wdata(l4_wdata[1535:1024]), .l_rdata(l_rdata), .l_ack(l4_ack[2]), .misses(miss_g), .writebacks(wb_g));
	icache #(.IDX(10)) code (.clk(clk_sys), .resetn(resetn), .f_addr(AT_CODE | {6'd0, fetch_pc[21:0]}), .f_q(code_prog_q), .f_hit(code_hit),
		.f_want(code_bank && code_here && fetch_in_range && !code_hit && !code_kept && !vm_reset),
		.io_req(sb_req && sb_sel[3]), .io_we(sb_we), .io_be(sb_be), .io_addr(sb_addr), .io_wdata(sb_wdata), .io_rdata(rd_c), .io_ack(ack4[3]),
		.l_req(l4_req[3]), .l_we(l4_we[3]), .l_addr(l4_addr[95:72]), .l_wdata(l4_wdata[2047:1536]), .l_rdata(l_rdata), .l_ack(l4_ack[3]), .misses(miss_c));
	line_arb arb (.clk(clk_sys), .resetn(resetn), .req(l4_req), .we(l4_we), .addr(l4_addr), .wdata(l4_wdata), .ack(l4_ack),
		.l_req(l_req), .l_we(l_we), .l_addr(l_addr), .l_wdata(l_wdata), .l_ack(l_ack));
	reg [1:0] count_sel;
	wire [31:0] misses = count_sel == 0 ? miss_h : count_sel == 1 ? miss_s : count_sel == 2 ? miss_g : miss_c;
	wire [31:0] writebacks = count_sel == 0 ? wb_h : count_sel == 1 ? wb_s : wb_g;
"""+s[s.index("	wire        reg_done;\n",i):j]+"	assign ready = ddr_done_s[1];\n"+s[j:]
# ---- the I/O space
r("IO_DREG = 4'd9, IO_DWORD = 4'd10;","IO_DREG = 4'd9, IO_DWORD = 4'd10, IO_MEM = 4'd11;")
r("io_addr >= 32'h10000 && io_addr < 32'h50000;","io_addr >= 32'h10000 && io_addr < 32'h100000;")
r("	wire [15:0] stage_idx = (io_addr - 32'h10000) >> 2;      // the staging RAM: 256 KiB at 0x10000\n","")
cut("	wire io_is_code = ","	// The SD host","""	wire io_is_code = io_addr >= 32'h200000 && io_addr < 32'h1200000;
	wire io_is_disk = io_addr[31:28] == 4'd1;
	wire io_is_rom  = io_addr[31:18] == 14'h0800;           // 0x20000000, 256 KiB
	wire [31:0] code_off = io_addr - 32'h200000, stage_off = io_addr - 32'h10000;
	wire [27:0] io_mem_at = io_is_disk ? AT_DISK + {2'd0, io_addr[27:2]} : io_is_code ? AT_CODE | {6'd0, code_off[23:2]} : AT_STAGE | {10'd0, stage_off[19:2]};

""")
r("	wire [16:0] disk_idx = (io_addr - 32'h100000) >> 2;\n","")
cut("	wire [31:0] io_read_word = ","	always @(posedge clk_sys) begin\n		trap_ready <= 1'b0;","""	wire [31:0] io_read_word = (io_state == IO_PKT_READ) ? pa_rdata : stage_q;

	// The boot ROM's spare part: an image in the bitstream.  Nothing needs to write it, but a RAM nobody can write is one the tools may remove.
	wire [31:0] stage_q;
	tdp_ram32 #(.AW(16)) boot_rom (.clk(clk_sys), .a_addr(16'd0), .a_q(),
		.b_en(io_new && io_is_rom), .b_addr(io_addr[17:2]),
		.b_be(io_write ? (4'b0001 << io_addr[1:0]) : 4'b0000), .b_data({4{trap_arg1[7:0]}}), .b_q(stage_q));

""")
r("heap_ddr <= 1'b0; semi_set","count_sel <= 2'd0; semi_set")
r("begin xio_we <= 1'b0; xio_req <= 1'b1; trap_ready","begin xio_at <= xio_addr; xio_we <= 1'b0; xio_req <= 1'b1; trap_ready")
r("begin xio_wdata[31:16] <= trap_arg1[15:0]; xio_we","begin xio_at <= xio_addr; xio_be <= 4'hF; xio_w <= {trap_arg1[15:0], xio_wdata[15:0]}; xio_we")
r("						4'h5: if (io_write) heap_ddr <= trap_arg1[0];\n","")
r("						4'hd: trap_result","						4'hc: if (io_write) count_sel <= trap_arg1[1:0];\n						4'hf: trap_result <= {31'd0, lost != 0};\n						4'hd: trap_result")
r("""				end else if (io_is_disk) begin
					if (io_read) io_state <= IO_DISK_READ;
					else begin trap_ready <= 1'b1; io_state <= IO_DONE; end
""","""				end else if (io_is_disk || io_is_code || io_is_stage) begin
					xio_at <= io_mem_at; xio_be <= 4'b0001 << io_addr[1:0]; xio_w <= {4{trap_arg1[7:0]}}; xio_we <= io_write; xio_req <= 1'b1; io_state <= IO_MEM;
""")
r("""				end else if (io_is_code) begin
					if (io_read) io_state <= IO_CODE_READ;   // block RAM data next cycle
					else begin trap_ready <= 1'b1; io_state <= IO_DONE; end
""","")
r("end else if (io_is_packet || io_is_stage) begin","end else if (io_is_packet || io_is_rom) begin")
r("{14'd0, prog_words}","{8'd0, prog_words}"); r("trap_result <= DISK_WORDS * 4;","trap_result <= 32'h10000000;")
r("set_pw_val <= trap_arg1[17:0];","set_pw_val <= trap_arg1[23:0];"); r("desc_val <= trap_arg1[17:0];","desc_val <= trap_arg1[25:0];")
r("IO_DWORD: if (xio_ack) begin\n				xio_req <= 1'b0; if (!xio_we) {xio_hi, trap_result[15:0]} <= xio_rdata;","IO_MEM: if (sb_ack) begin xio_req <= 1'b0; trap_result <= {24'd0, sb_rdata[8*io_lane +: 8]}; trap_ready <= 1'b1; io_state <= IO_DONE; end\n			IO_DWORD: if (sb_ack) begin\n				xio_req <= 1'b0; if (!xio_we) {xio_hi, trap_result[15:0]} <= sb_rdata;")
r("			IO_PKT_READ, IO_STAGE_READ, IO_CODE_READ, IO_DISK_READ: begin\n","			IO_PKT_READ, IO_STAGE_READ: begin\n")
r("if (trap_ready && !vm_ce) begin","if (0) begin")
open(sys.argv[2],'w').write(s)
