# mkcore.py <ethmin_vm_core.v> <out>: the board core with the heap outside the processor: vm_heap.v, ddr_bridge.v and their registers in the I/O space
import sys
s=open(sys.argv[1]).read()
def r(a,b,n=1):
    global s
    assert s.count(a)==n,(s.count(a),a); s=s.replace(a,b)
r("""//   0x100000..0x17FFFF  the RAM disk""","""//   0x3000, 0x3001  w  the address, low 16 bits and high 12, of a word of the DDR3
//   0x3002  r  read it: the low half      w  the low half of a word to write there
//   0x3003  r  the high half of that read  w  the high half: writes the word
//   0x3004  r  {error, calibrated}: what the calibration said of the DDR3
//   0x3005  w  1: programs booted from now on have their heap in the DDR3; 0: in block RAM
//   0x3006, 0x3007  w  the size of each of its semi-spaces in words, low 14 bits and high 14 (0, as after a reset: all there is)
//   0x3008..0x300b  r  the cache's misses and lines written back, low and high halves
//   0x4000..0x4FFF  the DDR3 controller's registers, in halves (io/ddr3.ml)
//   0x100000..0x17FFFF  the RAM disk""")
r("""	input  wire        sd_detect
);
""","""	input  wire        sd_detect,
`ifdef DDR_SIM
	input  wire        clk_vm_sim,
	output wire        vm_ce_sim,
`endif
	input  wire        clk_sys_raw,   // clk_sys before its clock buffer
	// LiteDRAM (litedram_core.v), on its own clock
	input  wire        dclk, drst, ddr_done, ddr_error,
	output wire        wb_cyc, wb_we,
	output wire [29:0] wb_adr,
	output wire [31:0] wb_dat_w,
	input  wire [31:0] wb_dat_r,
	input  wire        wb_ack,
	output wire        cmd_valid, cmd_we,
	output wire [23:0] cmd_addr,
	input  wire        cmd_ready,
	output wire        wdata_valid,
	output wire [511:0] wdata,
	input  wire        wdata_ready, rdata_valid,
	input  wire [511:0] rdata
);
	localparam integer XAW = 28;      // the heap's address: words of 1 GB
""")
r("		.HEAP_AW       (HEAP_AW),","		.HEAP_AW       (XAW),")
r("		.clk(clk_sys), .reset(vm_reset),\n		.pc(pc)","		.clk(clk_vm), .reset(vm_reset),\n		.pc(pc)")
r("		.load_we(load_we), .load_globals(load_globals), .load_addr(load_addr),\n		.load_data(load_data), .image_heap_words(image_words));",
"""		.xh_req(xh_req), .xh_re_a(xh_re_a), .xh_re_b(xh_re_b), .xh_we_a(xh_we_a), .xh_addr_a(xh_addr_a), .xh_addr_b(xh_addr_b),
		.xh_wd_a(xh_wd_a), .xh_rd_a(xh_rd_a), .xh_rd_b(xh_rd_b), .xh_base(xh_base), .xh_semi(xh_semi),
		.load_we(load_we && load_globals), .load_globals(load_globals), .load_addr({{XAW-HEAP_AW{1'b0}}, load_addr}),
		.load_data(load_data), .image_heap_words({{XAW-HEAP_AW{1'b0}}, image_words}));

	// ─── the heap: block RAM, and the DDR3 behind a cache ───────────────
	// The processor's clock stops while an access is not finished; nothing else does.
	wire vm_ce, clk_vm;
`ifdef DDR_SIM
	assign clk_vm = clk_vm_sim; assign vm_ce_sim = vm_ce;       // the testbench gates it: no race between the two clocks
`else
	// from the clock generator itself, beside clk_sys's own buffer: fed from clk_sys it would be late, and take what clk_sys has just changed
	BUFGCE vm_clock (.I(clk_sys_raw), .CE(vm_ce), .O(clk_vm));
`endif
	wire xh_req, xh_re_a, xh_re_b, xh_we_a;
	wire [XAW-1:0] xh_addr_a, xh_addr_b;
	wire [35:0] xh_wd_a, xh_rd_a, xh_rd_b;
	reg         heap_ddr;              // 0x3005: for the next program
	reg  [27:0] semi_set;              // 0x3006
	// where the dynamic heap starts and how long each semi-space is: each stops short of the top, as in ocaml4142_vm_rtl.sv
	wire        in_ddr = seq_from_stage && heap_ddr;
	wire [HEAP_AW-1:0] low_base = (image_words == 0) ? 18'd1 : image_words;
	wire [HEAP_AW-1:0] low_semi = (18'h3FFFF - low_base) >> 1;
	wire [XAW:0] xh_base = in_ddr ? 29'h0040000 : {{XAW+1-HEAP_AW{1'b0}}, low_base};
	wire [XAW:0] xh_semi = in_ddr ? (semi_set != 0 ? {1'b0, semi_set} : 29'h7FDFFFF) : {{XAW+1-HEAP_AW{1'b0}}, low_semi};
	reg         xio_req, xio_we;
	reg  [27:0] xio_addr;
	reg  [31:0] xio_wdata;
	reg  [15:0] xio_hi;
	wire [31:0] xio_rdata, misses, writebacks;
	wire        xio_ack, l_req, l_we, l_ack;
	wire [23:0] l_addr;
	wire [511:0] l_wdata, l_rdata;
	vm_heap #(.AW(XAW), .BRAM_AW(HEAP_AW)) heap (
		.clk(clk_sys), .resetn(resetn), .vm_ce(vm_ce),
		.xh_req(xh_req), .xh_re_a(xh_re_a), .xh_re_b(xh_re_b), .xh_we_a(xh_we_a), .xh_addr_a(xh_addr_a), .xh_addr_b(xh_addr_b),
		.xh_wd_a(xh_wd_a), .xh_rd_a(xh_rd_a), .xh_rd_b(xh_rd_b),
		.load_we(load_we && !load_globals), .load_addr(load_addr), .load_data(load_data[31:0]),
		.io_req(xio_req), .io_we(xio_we), .io_addr(xio_addr), .io_wdata(xio_wdata), .io_rdata(xio_rdata), .io_ack(xio_ack),
		.l_req(l_req), .l_we(l_we), .l_addr(l_addr), .l_wdata(l_wdata), .l_rdata(l_rdata), .l_ack(l_ack),
		.misses(misses), .writebacks(writebacks));
	wire        reg_done;
	wire [15:0] reg_rdata;
	wire io_is_ddr  = io_addr >= 32'h3000 && io_addr < 32'h3010;
	wire io_is_dreg = io_addr >= 32'h4000 && io_addr < 32'h5000;
	ddr_bridge bridge (
		.clk(clk_sys), .resetn(resetn),
		.reg_go(io_new && io_is_dreg), .reg_write(io_write), .reg_half(io_addr[0]), .reg_word(io_addr[11:1]), .reg_wdata(trap_arg1[15:0]),
		.reg_rdata(reg_rdata), .reg_done(reg_done),
		.l_req(l_req), .l_we(l_we), .l_addr(l_addr), .l_wdata(l_wdata), .l_rdata(l_rdata), .l_ack(l_ack),
		.dclk(dclk), .drst(drst), .wb_cyc(wb_cyc), .wb_we(wb_we), .wb_adr(wb_adr), .wb_dat_w(wb_dat_w), .wb_dat_r(wb_dat_r), .wb_ack(wb_ack),
		.cmd_valid(cmd_valid), .cmd_we(cmd_we), .cmd_addr(cmd_addr), .cmd_ready(cmd_ready),
		.wdata_valid(wdata_valid), .wdata(wdata), .wdata_ready(wdata_ready), .rdata_valid(rdata_valid), .rdata(rdata));
	reg [1:0] ddr_done_s, ddr_error_s;
	always @(posedge clk_sys) begin ddr_done_s <= {ddr_done_s[0], ddr_done}; ddr_error_s <= {ddr_error_s[0], ddr_error}; end""")
# a strobe of the processor's is one of ITS clocks long
r("	wire        putc_valid;\n","	wire        putc_raw;\n	wire        putc_valid = putc_raw && vm_ce;      // once, however long the clock is held\n")
r(".putc_valid(putc_valid), .putc_char(putc_char),\n		.dbg",".putc_valid(putc_raw), .putc_char(putc_char),\n		.dbg")
r("	wire io_new   = trap_valid &&","	wire io_new   = trap_valid && vm_ce &&")
r("	wire fp_new  = trap_valid &&","	wire fp_new  = trap_valid && vm_ce &&")
r("	                 IO_DISK_READ = 4'd7, IO_SDB_READ = 4'd8;","	                 IO_DISK_READ = 4'd7, IO_SDB_READ = 4'd8, IO_DREG = 4'd9, IO_DWORD = 4'd10;")
r("		rxf_pop    <= 1'b0;\n","		rxf_pop    <= 1'b0;\n		if (!resetn) begin heap_ddr <= 1'b0; semi_set <= 28'd0; xio_req <= 1'b0; end\n")
r("				if (io_is_disk) begin\n","""				if (io_is_dreg) io_state <= IO_DREG;
				else if (io_is_ddr) begin
					trap_ready <= 1'b1; io_state <= IO_DONE;
					case (io_addr[3:0])
						4'h0: if (io_write) xio_addr[15:0] <= trap_arg1[15:0];
						4'h1: if (io_write) xio_addr[27:16] <= trap_arg1[11:0];
						4'h2: if (io_write) xio_wdata[15:0] <= trap_arg1[15:0];
						      else begin xio_we <= 1'b0; xio_req <= 1'b1; trap_ready <= 1'b0; io_state <= IO_DWORD; end
						4'h3: if (io_write) begin xio_wdata[31:16] <= trap_arg1[15:0]; xio_we <= 1'b1; xio_req <= 1'b1; trap_ready <= 1'b0; io_state <= IO_DWORD; end
						      else trap_result <= {16'd0, xio_hi};
						4'h4: trap_result <= {30'd0, ddr_error_s[1], ddr_done_s[1]};
						4'h5: if (io_write) heap_ddr <= trap_arg1[0];
						4'h6: if (io_write) semi_set[13:0] <= trap_arg1[13:0];
						4'h7: if (io_write) semi_set[27:14] <= trap_arg1[13:0];
						4'h8: trap_result <= {16'd0, misses[15:0]};
						4'h9: trap_result <= {16'd0, misses[31:16]};
						4'ha: trap_result <= {16'd0, writebacks[15:0]};
						4'hb: trap_result <= {16'd0, writebacks[31:16]};
						default: trap_result <= 32'd0;
					endcase
				end else if (io_is_disk) begin
""")
r("			IO_SDB_READ: begin\n","""			IO_DREG: if (reg_done) begin trap_result <= {16'd0, reg_rdata}; trap_ready <= 1'b1; io_state <= IO_DONE; end
			IO_DWORD: if (xio_ack) begin
				xio_req <= 1'b0; if (!xio_we) {xio_hi, trap_result[15:0]} <= xio_rdata;
				trap_result[31:16] <= 16'd0; trap_ready <= 1'b1; io_state <= IO_DONE;
			end
			IO_SDB_READ: begin
""")
# Ctrl-C.  A 0x03 from the console makes one fetch "outside the program", which the processor answers with an exception, as it always has.  Only a fetch
# above the end of the program as it was booted: what a compiler has added since, its user's code, and never its own in the middle of something
r("//   0x4000..0x4FFF  the DDR3","//   0x300d  r  1: a Ctrl-C has come and has neither stopped anything nor been read from the console\n//   0x300e  r  1: the last exception of \"index out of bounds\" was a Ctrl-C (reading clears it)\n//   0x4000..0x4FFF  the DDR3")
r("	wire [23:0] fetch_pc = code_valid","	reg         brk_pend, brk_was, brk_ack;\n	reg  [17:0] brk_base;\n	wire        brk_hit = brk_pend && code_bank && pc >= {6'd0, brk_base};\n	wire [23:0] fetch_pc = code_valid")
r(".code_oob(!fetch_in_range)",".code_oob(!fetch_in_range || brk_hit)")
r(".freeze(vm_oob_hit)",".freeze(vm_oob_hit && !brk_hit)")
r("			SEQ_START: begin\n","			SEQ_START: begin\n				brk_base <= code_inplace ? inplace_words : {1'b0, stage_code};\n")
r("	reg         rxf_pop;\n","""	reg         rxf_pop;
	always @(posedge clk_sys)
		if (!resetn || vm_reset) begin brk_pend <= 1'b0; brk_was <= 1'b0; end
		else begin
			if (brk_ack) brk_was <= 1'b0;
			if (rxf_pop && rx_fifo[rxf_rp[7:0]] == 8'h03) brk_pend <= 1'b0;             // the program reads it itself
			if (vm_oob_hit && vm_ce && brk_hit) begin brk_pend <= 1'b0; brk_was <= 1'b1; end
			if (uart_rx_take && uart_rx_do[7:0] == 8'h03) brk_pend <= 1'b1;
		end
""")
r("		rxf_pop    <= 1'b0;\n","		rxf_pop    <= 1'b0;\n		brk_ack    <= 1'b0;\n")
r("						default: trap_result <= 32'd0;\n					endcase\n				end else if (io_is_disk)","						4'hd: trap_result <= {31'd0, brk_pend};\n						4'he: begin trap_result <= {31'd0, brk_was}; brk_ack <= 1'b1; end\n						default: trap_result <= 32'd0;\n					endcase\n				end else if (io_is_disk)")
# simulation: the processor must not be told an I/O is finished while its clock is stopped
r("endmodule\n`default_nettype wire","""`ifdef DDR_CHECK
	always @(posedge clk_sys) if (trap_ready && !vm_ce) begin $display("ERROR: an I/O answer while the clock is held"); $finish; end
`endif
endmodule
`default_nettype wire""")
open(sys.argv[2],'w').write(s)
