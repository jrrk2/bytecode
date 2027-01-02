// ddr_bridge.v: between the processor's clock and LiteDRAM's (litedram_core.v, 100 MHz, not related to it).
//   registers   the boot loader's window on the controller's registers: 16-bit halves, as io/ddr3.ml describes
//   lines       one 64-byte line at a time for vm_heap.v
// Each crossing is one bit that changes, through two flip-flops, with everything it speaks for held still until the answer has come back.
`default_nettype none
module ddr_bridge (
	input  wire         clk, resetn,
	// registers: reg_go for one clock; reg_done for one clock when it is finished.  reg_half 1 is the high half
	input  wire         reg_go, reg_write, reg_half,
	input  wire [10:0]  reg_word,
	input  wire [15:0]  reg_wdata,
	output wire [15:0]  reg_rdata,
	output reg          reg_done,
	// lines
	input  wire         l_req, l_we,
	input  wire [23:0]  l_addr,
	input  wire [511:0] l_wdata,
	output wire [511:0] l_rdata,
	output reg          l_ack,
	// LiteDRAM
	input  wire         dclk, drst,
	output reg          wb_cyc, wb_we,
	output wire [29:0]  wb_adr,
	output wire [31:0]  wb_dat_w,
	input  wire [31:0]  wb_dat_r,
	input  wire         wb_ack,
	output reg          cmd_valid,
	output wire         cmd_we,
	output wire [23:0]  cmd_addr,
	input  wire         cmd_ready,
	output reg          wdata_valid,
	output wire [511:0] wdata,
	input  wire         wdata_ready,
	input  wire         rdata_valid,
	input  wire [511:0] rdata
);
	// ─── the processor's side ────────────────────────────────────────────
	reg [15:0] hi_w; reg [31:0] q; reg r_tgl, r_we, r_busy; reg [10:0] r_word; reg [31:0] r_w; (* ASYNC_REG = "TRUE" *) reg [2:0] r_back;
	reg l_tgl, l_busy; (* ASYNC_REG = "TRUE" *) reg [2:0] l_back; reg r_ack, l_done; reg [31:0] r_q; reg [511:0] l_q;
	assign reg_rdata = reg_half ? q[31:16] : q[15:0];
	assign l_rdata = l_q;
	always @(posedge clk) begin
		reg_done <= 1'b0; l_ack <= 1'b0; r_back <= {r_back[1:0], r_ack}; l_back <= {l_back[1:0], l_done};
		if (!resetn) begin r_tgl <= 1'b0; l_tgl <= 1'b0; r_busy <= 1'b0; l_busy <= 1'b0; r_back <= 3'd0; l_back <= 3'd0; hi_w <= 16'd0; end
		else begin
			if (reg_go) begin
				if (reg_half) begin if (reg_write) hi_w <= reg_wdata; reg_done <= 1'b1; end      // the high half: kept, or kept from the read
				else begin r_we <= reg_write; r_word <= reg_word; r_w <= {hi_w, reg_wdata}; hi_w <= 16'd0; r_tgl <= !r_tgl; r_busy <= 1'b1; end
			end else if (r_busy && r_back[1] == r_tgl) begin r_busy <= 1'b0; reg_done <= 1'b1; if (!r_we) q <= r_q; end
			if (l_req && !l_busy && !l_ack) begin l_tgl <= !l_tgl; l_busy <= 1'b1; end
			else if (l_busy && l_back[1] == l_tgl) begin l_busy <= 1'b0; l_ack <= 1'b1; end
		end
	end
	// ─── LiteDRAM's side ─────────────────────────────────────────────────
	(* ASYNC_REG = "TRUE" *) reg [1:0] r_s, l_s; reg l_act;
	assign wb_adr = {19'd0, r_word}; assign wb_dat_w = r_w;
	assign cmd_we = l_we; assign cmd_addr = l_addr; assign wdata = l_wdata;
	always @(posedge dclk) begin
		r_s <= {r_s[0], r_tgl}; l_s <= {l_s[0], l_tgl};
		if (drst) begin wb_cyc <= 1'b0; cmd_valid <= 1'b0; wdata_valid <= 1'b0; r_ack <= 1'b0; l_done <= 1'b0; l_act <= 1'b0; r_s <= 2'd0; l_s <= 2'd0; end
		else begin
			if (!wb_cyc && r_s[1] != r_ack) begin wb_cyc <= 1'b1; wb_we <= r_we; end
			else if (wb_cyc && wb_ack) begin wb_cyc <= 1'b0; r_q <= wb_dat_r; r_ack <= r_s[1]; end
			if (!l_act) begin if (l_s[1] != l_done) begin l_act <= 1'b1; cmd_valid <= 1'b1; wdata_valid <= l_we; end end
			else begin
				if (cmd_ready) cmd_valid <= 1'b0;
				if (wdata_ready) wdata_valid <= 1'b0;
				if (!l_we && rdata_valid) begin l_q <= rdata; l_act <= 1'b0; l_done <= l_s[1]; end
				if (l_we && !cmd_valid && !wdata_valid) begin l_act <= 1'b0; l_done <= l_s[1]; end
			end
		end
	end
endmodule
`default_nettype wire
