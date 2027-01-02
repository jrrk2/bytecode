# mktop.py <repo> <outdir>: the board's top and clock generator with the DDR3 added to them, and the pins
import sys
W,O=sys.argv[1:]; s=open(W+'/fpga/vc707-ethmin/vc707_ethmin_vm.v').read()
def r(a,b,n=1):
    global s
    assert s.count(a)==n,(s.count(a),a); s=s.replace(a,b)
r("module vc707_ethmin_vm (","module vc707_ddr3_vm (")
r("	output wire       eth_rst_n\n);","""	output wire       eth_rst_n,

	// the DDR3 SODIMM, 64 bits
	output wire [13:0] ddram_a,
	output wire [2:0]  ddram_ba,
	output wire        ddram_ras_n, ddram_cas_n, ddram_we_n, ddram_cs_n, ddram_cke, ddram_odt, ddram_reset_n,
	output wire        ddram_clk_p, ddram_clk_n,
	output wire [7:0]  ddram_dm,
	inout  wire [63:0] ddram_dq,
	inout  wire [7:0]  ddram_dqs_p, ddram_dqs_n
);""")
r("		.clk_sys(clk_sys), .clk_mac(clk_mac),\n","		.clk_sys(clk_sys), .clk_mac(clk_mac), .clk200_in(clk200_in), .clk_sys_raw(clk_sys_raw),\n")
r("	wire clk_sys, clk_mac, rst_sys_n, locked;\n","	wire clk_sys, clk_mac, rst_sys_n, locked, clk200_in, clk_sys_raw;\n")
r("	wire eth_clk, rx_clk;\n","""	// ─── the DDR3: its clocks, and LiteDRAM ──────────────────────────────
	wire dclk, clk400, clk200, ddr_locked, drst, ddr_done, ddr_error;
	clkgen_ddr3 clkgen_ddr (.clk200_in(clk200_in), .reset(IO_RST), .clk100(dclk), .clk400(clk400), .clk200(clk200), .locked(ddr_locked));
	wire wb_cyc, wb_we, wb_ack, cmd_valid, cmd_we, cmd_ready, wdata_valid, wdata_ready, rdata_valid;
	wire [29:0] wb_adr; wire [31:0] wb_dat_w, wb_dat_r; wire [23:0] cmd_addr; wire [511:0] wdata, rdata;
	litedram_core ddr3 (
		.clk(dclk), .clk4x(clk400), .clk200(clk200), .rst(~resetn | ~ddr_locked), .pll_locked(), .user_clk(), .user_rst(drst),
		.init_done(ddr_done), .init_error(ddr_error),
		.ddram_a(ddram_a), .ddram_ba(ddram_ba), .ddram_ras_n(ddram_ras_n), .ddram_cas_n(ddram_cas_n), .ddram_we_n(ddram_we_n), .ddram_cs_n(ddram_cs_n),
		.ddram_cke(ddram_cke), .ddram_odt(ddram_odt), .ddram_reset_n(ddram_reset_n), .ddram_clk_p(ddram_clk_p), .ddram_clk_n(ddram_clk_n),
		.ddram_dm(ddram_dm), .ddram_dq(ddram_dq), .ddram_dqs_p(ddram_dqs_p), .ddram_dqs_n(ddram_dqs_n),
		.user_port_vm_cmd_addr(cmd_addr), .user_port_vm_cmd_ready(cmd_ready), .user_port_vm_cmd_valid(cmd_valid), .user_port_vm_cmd_we(cmd_we),
		.user_port_vm_rdata_data(rdata), .user_port_vm_rdata_ready(1'b1), .user_port_vm_rdata_valid(rdata_valid),
		.user_port_vm_wdata_data(wdata), .user_port_vm_wdata_ready(wdata_ready), .user_port_vm_wdata_valid(wdata_valid), .user_port_vm_wdata_we({64{1'b1}}),
		.wb_ctrl_ack(wb_ack), .wb_ctrl_adr(wb_adr), .wb_ctrl_bte(2'b00), .wb_ctrl_cti(3'b000), .wb_ctrl_cyc(wb_cyc), .wb_ctrl_dat_r(wb_dat_r),
		.wb_ctrl_dat_w(wb_dat_w), .wb_ctrl_err(), .wb_ctrl_sel(4'hF), .wb_ctrl_stb(wb_cyc), .wb_ctrl_we(wb_we));

	wire eth_clk, rx_clk;
""")
r("		.clk_sys(clk_sys), .resetn(resetn),\n","""		.clk_sys(clk_sys), .resetn(resetn),
		.clk_sys_raw(clk_sys_raw), .dclk(dclk), .drst(drst), .ddr_done(ddr_done), .ddr_error(ddr_error),
		.wb_cyc(wb_cyc), .wb_we(wb_we), .wb_adr(wb_adr), .wb_dat_w(wb_dat_w), .wb_dat_r(wb_dat_r), .wb_ack(wb_ack),
		.cmd_valid(cmd_valid), .cmd_we(cmd_we), .cmd_addr(cmd_addr), .cmd_ready(cmd_ready),
		.wdata_valid(wdata_valid), .wdata(wdata), .wdata_ready(wdata_ready), .rdata_valid(rdata_valid), .rdata(rdata),
""")
open(O+'/vc707_ddr3_vm.v','w').write(s)
s=open(W+'/fpga/eth-rtl/clkgen_vc707.sv').read()
r("    output clk_mac,\n","    output clk_mac,\n    output clk_sys_raw,    // clk_sys before its buffer, for the processor's gated clock\n    output clk200_in,      // the board's clock as it comes in, for the DDR3's MMCM\n")
r("  logic clk_fb;\n","  logic clk_fb;\n  assign clk200_in = io_clk_buf;\n  assign clk_sys_raw = clk_sys_unbuf;\n")
s=s.rstrip()+"""

// The DDR3's clocks, as LiteX's S7MMCM makes them for vc707-litex-romlinux: 200 MHz x6 = 1.2 GHz, /12 /3 /6.
module clkgen_ddr3 (input clk200_in, input reset, output clk100, output clk400, output clk200, output locked);
  logic fb, c0, c1, c2;
  MMCME2_ADV #(
    .BANDWIDTH("OPTIMIZED"), .COMPENSATION("ZHOLD"), .STARTUP_WAIT("FALSE"), .DIVCLK_DIVIDE(1), .CLKFBOUT_MULT_F(6.000), .CLKFBOUT_PHASE(0.000),
    .CLKOUT0_DIVIDE_F(12.000), .CLKOUT0_PHASE(0.000), .CLKOUT0_DUTY_CYCLE(0.500), .CLKOUT1_DIVIDE(3), .CLKOUT1_PHASE(0.000), .CLKOUT1_DUTY_CYCLE(0.500),
    .CLKOUT2_DIVIDE(6), .CLKOUT2_PHASE(0.000), .CLKOUT2_DUTY_CYCLE(0.500), .CLKIN1_PERIOD(5.000)
  ) mmcm (
    .CLKFBOUT(fb), .CLKFBOUTB(), .CLKOUT0(c0), .CLKOUT0B(), .CLKOUT1(c1), .CLKOUT1B(), .CLKOUT2(c2), .CLKOUT2B(), .CLKOUT3(), .CLKOUT3B(), .CLKOUT4(), .CLKOUT5(), .CLKOUT6(),
    .CLKFBIN(fb), .CLKIN1(clk200_in), .CLKIN2(1'b0), .CLKINSEL(1'b1), .DADDR(7'h0), .DCLK(1'b0), .DEN(1'b0), .DI(16'h0), .DO(), .DRDY(), .DWE(1'b0),
    .PSCLK(1'b0), .PSEN(1'b0), .PSINCDEC(1'b0), .PSDONE(), .CLKINSTOPPED(), .CLKFBSTOPPED(), .LOCKED(locked), .PWRDWN(1'b0), .RST(reset));
  BUFG b0 (.I(c0), .O(clk100));
  BUFG b1 (.I(c1), .O(clk400));
  BUFG b2 (.I(c2), .O(clk200));
endmodule
"""
open(O+'/clkgen_ddr3.sv','w').write(s)
# pins: xc7-bitstream-tools' vc707_litex.py (_ddram64_io), which has them from Vivado's board file
pins=dict(a="A20 B19 C20 A19 A17 A16 D20 C18 D17 C19 B21 B17 A15 A21",ba="D21 C21 D18",ras_n="E20",cas_n="K17",we_n="F20",cs_n="J17",dm="M13 K15 F12 A14 C23 D25 C31 F31",
 dq="N14 N13 L14 M14 M12 N15 M11 L12 K14 K13 H13 J13 L16 L15 H14 J15 E15 E13 F15 E14 G13 G12 F14 G14 B14 C13 B16 D15 D13 E12 C16 D16 A24 B23 B27 B26 A22 B22 A25 C24 E24 D23 D26 C25 E23 D22 F22 E22 A30 D27 A29 C28 D28 B31 A31 A32 E30 F29 F30 F27 C30 E29 F26 D30",
 dqs_p="N16 K12 H16 C15 A26 F25 B28 E27",dqs_n="M16 J12 G16 C14 A27 E25 B29 E28",clk_p="H19",clk_n="G18",cke="K19",odt="H20",reset_n="C29")
std=dict(dq="SSTL15_T_DCI",dqs_p="DIFF_SSTL15",dqs_n="DIFF_SSTL15",clk_p="DIFF_SSTL15",clk_n="DIFF_SSTL15",reset_n="LVCMOS15")
x=open(W+'/fpga/vc707-ethmin/vc707_ethmin_vm_open.xdc').read().rstrip()+"\n\n# the DDR3 SODIMM\n"
for k,v in pins.items():
    v=v.split()
    for i,p in enumerate(v):
        n="ddram_%s"%k+("[%d]"%i if k in("a","ba","dm","dq","dqs_p","dqs_n") else "")
        x+="set_property -dict {PACKAGE_PIN %s IOSTANDARD %s SLEW FAST VCCAUX_IO HIGH} [get_ports {%s}]\n"%(p,std.get(k,"SSTL15"),n)
open(O+'/vc707_ddr3_vm.xdc','w').write(x)
