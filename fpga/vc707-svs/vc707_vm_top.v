// VC707 top for the OCaml bytecode VM through the SVS open flow: only I/O
// and clock buffers live here (as in xc7-bitstream-tools' vc707-telegraph);
// the behavioural design is vc707_vm_core, which the flow gate-maps.
module vc707_vm_top (
    input        clk200_p,
    input        clk200_n,
    input        cpu_reset,
    output       serial_tx,
    output [7:0] leds
);
  wire clk200_raw, clk200, clk_div, clk, cpu_reset_buf, serial_tx_i;
  wire [7:0] leds_i;

  IBUFDS #(.DIFF_TERM("TRUE"), .IBUF_LOW_PWR("FALSE"), .IOSTANDARD("LVDS"))
      ibufds (.I(clk200_p), .IB(clk200_n), .O(clk200_raw));
  BUFG bufg200 (.I(clk200_raw), .O(clk200));
  BUFG bufg25  (.I(clk_div),    .O(clk));
  IBUF ibuf_rst (.I(cpu_reset), .O(cpu_reset_buf));

  vc707_vm_core u_core (
      .clk200   (clk200),
      .clk      (clk),
      .clk_div  (clk_div),
      .cpu_reset(cpu_reset_buf),
      .serial_tx(serial_tx_i),
      .leds     (leds_i)
  );

  OBUF obuf_tx (.I(serial_tx_i), .O(serial_tx));
  OBUF obuf_l0 (.I(leds_i[0]), .O(leds[0]));
  OBUF obuf_l1 (.I(leds_i[1]), .O(leds[1]));
  OBUF obuf_l2 (.I(leds_i[2]), .O(leds[2]));
  OBUF obuf_l3 (.I(leds_i[3]), .O(leds[3]));
  OBUF obuf_l4 (.I(leds_i[4]), .O(leds[4]));
  OBUF obuf_l5 (.I(leds_i[5]), .O(leds[5]));
  OBUF obuf_l6 (.I(leds_i[6]), .O(leds[6]));
  OBUF obuf_l7 (.I(leds_i[7]), .O(leds[7]));
endmodule
