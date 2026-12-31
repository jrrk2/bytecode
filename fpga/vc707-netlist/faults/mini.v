// A small design with every kind of cell the VM's netlist has, for testing the layout check.
module mini_core(input clk, input rst, output tx, output [7:0] leds);
  reg [23:0] n = 0; always @(posedge clk) if (rst) n <= 0; else n <= n + 24'd1;                       // carry chain
  reg [15:0] l = 16'h1; always @(posedge clk) if (rst) l <= 16'h1; else l <= {l[14:0], l[15]^l[13]^l[12]^l[10]};
  reg [35:0] m [0:1023]; reg [35:0] mq; initial $readmemh("mini.hex", m);                             // block RAM
  always @(posedge clk) begin if (n[3]) m[n[13:4]] <= {l, n[19:0]}; mq <= m[l[9:0]]; end
  reg [7:0] f [0:63]; wire [7:0] fq = f[l[5:0]]; always @(posedge clk) if (n[2]) f[n[8:3]] <= l[7:0]; // distributed RAM
  wire signed [31:0] p = $signed(l) * $signed(mq[15:0]);                                              // multiplier
  reg [31:0] a = 0; always @(posedge clk) if (rst) a <= 0; else a <= a + (n[5] ? p : {24'd0, fq});
  reg [7:0] s = 0; always @(posedge clk) if (n[1:0] == 2'd0) case (n[7:2])                            // wide mux, enable
      6'd0: s <= a[7:0]; 6'd1: s <= a[15:8]; 6'd2: s <= a[23:16]; 6'd3: s <= a[31:24]; 6'd4: s <= mq[23:16]; 6'd5: s <= mq[31:24]; 6'd6: s <= fq;
      6'd7: s <= n[15:8]; 6'd8: s <= l[15:8]; 6'd9: s <= mq[7:0] ^ fq; 6'd10: s <= {4'd0, mq[35:32]}; default: s <= s ^ l[7:0]; endcase
  simpleuart #(.DEFAULT_DIV(108)) u(.clk(clk), .resetn(!rst), .ser_tx(tx), .ser_rx(1'b1), .reg_div_we(4'd0), .reg_div_di(32'd0), .reg_div_do(), .reg_dat_we(n[10]), .reg_dat_re(1'b0), .reg_dat_di({24'd0, s}), .reg_dat_do(), .reg_dat_wait());
  assign leds = s;
endmodule
module mini(input clk200_p, input clk200_n, input cpu_reset, output serial_tx, output [7:0] leds);
  wire r, c, i, tx; wire [7:0] q; IBUFDS #(.DIFF_TERM("TRUE"), .IBUF_LOW_PWR("FALSE"), .IOSTANDARD("LVDS")) b0(.I(clk200_p), .IB(clk200_n), .O(r));
  reg [3:0] d = 0; wire c2; BUFG b1(.I(r), .O(c2)); always @(posedge c2) d <= d + 4'd1; BUFG b2(.I(d[3]), .O(c)); IBUF b3(.I(cpu_reset), .O(i));
  mini_core u(.clk(c), .rst(i), .tx(tx), .leds(q)); OBUF o(.I(tx), .O(serial_tx));
  genvar g; generate for (g = 0; g < 8; g = g + 1) begin : L OBUF ol(.I(q[g]), .O(leds[g])); end endgenerate
endmodule
