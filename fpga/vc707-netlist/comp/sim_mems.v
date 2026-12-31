// Simulation-only behavioural memories.  The FPGA project uses the explicit
// initialized RAMB36 sources instead; these modules have the same interfaces.
`default_nettype none
module code_rom_bram (input wire clk, input wire en, input wire [14:0] addr, output reg [31:0] dout);
  reg [31:0] mem [0:32767];
  initial $readmemh("program.hex", mem);
  always @(posedge clk) if (en) dout <= mem[addr];
endmodule
module data_rom_bram (input wire clk, input wire en, input wire [14:0] addr, output reg [31:0] dout);
  reg [31:0] mem [0:32767];
  initial $readmemh("data.hex", mem);
  always @(posedge clk) if (en) dout <= mem[addr];
endmodule
module comp_data_rom_bram (input wire clk, input wire en, input wire [14:0] addr, output reg [31:0] dout);
  reg [31:0] mem [0:32767];
  initial $readmemh("comp-data.hex", mem);
  always @(posedge clk) if (en) dout <= mem[addr];
endmodule
module prog_code_bram (
  input wire clk,
  input wire [16:0] a_addr,
  output reg [31:0] a_q,
  input wire b_en,
  input wire [16:0] b_addr,
  input wire [3:0] b_be,
  input wire [31:0] b_data,
  output reg [31:0] b_q
);
  reg [31:0] mem [0:131071];
  integer lane;
  initial $readmemh("comp-program.hex", mem);
  always @(posedge clk) begin
    a_q <= mem[a_addr];
    if (b_en) begin
      b_q <= mem[b_addr];
      for (lane = 0; lane < 4; lane = lane + 1)
        if (b_be[lane]) mem[b_addr][8*lane +: 8] <= b_data[8*lane +: 8];
    end
  end
endmodule
// Behavioral replacement for the staging RAM when SYNTHESIS suppresses the
// VM's debug $display statements during simulation.
module tdp_ram32 #(parameter integer AW = 17) (
  input wire clk,
  input wire [AW-1:0] a_addr,
  output wire [31:0] a_q,
  input wire b_en,
  input wire [AW-1:0] b_addr,
  input wire [3:0] b_be,
  input wire [31:0] b_data,
  output wire [31:0] b_q
);
  reg [31:0] mem [0:(1<<AW)-1];
  reg [31:0] a_r, b_r;
  integer lane;
  always @(posedge clk) begin
    a_r <= mem[a_addr];
    for (lane = 0; lane < 4; lane = lane + 1)
      if (b_en && b_be[lane]) mem[b_addr][8*lane +: 8] <= b_data[8*lane +: 8];
    if (b_en) b_r <= mem[b_addr];
  end
  assign a_q = a_r;
  assign b_q = b_r;
endmodule
`default_nettype wire
