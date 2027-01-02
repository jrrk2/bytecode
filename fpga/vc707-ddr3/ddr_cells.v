(* blackbox *)
module BUFGCE (
  output O,
  input CE,
  input I
);
  parameter CE_TYPE = "SYNC";
  parameter [0:0] IS_CE_INVERTED = 1'b0;
  parameter [0:0] IS_I_INVERTED = 1'b0;
  parameter SIM_DEVICE = "ULTRASCALE";
  parameter STARTUP_SYNC = "FALSE";
endmodule
(* blackbox *)
module OSERDESE2 (
  output OFB,
  output OQ,
  output SHIFTOUT1,
  output SHIFTOUT2,
  output TBYTEOUT,
  output TFB,
  output TQ,
  input CLK,
  input CLKDIV,
  input D1,
  input D2,
  input D3,
  input D4,
  input D5,
  input D6,
  input D7,
  input D8,
  input OCE,
  input RST,
  input SHIFTIN1,
  input SHIFTIN2,
  input T1,
  input T2,
  input T3,
  input T4,
  input TBYTEIN,
  input TCE
);
  parameter DATA_RATE_OQ = "DDR";
  parameter DATA_RATE_TQ = "DDR";
  parameter integer DATA_WIDTH = 4;
  parameter [0:0] INIT_OQ = 1'b0;
  parameter [0:0] INIT_TQ = 1'b0;
  parameter [0:0] IS_CLKDIV_INVERTED = 1'b0;
  parameter [0:0] IS_CLK_INVERTED = 1'b0;
  parameter [0:0] IS_D1_INVERTED = 1'b0;
  parameter [0:0] IS_D2_INVERTED = 1'b0;
  parameter [0:0] IS_D3_INVERTED = 1'b0;
  parameter [0:0] IS_D4_INVERTED = 1'b0;
  parameter [0:0] IS_D5_INVERTED = 1'b0;
  parameter [0:0] IS_D6_INVERTED = 1'b0;
  parameter [0:0] IS_D7_INVERTED = 1'b0;
  parameter [0:0] IS_D8_INVERTED = 1'b0;
  parameter [0:0] IS_T1_INVERTED = 1'b0;
  parameter [0:0] IS_T2_INVERTED = 1'b0;
  parameter [0:0] IS_T3_INVERTED = 1'b0;
  parameter [0:0] IS_T4_INVERTED = 1'b0;
  parameter SERDES_MODE = "MASTER";
  parameter [0:0] SRVAL_OQ = 1'b0;
  parameter [0:0] SRVAL_TQ = 1'b0;
  parameter TBYTE_CTL = "FALSE";
  parameter TBYTE_SRC = "FALSE";
  parameter integer TRISTATE_WIDTH = 4;
endmodule
(* blackbox *)
module ISERDESE2 (
  output O,
  output Q1,
  output Q2,
  output Q3,
  output Q4,
  output Q5,
  output Q6,
  output Q7,
  output Q8,
  output SHIFTOUT1,
  output SHIFTOUT2,
  input BITSLIP,
  input CE1,
  input CE2,
  input CLK,
  input CLKB,
  input CLKDIV,
  input CLKDIVP,
  input D,
  input DDLY,
  input DYNCLKDIVSEL,
  input DYNCLKSEL,
  input OCLK,
  input OCLKB,
  input OFB,
  input RST,
  input SHIFTIN1,
  input SHIFTIN2
);
  parameter DATA_RATE = "DDR";
  parameter integer DATA_WIDTH = 4;
  parameter DYN_CLKDIV_INV_EN = "FALSE";
  parameter DYN_CLK_INV_EN = "FALSE";
  parameter [0:0] INIT_Q1 = 1'b0;
  parameter [0:0] INIT_Q2 = 1'b0;
  parameter [0:0] INIT_Q3 = 1'b0;
  parameter [0:0] INIT_Q4 = 1'b0;
  parameter INTERFACE_TYPE = "MEMORY";
  parameter IOBDELAY = "NONE";
  parameter [0:0] IS_CLKB_INVERTED = 1'b0;
  parameter [0:0] IS_CLKDIVP_INVERTED = 1'b0;
  parameter [0:0] IS_CLKDIV_INVERTED = 1'b0;
  parameter [0:0] IS_CLK_INVERTED = 1'b0;
  parameter [0:0] IS_D_INVERTED = 1'b0;
  parameter [0:0] IS_OCLKB_INVERTED = 1'b0;
  parameter [0:0] IS_OCLK_INVERTED = 1'b0;
  parameter integer NUM_CE = 2;
  parameter OFB_USED = "FALSE";
  parameter SERDES_MODE = "MASTER";
  parameter [0:0] SRVAL_Q1 = 1'b0;
  parameter [0:0] SRVAL_Q2 = 1'b0;
  parameter [0:0] SRVAL_Q3 = 1'b0;
  parameter [0:0] SRVAL_Q4 = 1'b0;
endmodule
(* blackbox *)
module IDELAYE2 (
  output [4:0] CNTVALUEOUT,
  output DATAOUT,
  input C,
  input CE,
  input CINVCTRL,
  input [4:0] CNTVALUEIN,
  input DATAIN,
  input IDATAIN,
  input INC,
  input LD,
  input LDPIPEEN,
  input REGRST
);
  parameter CINVCTRL_SEL = "FALSE";
  parameter DELAY_SRC = "IDATAIN";
  parameter HIGH_PERFORMANCE_MODE = "FALSE";
  parameter IDELAY_TYPE = "FIXED";
  parameter integer IDELAY_VALUE = 0;
  parameter [0:0] IS_C_INVERTED = 1'b0;
  parameter [0:0] IS_DATAIN_INVERTED = 1'b0;
  parameter [0:0] IS_IDATAIN_INVERTED = 1'b0;
  parameter PIPE_SEL = "FALSE";
  parameter real REFCLK_FREQUENCY = 200.0;
  parameter SIGNAL_PATTERN = "DATA";
  parameter integer SIM_DELAY_D = 0;
endmodule
(* blackbox *)
module ODELAYE2 (
  output [4:0] CNTVALUEOUT,
  output DATAOUT,
  input C,
  input CE,
  input CINVCTRL,
  input CLKIN,
  input [4:0] CNTVALUEIN,
  input INC,
  input LD,
  input LDPIPEEN,
  input ODATAIN,
  input REGRST
);
  parameter CINVCTRL_SEL = "FALSE";
  parameter DELAY_SRC = "ODATAIN";
  parameter HIGH_PERFORMANCE_MODE = "FALSE";
  parameter [0:0] IS_C_INVERTED = 1'b0;
  parameter [0:0] IS_ODATAIN_INVERTED = 1'b0;
  parameter ODELAY_TYPE = "FIXED";
  parameter integer ODELAY_VALUE = 0;
  parameter PIPE_SEL = "FALSE";
  parameter real REFCLK_FREQUENCY = 200.0;
  parameter SIGNAL_PATTERN = "DATA";
  parameter integer SIM_DELAY_D = 0;
endmodule
(* blackbox *)
module IDELAYCTRL (
  output RDY,
  input REFCLK,
  input RST
);
  parameter SIM_DEVICE = "7SERIES";
endmodule
(* blackbox *)
module OBUFDS (
  output O,
  output OB,
  input I
);
  parameter CAPACITANCE = "DONT_CARE";
  parameter IOSTANDARD = "DEFAULT";
  parameter SLEW = "SLOW";
endmodule
(* blackbox *)
module IOBUFDS (
  output O,
  inout IO,
  inout IOB,
  input I,
  input T
);
  parameter DIFF_TERM = "FALSE";
  parameter DQS_BIAS = "FALSE";
  parameter IBUF_LOW_PWR = "TRUE";
  parameter IOSTANDARD = "DEFAULT";
  parameter SLEW = "SLOW";
endmodule
