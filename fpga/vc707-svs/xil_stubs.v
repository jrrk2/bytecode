// Black-box stubs so Verilator can elaborate a wrapper that instantiates
// Xilinx IO/clock primitives.  Passed with --struct-only-blackbox <name> so
// the mapper keeps the instances and never emits a body for them.
module IBUFDS #(parameter DIFF_TERM = "FALSE", parameter IBUF_LOW_PWR = "TRUE", parameter IOSTANDARD = "DEFAULT")
  (input I, input IB, output O);
endmodule
module IBUF #(parameter IOSTANDARD = "DEFAULT") (input I, output O); endmodule
module OBUF #(parameter IOSTANDARD = "DEFAULT", parameter DRIVE = 12, parameter SLEW = "SLOW") (input I, output O); endmodule
module BUFG (input I, output O); endmodule
