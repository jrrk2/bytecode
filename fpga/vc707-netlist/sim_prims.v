// The buffers, for simulation.
module IBUFDS #(parameter DIFF_TERM = "FALSE", parameter IBUF_LOW_PWR = "TRUE", parameter IOSTANDARD = "DEFAULT") (input I, input IB, output O); assign O = I; endmodule
module IBUF #(parameter IOSTANDARD = "DEFAULT") (input I, output O); assign O = I; endmodule
module OBUF #(parameter IOSTANDARD = "DEFAULT", parameter DRIVE = 12, parameter SLEW = "SLOW") (input I, output O); assign O = I; endmodule
module BUFG (input I, output O); assign O = I; endmodule
