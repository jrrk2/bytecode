// The whole FPU, state machine and all; and, from the same operands, what the multiply-add of harness.v answers
module whole (input clk, input [64:0] one, input resetn, input start, input [3:0] op, input [63:0] a, input [63:0] b,
	output done, output [63:0] result, output flag, output [63:0] sum, output [63:0] dif, output [63:0] prd);
	fpu_hardfloat fpu (.clk(clk), .resetn(resetn), .start(start), .op(op), .a(a), .b(b), .done(done), .result(result), .flag(flag));
	fma_add p (.clk(clk), .one(one), .a(a), .b(b), .op(2'b00), .out(sum));
	fma_add m (.clk(clk), .one(one), .a(a), .b(b), .op(2'b01), .out(dif));
	fma_mul t (.clk(clk), .a(a), .b(b), .out(prd));
endmodule
