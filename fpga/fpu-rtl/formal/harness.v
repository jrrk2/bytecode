// What prove.py asks about: the pieces of the FPU, as fpu_hardfloat.v wires them up, without its state machine.  whole.v is all of it.
// prove.py turns the registers inside the multiply-add into wires (nodff.v).

// IEEE -> recoded -> IEEE
module trip (input [63:0] a, output [63:0] back, output [64:0] rec);
	recode64 r (.in(a), .out(rec));
	derecode64 d (.in(rec), .out(back));
endmodule

module compare (input [63:0] a, input [63:0] b, output lt, output eq);
	wire [64:0] x, y;
	recode64 r (.in(a), .out(x));
	recode64 s (.in(b), .out(y));
	CompareRecFN c (.io_a(x), .io_b(y), .io_signaling(1'b0), .io_lt(lt), .io_eq(eq));
endmodule

// The multiply-add as the wrapper uses it for OP_ADD and OP_SUB (`one` is 1.0), and for OP_MUL
module fma_add (input clk, input [64:0] one, input [63:0] a, input [63:0] b, input [1:0] op, output [63:0] out);
	wire [64:0] x, y, z;
	recode64 r (.in(a), .out(x));
	recode64 s (.in(b), .out(y));
	MulAddRecFNPipe_1 f (.clock(clk), .reset(1'b0), .io_validin(1'b1), .io_op(op), .io_a(x), .io_b(one), .io_c(y), .io_roundingMode(3'b000), .io_out(z), .io_exceptionFlags(), .io_validout());
	derecode64 d (.in(z), .out(out));
endmodule
module fma_mul (input clk, input [63:0] a, input [63:0] b, output [63:0] out);
	wire [64:0] x, y, z;
	recode64 r (.in(a), .out(x));
	recode64 s (.in(b), .out(y));
	MulAddRecFNPipe_1 f (.clock(clk), .reset(1'b0), .io_validin(1'b1), .io_op(2'b00), .io_a(x), .io_b(y), .io_c({a[63] ^ b[63], 64'd0}), .io_roundingMode(3'b000), .io_out(z), .io_exceptionFlags(), .io_validout());
	derecode64 d (.in(z), .out(out));
endmodule

// OP_ADD, and whether OP_SUB is the same with b's sign turned
module addsub (input clk, input [63:0] a, input [63:0] b, output [63:0] sum, output same);
	localparam [64:0] ONE = {1'b0, 12'd2048, 52'd0};
	wire [63:0] sub, addn;
	fma_add p (.clk(clk), .one(ONE), .a(a), .b(b), .op(2'b00), .out(sum));
	fma_add m (.clk(clk), .one(ONE), .a(a), .b(b), .op(2'b01), .out(sub));
	fma_add n (.clk(clk), .one(ONE), .a(a), .b({~b[63], b[62:0]}), .op(2'b00), .out(addn));
	assign same = (sub == addn);
endmodule

// OP_MUL.  In MulAddCut, which prove.py makes from MulAddRecFNPipe_1, the product of the significands comes from outside: `prod`.
// sig_a and sig_b are what the core would have multiplied.
module multiply (input clk, input [63:0] a, input [63:0] b, input [105:0] prod, output [63:0] out, output [64:0] x, output [64:0] y, output [52:0] sig_a, output [52:0] sig_b);
	wire [64:0] res;
	recode64 r (.in(a), .out(x));
	recode64 s (.in(b), .out(y));
	MulAddCut f (.clock(clk), .reset(1'b0), .io_validin(1'b1), .io_op(2'b00), .io_a(x), .io_b(y), .io_c({a[63] ^ b[63], 64'd0}), .io_roundingMode(3'b000), .io_out(res), .io_exceptionFlags(), .io_validout(),
		.cut_prod(prod), .cut_a(sig_a), .cut_b(sig_b));
	derecode64 d (.in(res), .out(out));
endmodule
