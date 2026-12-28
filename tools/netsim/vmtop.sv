// the VM with small memories, its program in a ROM
module vmtop #(parameter bit PROTECT = 1'b0, parameter int AW = 9) (input clk, input rst, input clear, output logic [35:0] accu, output logic [23:0] pc, output logic halted, output logic stopped, output [1:0] rails);
  logic r1, r2; always_ff @(posedge clk) begin r1 <= rst; r2 <= r1; end
  logic [31:0] rom [0:2047]; initial $readmemh("prog.hex", rom);
  logic [31:0] q; logic [23:0] qpc; logic ok; wire hit = ok && qpc == pc; wire [23:0] nx = hit ? pc + 24'd1 : pc;
  always_ff @(posedge clk) begin q <= rom[nx[10:0]]; qpc <= nx; ok <= !r2; end
  DUAL_RAIL_ERROR chk(.clk(clk), .clear(clear), .rails(rails));
  ocaml4142_vm_rtl #(.PROTECT(PROTECT), .EXTERNAL_IMAGE(1'b1), .STACK_AW(AW), .HEAP_AW(AW), .GLOBALS_AW(6), .DEBUG_TRACE(1'b0)) vm(
    .clk, .reset(r2), .pc, .code_rdata(q), .code_valid(hit), .code_oob(1'b0), .trap_ready(1'b0), .trap_result('0), .accu, .halted, .ecc_stopped(stopped),
    .load_we(1'b0), .load_globals(1'b0), .load_addr('0), .load_data('0), .image_heap_words(AW'(1)));
endmodule
