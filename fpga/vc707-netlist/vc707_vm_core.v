// VC707 harness for the netlist that lean/netlist proves.  It is ../vc707-svs/vc707_vm_core.v with three changes, so that the VM inside is the
// module that was proved, in the surroundings the theorems assume (`Chip` in lean/netlist/Chip.lean):
//   1. the VM has its own memory sizes (stack 2^15, heap 2^18, globals 2^13), not 2^12 each;
//   2. the code memory is read synchronously, with the address of the word it holds beside it, as in ../vc707-ethmin;
//   3. the loader writes every global, so that a second run starts from the same memory as the first.
`include "program.vh"
module vc707_vm_core #(
    parameter HEAP_AW = 18,      // as ocaml4142_vm_rtl has them: for the loader here, not passed on
    parameter GLOBALS_AW = 13
) (
    input        clk200,      // buffered 200 MHz board clock (divider only)
    input        clk,         // 25 MHz: clk_div after the wrapper's BUFG
    output       clk_div,
    input        cpu_reset,   // buffered CPU_RESET button (active high)
    output       serial_tx,
    output [7:0] leds
);
  localparam CLK_HZ = 12_500_000;  // 200 MHz / 16
  localparam BAUD = 115200;

  // Reset held until the divider has run for 2^16 cycles.
  wire locked = 1'b1;
  reg [1:0] locked_sync = 2'b00;
  reg [16:0] por = 17'd0;
  wire rst = !por[16];
  always @(posedge clk) begin
    locked_sync <= {locked_sync[0], locked};
    if (!locked_sync[1] || cpu_reset) por <= 17'd0;
    else if (rst) por <= por + 17'd1;
  end

  // ---------------------------------------------------------------- the VM
  wire [23:0] pc;
  wire [31:0] accu;
  wire        halted, putc_valid;
  wire [ 7:0] putc_char;
  reg         vm_rst;

  // Code ROM, read synchronously: code_q is the word at code_q_pc.  The next word is prefetched when this one is the one the VM wants.
  reg  [31:0] code_rom [0:`PROGRAM_WORDS-1];
  initial $readmemh(`PROGRAM_HEX, code_rom);
  reg  [31:0] code_q;
  reg  [23:0] code_q_pc;
  wire        code_valid = (code_q_pc == pc);
  wire [23:0] fetch_pc = code_valid ? pc + 24'd1 : pc;
  wire        code_oob = (code_q_pc >= `PROGRAM_WORDS);
  wire        pc_escaped_now = (pc > `PROGRAM_WORDS);  // pc == end right after fetching a final STOP
  always @(posedge clk) begin
    code_q    <= (fetch_pc < `PROGRAM_WORDS) ? code_rom[fetch_pc] : 32'hDEADBEEF;
    code_q_pc <= fetch_pc;
  end

  // The program's constants (heap.hex, globals.hex) are streamed into the VM's block RAMs through its load port while it is held in
  // reset, and the rest of the globals are written with zeros.
  reg [35:0] heap_img [0:`HEAP_WORDS-1];
  reg [35:0] glob_img [0:`GLOBALS_WORDS-1];
  initial $readmemh("heap.hex", heap_img);
  initial $readmemh("globals.hex", glob_img);
  localparam LD_TOTAL = `HEAP_WORDS + (1 << GLOBALS_AW);
  reg [15:0] ld_idx;
  wire ld_active = vm_rst && (ld_idx < LD_TOTAL);
  wire ld_globals = (ld_idx >= `HEAP_WORDS);
  wire [15:0] ld_rel = ld_globals ? (ld_idx - `HEAP_WORDS) : ld_idx;
  wire [35:0] ld_data = ld_globals ? (ld_rel < `GLOBALS_WORDS ? glob_img[ld_rel[7:0]] : 36'd0) : heap_img[ld_rel[7:0]];
  wire ld_done = (ld_idx >= LD_TOTAL);
  always @(posedge clk) begin
    if (rst || !vm_rst) ld_idx <= 16'd0;
    else if (ld_active) ld_idx <= ld_idx + 16'd1;
  end

  ocaml4142_vm_rtl #(
      .EXTERNAL_IMAGE (1'b1)
  ) vm (
      .clk        (clk),
      .reset      (vm_rst),
      .pc         (pc),
      .code_rdata (code_q),
      .code_valid (code_valid),
      .code_oob   (code_oob),
      .trap_ready (1'b0),
      .trap_result(36'd0),
      .accu       (accu),
      .halted     (halted),
      .putc_valid (putc_valid),
      .putc_char  (putc_char),
      .load_we    (ld_active),
      .load_globals(ld_globals),
      .load_addr  ({{(HEAP_AW-16){1'b0}}, ld_rel}),
      .load_data  (ld_data),
      .image_heap_words(`HEAP_WORDS)
  );

  // ------------------------------------------------- messages and sequencing
  function [63:0] hex32(input [31:0] v);
    integer i;
    reg [3:0] n;
    begin
      for (i = 0; i < 8; i = i + 1) begin
        n = v[4*i+:4];
        hex32[8*i+:8] = (n < 10) ? ("0" + n) : ("a" + n - 10);
      end
    end
  endfunction

  localparam BANNER = "\r\n== OCaml bytecode VM on VC707 ==\r\n";
  localparam BANNER_LEN = 36;
  localparam REPORT_LEN = 56;  // "\r\n== halt pc=........ accu=........ cycles=........ ==\r\n"
  localparam MSG_MAX = (BANNER_LEN > REPORT_LEN) ? BANNER_LEN : REPORT_LEN;

  localparam S_BANNER = 2'd0, S_RUN = 2'd1, S_REPORT = 2'd2, S_IDLE = 2'd3;
  reg [1:0] phase;
  reg [8*MSG_MAX-1:0] msg;  // next character in the top byte
  reg [6:0] msg_left;
  reg [31:0] cycles;
  reg pc_escaped, fifo_overflow;

  // Output FIFO feeding the UART (the VM does not wait for it).
  reg [7:0] fifo[0:1023];
  reg [10:0] fifo_wp, fifo_rp;  // one extra bit tells full from empty
  wire fifo_empty = (fifo_wp == fifo_rp);
  wire fifo_full = (fifo_wp[9:0] == fifo_rp[9:0]) && (fifo_wp[10] != fifo_rp[10]);
  reg fifo_push;
  reg [7:0] fifo_din;

  wire sending_msg = (phase == S_BANNER || phase == S_REPORT) && msg_left != 0;
  wire vm_stopped = halted || pc_escaped_now;

  always @(*) begin
    fifo_push = 1'b0;
    fifo_din  = 8'd0;
    if (sending_msg && !fifo_full) begin
      fifo_push = 1'b1;
      fifo_din  = msg[8*MSG_MAX-1-:8];
    end else if (phase == S_RUN && putc_valid) begin
      fifo_push = !fifo_full;
      fifo_din  = putc_char;
    end
  end

  always @(posedge clk) begin
    if (rst) begin
      phase <= S_BANNER;
      msg <= {BANNER, {(MSG_MAX - BANNER_LEN) {8'h00}}};
      msg_left <= BANNER_LEN;
      vm_rst <= 1'b1;
      cycles <= 32'd0;
      pc_escaped <= 1'b0;
      fifo_overflow <= 1'b0;
    end else begin
      if (sending_msg && !fifo_full) begin
        msg <= msg << 8;
        msg_left <= msg_left - 7'd1;
      end
      if (phase == S_RUN && putc_valid && fifo_full) fifo_overflow <= 1'b1;
      case (phase)
        S_BANNER:
        if (msg_left == 0 && ld_done) begin
          vm_rst <= 1'b0;
          phase  <= S_RUN;
        end
        S_RUN: begin
          cycles <= cycles + 32'd1;
          if (vm_stopped) begin
            vm_rst <= 1'b1;
            pc_escaped <= !halted;
            msg <= {"\r\n== ", halted ? "halt" : "PC!!", " pc=", hex32({8'd0, pc}),
                    " accu=", hex32(accu), " cycles=", hex32(cycles), " ==\r\n",
                    {(MSG_MAX - REPORT_LEN) {8'h00}}};
            msg_left <= REPORT_LEN;
            phase <= S_REPORT;
          end
        end
        S_REPORT: if (msg_left == 0) phase <= S_IDLE;
        default: ;
      endcase
    end
  end

  always @(posedge clk) if (fifo_push) fifo[fifo_wp[9:0]] <= fifo_din;

  // ---------------------------------------------------------------- UART TX
  // picosoc's simpleuart (from xc7-bitstream-tools examples/vc707-ethmin),
  // fed from the FIFO: a byte goes when reg_dat_we is high and it isn't waiting.
  reg [7:0] fifo_q;
  reg fifo_q_valid;
  wire uart_wait;
  wire uart_takes_byte = fifo_q_valid && !uart_wait;
  wire fifo_pop = !fifo_q_valid && !fifo_empty;

  simpleuart #(.DEFAULT_DIV(CLK_HZ / BAUD)) uart (
      .clk         (clk),
      .resetn      (!rst),
      .ser_tx      (serial_tx),
      .ser_rx      (1'b1),
      .reg_div_we  (4'b0000),
      .reg_div_di  (32'd0),
      .reg_div_do  (),
      .reg_dat_we  (fifo_q_valid),
      .reg_dat_re  (1'b0),
      .reg_dat_di  ({24'd0, fifo_q}),
      .reg_dat_do  (),
      .reg_dat_wait(uart_wait)
  );

  always @(posedge clk) begin
    if (rst) begin
      fifo_wp <= 11'd0;
      fifo_rp <= 11'd0;
      fifo_q_valid <= 1'b0;
    end else begin
      if (fifo_push) fifo_wp <= fifo_wp + 11'd1;
      if (fifo_pop) begin  // synchronous read: the byte is in fifo_q next cycle
        fifo_rp <= fifo_rp + 11'd1;
        fifo_q_valid <= 1'b1;
      end else if (uart_takes_byte) fifo_q_valid <= 1'b0;
    end
  end
  always @(posedge clk) if (fifo_pop) fifo_q <= fifo[fifo_rp[9:0]];

  // ---------------------------------------------------------------- LEDs
  reg [24:0] heartbeat = 25'd0;
  always @(posedge clk) heartbeat <= heartbeat + 25'd1;
  assign leds = {cpu_reset, fifo_q_valid || !fifo_empty, fifo_overflow, pc_escaped,
                 phase == S_IDLE && !pc_escaped, phase == S_RUN, locked, heartbeat[24]};
  // Fabric clock divider: 200 MHz -> 12.5 MHz; the wrapper puts clk_div on a BUFG
  // and hands it back as clk (no MMCM in the open SVS flow).
  reg [3:0] div200 = 4'd0;
  always @(posedge clk200) div200 <= div200 + 4'd1;
  assign clk_div = div200[3];
endmodule
