`ifdef VM_UPSET
  `define MEM_UPSET ^ upset_m
`else
  `define MEM_UPSET
`endif
module ocaml4142_vm_rtl #(
    parameter int PCW        = 24,
    // 36, not 32: a block RAM word is 36 bits in x36 mode, the four extra
    // coming from the parity bits that x32 wastes, so they cost nothing.
    // The value still lives in [31:0] with the low bit saying integer, as
    // it always has; [35:32] is room for the collector's own metadata.
    parameter int VALUEW     = 36,
    // the VC707 machine's sizes (fpga/vc707-ethmin/ethmin_vm_core.v): a simulation that runs with more
    // hides the overflows the board will have
    // a character on the UART at the events that end a run or change what it is doing: G a collection starts, D it
    // is done, S stack overflow, O out of memory, H halted on an uncaught exception (bring-up: where a silent board is)
    parameter bit DEBUG_TRACE = 1'b1,
    // print the collector's trace letters (G D S O H P Q F X a e h s) through putc; off, they drive dbg_gc_* instead (the LEDs on the board)
    parameter bit DEBUG_LETTERS = 1'b0,
    parameter int STACK_AW   = 15,
    parameter int HEAP_AW    = 18,
    parameter int GLOBALS_AW = 13,
    // Initial heap (the program's structured constants) and global table, as
    // laid out by bc2image; the heap allocates from HEAP_INIT_WORDS upwards.
    // In simulation +heap=, +globals= and +heap_words= override them.
    parameter HEAP_INIT = "",  // untyped: Vivado 2020.1 synthesis has no string parameters
    parameter GLOBALS_INIT = "",
    parameter int HEAP_INIT_WORDS = 0,
    // EXTERNAL_IMAGE: the program's heap and globals are written through the
    // load port while in reset (a boot sequencer), and image_heap_words says
    // where its heap image ends, in place of HEAP_INIT/HEAP_INIT_WORDS.
    parameter bit EXTERNAL_IMAGE = 1'b0,
    // PROTECT: the registers a program lives in for longer than an instruction (see "Protected registers") are kept
    // with check bits: one upset bit in any of them is put right on the next clock, two stop the machine.
    parameter bit PROTECT = 1'b0
) (
    input logic clk,
    input logic reset,


    // Instruction fetch: the code memory may take a cycle (block RAM), so
    // code_rdata counts only while code_valid is high, and the states that
    // read it wait in place until it is.  A fetch unit that answers
    // combinationally ties code_valid high.
    output logic [PCW-1:0] pc,
    input  logic [   31:0] code_rdata,
    input  logic           code_valid,
    // the word at pc is outside the program (a jump or a return to nowhere): raise "index out of bounds" rather
    // than execute whatever the fetch unit answers with.  Counts only with code_valid, like code_rdata.
    input  logic           code_oob,


    output logic                trap_valid,
    output logic [         7:0] trap_prim,
    output logic [  VALUEW-1:0] trap_arg0,
    output logic [  VALUEW-1:0] trap_arg1,
    input  logic                trap_ready,
    input  logic [  VALUEW-1:0] trap_result,
    output logic [  VALUEW-1:0] accu,
    output logic [STACK_AW-1:0] sp,
    output logic [         6:0] state_out,
    output logic [        31:0] imm,
    output logic [        31:0] nvars,
    output logic [        31:0] offset,
    output logic [        31:0] alloc_wosize,
    output logic [        31:0] alloc_base,
    output logic [        31:0] alloc_tag,
    output logic [        31:0] closure_codeptr,
    output logic [         7:0] closure_nvars,
    output logic [         7:0] closure_i,
    output logic [         7:0] opcode_out,
    output logic [        31:0] tos,
    output logic                halted,
    // a fetch outside the program was just refused (the cycle before S_BOUND_ERROR): for a trace that freezes
    // on the first one
    output logic                oob_hit,
    // what a trace records (vm_trace.v, the harness's OCVM_TRACE_FILE): the machine's registers, or while a collection runs
    // its own -- the pointer being forwarded, its new address, the next free word, the root being scanned
    output logic [  VALUEW-1:0] dbg_accu,
    output logic [  VALUEW-1:0] dbg_env,
    output logic [        19:0] dbg_hp,
    output logic [        23:0] dbg_pc,
    output logic                gc_start,
    // caml_ml_output_char: one-cycle strobe with the character written
    output logic                putc_valid,
    output logic [         7:0] putc_char,
    // the same events as LEDs: a collection is running; a collection has just ended (toggles); something the letters report as wrong or notable
    // happened since reset (S O H P Q F X a e h s)
    output logic                dbg_gc_active,
    output logic                dbg_gc_beat,
    output logic                dbg_err,

    // Load port: while reset is held, load_we writes load_data to
    // heap_mem[load_addr] (or globals_mem[load_addr] with load_globals).
    input  logic                load_we,
    input  logic                load_globals,
    input  logic [HEAP_AW-1:0]  load_addr,
    input  logic [VALUEW-1:0]   load_data,
    input  logic [HEAP_AW-1:0]  image_heap_words,

    // PROTECT: a protected register had one bit wrong, and it is being corrected (high for that cycle); or more than one,
    // or a word read from a memory failed its parity: the machine has stopped without using it, until reset.
    output logic                ecc_fixed,
    output logic                ecc_stopped
`ifdef VM_UPSET
    // Simulation only: the bits set in upset_q and upset_c are stored wrong in protected register number upset_reg.
    , input logic [4:0] upset_reg
    , input logic [35:0] upset_q
    , input logic [6:0] upset_c
    , input logic [35:0] upset_m  // and these in a word written to memory
`endif
);










  typedef enum logic [7:0] {

    ACC0,
    ACC1,
    ACC2,
    ACC3,
    ACC4,
    ACC5,
    ACC6,
    ACC7,
    ACC,
    PUSH,
    PUSHACC0,
    PUSHACC1,
    PUSHACC2,
    PUSHACC3,
    PUSHACC4,
    PUSHACC5,
    PUSHACC6,
    PUSHACC7,
    PUSHACC,
    POP,
    ASSIGN,
    ENVACC1,
    ENVACC2,
    ENVACC3,
    ENVACC4,
    ENVACC,
    PUSHENVACC1,
    PUSHENVACC2,
    PUSHENVACC3,
    PUSHENVACC4,
    PUSHENVACC,
    PUSH_RETADDR,
    APPLY,
    APPLY1,
    APPLY2,
    APPLY3,
    APPTERM,
    APPTERM1,
    APPTERM2,
    APPTERM3,
    RETURN,
    RESTART,
    GRAB,
    CLOSURE,
    CLOSUREREC,
    OFFSETCLOSUREM3,
    OFFSETCLOSURE0,
    OFFSETCLOSURE3,
    OFFSETCLOSURE,
    PUSHOFFSETCLOSUREM3,
    PUSHOFFSETCLOSURE0,
    PUSHOFFSETCLOSURE3,
    PUSHOFFSETCLOSURE,
    GETGLOBAL,
    PUSHGETGLOBAL,
    GETGLOBALFIELD,
    PUSHGETGLOBALFIELD,
    SETGLOBAL,
    ATOM0,
    ATOM,
    PUSHATOM0,
    PUSHATOM,
    MAKEBLOCK,
    MAKEBLOCK1,
    MAKEBLOCK2,
    MAKEBLOCK3,
    MAKEFLOATBLOCK,
    GETFIELD0,
    GETFIELD1,
    GETFIELD2,
    GETFIELD3,
    GETFIELD,
    GETFLOATFIELD,
    SETFIELD0,
    SETFIELD1,
    SETFIELD2,
    SETFIELD3,
    SETFIELD,
    SETFLOATFIELD,
    VECTLENGTH,
    GETVECTITEM,
    SETVECTITEM,
    GETBYTESCHAR,
    SETBYTESCHAR,
    BRANCH,
    BRANCHIF,
    BRANCHIFNOT,
    SWITCH,
    BOOLNOT,
    PUSHTRAP,
    POPTRAP,
    RAISE,
    CHECK_SIGNALS,
    C_CALL1,
    C_CALL2,
    C_CALL3,
    C_CALL4,
    C_CALL5,
    C_CALLN,
    CONST0,
    CONST1,
    CONST2,
    CONST3,
    CONSTINT,
    PUSHCONST0,
    PUSHCONST1,
    PUSHCONST2,
    PUSHCONST3,
    PUSHCONSTINT,
    NEGINT,
    ADDINT,
    SUBINT,
    MULINT,
    DIVINT,
    MODINT,
    ANDINT,
    ORINT,
    XORINT,
    LSLINT,
    LSRINT,
    ASRINT,
    EQ,
    NEQ,
    LTINT,
    LEINT,
    GTINT,
    GEINT,
    OFFSETINT,
    OFFSETREF,
    ISINT,
    GETMETHOD,
    BEQ,
    BNEQ,
    BLTINT,
    BLEINT,
    BGTINT,
    BGEINT,
    ULTINT,
    UGEINT,
    BULTINT,
    BUGEINT,
    GETPUBMET,
    GETDYNMET,
    STOP,
    EVENT,
    BREAK,
    RERAISE,
    RAISE_NOTRACE,
    GETSTRINGCHAR
  } opcode_t;



  localparam int unsigned FIRST_UNIMPLEMENTED_OP = int'(GETSTRINGCHAR) + 1;





  function automatic bit opcode_has_imm8(opcode_t op);
    unique case (op)

      PUSHACC, ACC, POP, ASSIGN,
      PUSHENVACC, ENVACC, PUSH_RETADDR, APPLY,
      APPTERM1, APPTERM2, APPTERM3, RETURN,
      GRAB, PUSHGETGLOBAL, GETGLOBAL, SETGLOBAL,
      PUSHATOM, ATOM, MAKEBLOCK1, MAKEBLOCK2,
      MAKEBLOCK3, MAKEFLOATBLOCK, GETFIELD,
      GETFLOATFIELD, SETFIELD, SETFLOATFIELD,
      BRANCH, BRANCHIF, BRANCHIFNOT, PUSHTRAP,
      C_CALL1, C_CALL2, C_CALL3, C_CALL4, C_CALL5,
      CONSTINT, PUSHCONSTINT, OFFSETINT,
      OFFSETREF, OFFSETCLOSURE, PUSHOFFSETCLOSURE, SWITCH
      :
      opcode_has_imm8 = 1'b1;
      default: opcode_has_imm8 = 1'b0;
    endcase
  endfunction

  function automatic bit opcode_has_imm16(opcode_t op);
    unique case (op)
      APPTERM, CLOSURE, PUSHGETGLOBALFIELD,
      GETGLOBALFIELD, MAKEBLOCK, C_CALLN,
      BEQ, BNEQ, BLTINT, BLEINT, BGTINT, BGEINT,
      BULTINT, BUGEINT, GETPUBMET
      :
      opcode_has_imm16 = 1'b1;
      default: opcode_has_imm16 = 1'b0;
    endcase
  endfunction






  opcode_t opcode;
  assign opcode_out = opcode;






  function automatic logic [VALUEW-1:0] Val_int(input integer n);
    // the value is 32 bits wide however wide the word is
    Val_int = {{(VALUEW-32){1'b0}}, ((n <<< 1) | 1)};
  endfunction

  function automatic integer Int_val(input logic [VALUEW-1:0] v);

    // from bit 31, not from the top of the word: the bits above the value
    // are the collector's, not sign
    Int_val = $signed(v[31:0]) >>> 1;
  endfunction

  function automatic bit Is_int(input logic [VALUEW-1:0] v);
    Is_int = v[0];
  endfunction

  function automatic logic [VALUEW-1:0] Wosize_hd(input logic [VALUEW-1:0] hdr);
    Wosize_hd = hdr[31:16];  // the VM's header: {wosize[31:16], color[15:8], tag[7:0]}
  endfunction

  function automatic logic [VALUEW-1:0] Val_long(input logic [VALUEW-1:0] n);
    Val_long = (n << 1) | 1;  // Tag as OCaml integer
  endfunction

  localparam logic [VALUEW-1:0] VAL_FALSE = Val_int(0);
  localparam logic [VALUEW-1:0] VAL_TRUE = Val_int(1);
  localparam logic [VALUEW-1:0] VAL_UNIT = Val_int(0);







  logic [  VALUEW-1:0] stack_mem[0:(1<<STACK_AW)-1];
  logic [STACK_AW-1:0] trapsp;









  logic [  VALUEW-1:0] heap_mem [ 0:(1<<HEAP_AW)-1];
  logic [ HEAP_AW-1:0] hp;
  logic [ HEAP_AW-1:0] hp_after_image = HEAP_INIT_WORDS;

  // ---- Garbage collection: Cheney's copying collector ----
  // heap_mem: [0, heap_lo) the image's constants, never moved (they cannot
  // point into the dynamic heap); above that two semi-spaces of gc_semi
  // words.  Allocation bumps hp within the current space (from_lo up to
  // hp_limit).  When an allocation would not fit, the VM stops and copies
  // everything reachable from the roots (accu, env, the live stack, the
  // globals) into the other space, then restarts the allocating
  // instruction.  In simulation +semispace=N shrinks the spaces.
  logic [HEAP_AW:0] heap_lo, gc_semi, from_lo, to_lo, hp_limit;
  logic [HEAP_AW:0] gc_semispace_override = '0;
  logic [HEAP_AW:0] gc_free, gc_scan, gc_obj, gc_new_idx;
  logic [VALUEW-1:0] gc_val, gc_new, gc_hdr;
  logic [15:0] gc_size, gc_rd, gc_wr, gc_j;
  logic [15:0] gc_scan_size;  // the block being scanned (gc_size is the one being copied)
  logic gc_copy_valid, gc_mark_second;
  logic [STACK_AW:0] gc_i;
  // the collector's self-check (DEBUG_TRACE): after a collection, anything still pointing into the old space
  logic [2:0]  chk_ph;
  logic [HEAP_AW:0] chk_idx;
  logic [16:0] chk_f;            // one bit more than a size: it counts the header too, up to 65536
  logic [15:0] chk_size;
  logic [STACK_AW:0] chk_i;
  logic [4:0]  chk_seen;
  logic        ver_seen;        // a copied word differed from its original (letter X, once per collection)
  logic [31:0] gc_need, alloc_need;
  logic [VALUEW-1:0] vec_init;   // caml_make_vect's initial value, kept while the fields are written
  // MULINT's pipeline: operands, then product (see the MULINT arm)
  logic signed [VALUEW-1:0] mul_a, mul_b;
  logic signed [2*VALUEW-1:0] mul_p;
  logic [2:0] gc_phase;
  localparam logic [2:0] GC_ACCU = 0, GC_ENV = 1, GC_STACK = 2, GC_GLOBALS = 3, GC_SCAN = 4;
  logic gc_return_to_scan;  // where S_GC_FWD's result goes
  logic [15:0] gc_infix_off;  // gc_val pointed at an infix header this many words into its block
  localparam logic [7:0] GC_FORWARDED = 8'hFF;  // header colour of a copied block
  localparam int NO_SCAN_TAG = 251;             // strings, floats, custom: no pointers inside
  int gc_count;

  // Where the dynamic heap starts (above the image) and each semi-space's size.
  // The upper space stops one word short of the top: hp and alloc_base are
  // HEAP_AW bits, so a space ending at 1 << HEAP_AW would let an allocation
  // that exactly fills it wrap hp to 0 and then allocate over the image.
  logic [HEAP_AW-1:0] image_words;
  logic [HEAP_AW:0] heap_base, semi_space;
  assign image_words = EXTERNAL_IMAGE ? image_heap_words : hp_after_image;
  assign heap_base = (image_words == 0) ? 1 : image_words;
  assign semi_space = (gc_semispace_override != 0) ? gc_semispace_override
                    : (((1 << HEAP_AW) - 1 - heap_base) >> 1);

  // A pointer into the current from-space: even, no code-pointer marker,
  // an index in [from_lo, from_lo + gc_semi).
  function automatic logic gc_points_to_from(input logic [VALUEW-1:0] v);
    logic [VALUEW-1:0] idx;
    idx = {2'b00, v[VALUEW-1:2]};
    gc_points_to_from = !v[0] && !v[31] && idx >= from_lo && idx < from_lo + gc_semi;
  endfunction

  // Code pointers (closure field 0, return addresses on the stack) set the
  // top bit, which no heap pointer (index << 2) has: the GC must tell them
  // apart, since both are otherwise even words.
  function automatic logic [VALUEW-1:0] Make_codeptr(input logic [PCW-1:0] pc);
    // the code-pointer bit stays at 31, inside the value, so that the
    // bits above it stay free
    Make_codeptr = {{(VALUEW-32){1'b0}}, 1'b1, {(32 - PCW - 3) {1'b0}}, pc, 2'b00};
  endfunction

  function automatic logic [VALUEW-1:0] Ptr_of_heap_index(input logic [HEAP_AW-1:0] idx);

    Ptr_of_heap_index = {{(VALUEW - 2 - HEAP_AW) {1'b0}}, idx, 2'b00};
  endfunction

  function automatic logic [HEAP_AW-1:0] Heap_index_of_ptr(input logic [VALUEW-1:0] ptr);

    Heap_index_of_ptr = ptr[HEAP_AW+1:2];
  endfunction

  // imm sign-extended to the machine word by hand.  A size cast of a signed expression, VALUEW'($signed(imm)), is sign-extending
  // in the simulator and was not in Vivado's synthesis: a negative offset came out zero-extended, and its carry set bit 34 of
  // every closure pointer made from a sibling (the board's compile failed after the first collection because of it).
  function automatic logic [VALUEW-1:0] Sext32(input logic [31:0] v);
    Sext32 = {{(VALUEW-32){v[31]}}, v};
  endfunction

  function automatic logic [PCW-1:0] Codeptr_val(input logic [VALUEW-1:0] ptr);
    Codeptr_val = ptr[PCW+1:2];
  endfunction


  // "index out of bounds", the message OCaml's caml_array_bound_error
  // raises, packed little-endian with the padding byte OCaml's strings end
  // with: 19 characters in five words, so the last byte is zero.
  function automatic logic [31:0] bound_msg_word(input logic [2:0] i);
    unique case (i)
      3'd0: bound_msg_word = 32'h65646E69;    // "inde"
      3'd1: bound_msg_word = 32'h756F2078;    // "x ou"
      3'd2: bound_msg_word = 32'h666F2074;    // "t of"
      3'd3: bound_msg_word = 32'h756F6220;    // " bou"
      default: bound_msg_word = 32'h0073646E; // "nds" and the padding
    endcase
  endfunction

  function automatic logic [VALUEW-1:0] Make_header(input int wosize, input int tag);
    logic [ 7:0] tag8 = tag;
    logic [15:0] wosize16 = wosize;

    Make_header = {wosize16, 8'd0, tag8};
  endfunction






  localparam int TAG_CLOSURE = 247;

  // The predefined exceptions live in the global data at the indices
  // runtime/caml/fail.h fixes; Division_by_zero is the sixth and
  // Stack_overflow the ninth.
  localparam int ZERO_DIVIDE_EXN = 5;
  localparam int STACK_OVERFLOW_EXN = 8;
  localparam int OUT_OF_MEMORY_EXN = 0;
  // The stack grows down from the top of stack_mem and nothing stopped it
  // reaching zero, where it wrapped and quietly took the machine with it.
  // The check is made once per instruction, so the margin has to cover
  // everything a single one can push before the next fetch looks again.
  localparam int STACK_MARGIN = 256;
  // Invalid_argument carries a string, so unlike Division_by_zero it cannot
  // simply be read out of the globals.  The value is built once coming out
  // of reset and parked in a slot above the ones the image loads, where the
  // collector's root scan finds it and forwards it like any other root.
  localparam int INVALID_EXN = 3;
  localparam int BOUND_EXN_SLOT = (1 << GLOBALS_AW) - 1;
  localparam int BOUND_MSG_WORDS = 5;   // "index out of bounds", padded




  logic [VALUEW-1:0] env;
  logic [       7:0] extra_args;

  // caml_fresh_oo_id's counter: every exception constructor and every class
  // takes one at startup, and all that matters is that they differ.
  logic [VALUEW-1:0] oo_id;






  typedef enum logic [6:0] 
`include "state_rtl_complete.h" 

  state_t state;

  // ---- Protected registers ----
  // The state machine reads register X and assigns X_d, its next value, with a blocking assignment (the last one in the
  // cycle counts, as with <=).  X_d starts each cycle as X, and at the end of the clocked block goes into X_q, with its
  // check bits in X_c.  X itself is X_q with an upset bit put right.  So every protected register is rewritten, corrected,
  // on every clock, and a second upset has one cycle to strike in the same register.
  //
  // The code is Hsiao's: a check bit is the parity of the data bits in its row; every data bit has its own column, of odd
  // weight, so the syndrome of one upset is its column (or one check bit), and that of two has even weight and is never 0.
  localparam logic [6:0][35:0] ECC_ROW = {
    36'h7fff00000,
    36'h7c00ffc00,
    36'hc3c0f03f0,
    36'ha2388e38e,
    36'h912649a6d,
    36'h88952555b,
    36'h844b12cb7};
  localparam logic [35:0][6:0] ECC_COL = {
    7'h1f, 7'h70, 7'h68, 7'h64, 7'h62, 7'h61, 7'h58, 7'h54, 7'h52,
    7'h51, 7'h4c, 7'h4a, 7'h49, 7'h46, 7'h45, 7'h43, 7'h38, 7'h34,
    7'h32, 7'h31, 7'h2c, 7'h2a, 7'h29, 7'h26, 7'h25, 7'h23, 7'h1c,
    7'h1a, 7'h19, 7'h16, 7'h15, 7'h13, 7'h0e, 7'h0d, 7'h0b, 7'h07};
  function automatic logic [6:0] ecc_bits(input logic [35:0] d);
    for (int k = 0; k < 7; k++) ecc_bits[k] = ^(d & ECC_ROW[k]);
  endfunction
  // {beyond repair, repaired, the data}, for a register of w bits
  function automatic logic [37:0] ecc_read(input logic [35:0] d, input logic [6:0] c, input int w);
    logic [6:0] syn;
    logic hit;
    syn = ecc_bits(d) ^ c;
    hit = 1'b0;
    for (int k = 0; k < 7; k++) if (syn == (7'd1 << k)) hit = 1'b1;
    for (int i = 0; i < 36; i++) begin
      ecc_read[i] = d[i];
      if (i < w && syn == ECC_COL[i]) begin
        ecc_read[i] = !d[i];
        hit = 1'b1;
      end
    end
    ecc_read[36] = hit;
    ecc_read[37] = syn != 0 && !hit;
  endfunction
  logic [PCW-1:0] pc_d, pc_q;
  logic [VALUEW-1:0] accu_d, accu_q;
  logic [VALUEW-1:0] env_d, env_q;
  logic [7:0] extra_args_d, extra_args_q;
  logic [STACK_AW-1:0] sp_d, sp_q;
  logic [STACK_AW-1:0] trapsp_d, trapsp_q;
  logic [HEAP_AW-1:0] hp_d, hp_q;
  logic [6:0] state_d, state_q;
  logic [VALUEW-1:0] oo_id_d, oo_id_q;
  logic [HEAP_AW:0] heap_lo_d, heap_lo_q;
  logic [HEAP_AW:0] gc_semi_d, gc_semi_q;
  logic [HEAP_AW:0] from_lo_d, from_lo_q;
  logic [HEAP_AW:0] to_lo_d, to_lo_q;
  logic [HEAP_AW:0] hp_limit_d, hp_limit_q;
  logic [HEAP_AW:0] gc_free_d, gc_free_q;
  logic [HEAP_AW:0] gc_scan_d, gc_scan_q;
  logic [15:0] gc_scan_size_d, gc_scan_size_q;
  logic [STACK_AW:0] gc_i_d, gc_i_q;
  logic [15:0] gc_j_d, gc_j_q;
  logic [2:0] gc_phase_d, gc_phase_q;
  logic [6:0] pc_c, accu_c, env_c, extra_args_c, sp_c, trapsp_c, hp_c, state_c, oo_id_c, heap_lo_c, gc_semi_c, from_lo_c, to_lo_c, hp_limit_c, gc_free_c, gc_scan_c, gc_scan_size_c, gc_i_c, gc_j_c, gc_phase_c;
  wire [37:0] pc_r = PROTECT ? ecc_read(36'(pc_q), pc_c, PCW) : 38'(pc_q);
  wire [37:0] accu_r = PROTECT ? ecc_read(36'(accu_q), accu_c, VALUEW) : 38'(accu_q);
  wire [37:0] env_r = PROTECT ? ecc_read(36'(env_q), env_c, VALUEW) : 38'(env_q);
  wire [37:0] extra_args_r = PROTECT ? ecc_read(36'(extra_args_q), extra_args_c, 8) : 38'(extra_args_q);
  wire [37:0] sp_r = PROTECT ? ecc_read(36'(sp_q), sp_c, STACK_AW) : 38'(sp_q);
  wire [37:0] trapsp_r = PROTECT ? ecc_read(36'(trapsp_q), trapsp_c, STACK_AW) : 38'(trapsp_q);
  wire [37:0] hp_r = PROTECT ? ecc_read(36'(hp_q), hp_c, HEAP_AW) : 38'(hp_q);
  wire [37:0] state_r = PROTECT ? ecc_read(36'(state_q), state_c, 7) : 38'(state_q);
  wire [37:0] oo_id_r = PROTECT ? ecc_read(36'(oo_id_q), oo_id_c, VALUEW) : 38'(oo_id_q);
  wire [37:0] heap_lo_r = PROTECT ? ecc_read(36'(heap_lo_q), heap_lo_c, HEAP_AW+1) : 38'(heap_lo_q);
  wire [37:0] gc_semi_r = PROTECT ? ecc_read(36'(gc_semi_q), gc_semi_c, HEAP_AW+1) : 38'(gc_semi_q);
  wire [37:0] from_lo_r = PROTECT ? ecc_read(36'(from_lo_q), from_lo_c, HEAP_AW+1) : 38'(from_lo_q);
  wire [37:0] to_lo_r = PROTECT ? ecc_read(36'(to_lo_q), to_lo_c, HEAP_AW+1) : 38'(to_lo_q);
  wire [37:0] hp_limit_r = PROTECT ? ecc_read(36'(hp_limit_q), hp_limit_c, HEAP_AW+1) : 38'(hp_limit_q);
  wire [37:0] gc_free_r = PROTECT ? ecc_read(36'(gc_free_q), gc_free_c, HEAP_AW+1) : 38'(gc_free_q);
  wire [37:0] gc_scan_r = PROTECT ? ecc_read(36'(gc_scan_q), gc_scan_c, HEAP_AW+1) : 38'(gc_scan_q);
  wire [37:0] gc_scan_size_r = PROTECT ? ecc_read(36'(gc_scan_size_q), gc_scan_size_c, 16) : 38'(gc_scan_size_q);
  wire [37:0] gc_i_r = PROTECT ? ecc_read(36'(gc_i_q), gc_i_c, STACK_AW+1) : 38'(gc_i_q);
  wire [37:0] gc_j_r = PROTECT ? ecc_read(36'(gc_j_q), gc_j_c, 16) : 38'(gc_j_q);
  wire [37:0] gc_phase_r = PROTECT ? ecc_read(36'(gc_phase_q), gc_phase_c, 3) : 38'(gc_phase_q);
  assign pc = pc_r[PCW-1:0];
  assign accu = accu_r[VALUEW-1:0];
  assign env = env_r[VALUEW-1:0];
  assign extra_args = extra_args_r[8-1:0];
  assign sp = sp_r[STACK_AW-1:0];
  assign trapsp = trapsp_r[STACK_AW-1:0];
  assign hp = hp_r[HEAP_AW-1:0];
  assign state = state_t'(state_r[6:0]);
  assign oo_id = oo_id_r[VALUEW-1:0];
  assign heap_lo = heap_lo_r[HEAP_AW+1-1:0];
  assign gc_semi = gc_semi_r[HEAP_AW+1-1:0];
  assign from_lo = from_lo_r[HEAP_AW+1-1:0];
  assign to_lo = to_lo_r[HEAP_AW+1-1:0];
  assign hp_limit = hp_limit_r[HEAP_AW+1-1:0];
  assign gc_free = gc_free_r[HEAP_AW+1-1:0];
  assign gc_scan = gc_scan_r[HEAP_AW+1-1:0];
  assign gc_scan_size = gc_scan_size_r[16-1:0];
  assign gc_i = gc_i_r[STACK_AW+1-1:0];
  assign gc_j = gc_j_r[16-1:0];
  assign gc_phase = gc_phase_r[3-1:0];
  logic ecc_dead;
  assign ecc_fixed = pc_r[36] || accu_r[36] || env_r[36] || extra_args_r[36] || sp_r[36] || trapsp_r[36]
                  || hp_r[36] || state_r[36] || oo_id_r[36] || heap_lo_r[36] || gc_semi_r[36] || from_lo_r[36]
                  || to_lo_r[36] || hp_limit_r[36] || gc_free_r[36] || gc_scan_r[36] || gc_scan_size_r[36] || gc_i_r[36]
                  || gc_j_r[36] || gc_phase_r[36];
  wire ecc_bad = pc_r[37] || accu_r[37] || env_r[37] || extra_args_r[37] || sp_r[37] || trapsp_r[37]
              || hp_r[37] || state_r[37] || oo_id_r[37] || heap_lo_r[37] || gc_semi_r[37] || from_lo_r[37]
              || to_lo_r[37] || hp_limit_r[37] || gc_free_r[37] || gc_scan_r[37] || gc_scan_size_r[37] || gc_i_r[37]
              || gc_j_r[37] || gc_phase_r[37];
  wire mem_bad;  // a word read from a memory fails its parity: see "The spare bits of a memory word"
  assign ecc_stopped = ecc_bad || mem_bad || ecc_dead;
  assign state_out = state;
  wire in_gc = state == S_GC_START || state == S_GC_ROOT || state == S_GC_ROOT_WB || state == S_GC_FWD || state == S_GC_COPY
            || state == S_GC_MARK || state == S_GC_SCAN || state == S_GC_SCAN_FIELD || state == S_GC_SCAN_WB;
  assign dbg_accu  = in_gc ? gc_new : accu;
  assign dbg_env   = in_gc ? gc_val : env;
  assign dbg_hp    = in_gc ? 20'(gc_free) : 20'(hp);
  assign dbg_pc    = in_gc ? {1'b1, gc_phase, 4'b0, gc_i[15:0]} : pc;
  assign gc_start  = state == S_GC_START;
  // the first bounds error of any kind freezes a trace: a fetch outside the program, or an index outside a block
  assign oob_hit   = ((state == S_FETCH) && code_valid && code_oob) || (state == S_BOUND_ERROR);
  








  logic [       7:0] imm_b;
  logic [      31:0] imm2;

  // The allocator (S_ALLOC_*): a block of alloc_wosize fields, tag
  // alloc_tag.  Closures start with a prefix: code pointer, closinfo, and
  // for GRAB's partial application the current env (alloc_prefix = 2 or 3).
  // The remaining fields are accu (if alloc_use_accu), then sp[0], sp[1], ...
  // (OCaml 4.14's MAKEBLOCK, CLOSURE, which pushes accu first, and GRAB).
  logic [15:0] alloc_i;        // the field being written
  logic [15:0] alloc_prefix;   // 0 for blocks, 2 for closures, 3 for GRAB, 3f-1 for CLOSUREREC
  // CLOSUREREC with f functions: one block of f closures -- code, closinfo,
  // then for each further function an infix header, code and closinfo --
  // and the shared variables.  alloc_table is the offset table after the
  // instruction; alloc_fn_i/alloc_phase track the triple being written.
  logic [ 7:0] alloc_nfuncs;   // 0: not a CLOSUREREC
  logic [PCW-1:0] alloc_table;
  logic [ 7:0] alloc_fn_i;
  logic [ 1:0] alloc_phase;    // (field + 1) mod 3: 0 infix header, 1 code, 2 closinfo
  logic [ 7:0] alloc_push_i;   // CLOSUREREC: results pushed so far
  localparam int INFIX_TAG = 249;
  logic        alloc_use_accu;
  logic [PCW-1:0] alloc_code;  // a closure's code
  logic        alloc_push_result;  // CLOSUREREC pushes the closure too
  logic        alloc_then_return;  // GRAB returns the closure to its caller
  logic [ 7:0] restart_n;          // RESTART: arguments saved in the closure
  localparam logic [VALUEW-1:0] CLOSINFO = 32'h5;  // Make_closinfo(0, 2): env from field 2

  // a comparison of two blocks, waiting on the tag to say what it is
  logic [3:0] cmp_fp_op;
  logic       cmp_negate;
  logic [VALUEW-1:0] temp_arg1, temp_arg2, temp_arg3;
  logic [VALUEW-1:0] temp_field1, temp_field2, temp_field3;
  logic [VALUEW-1:0] temp_stack_val;
  logic [VALUEW-1:0] temp_heap_val;
  logic [VALUEW-1:0] temp_value;
  logic [VALUEW-1:0] temp_index;
  logic [VALUEW-1:0] temp_base_ptr;
  state_t bound_next;   // the access to make once its index has been checked
  logic [VALUEW-1:0] temp_return_pc, temp_return_env;
  logic [7:0] temp_extra_args;


  logic [7:0] op_cycle_count;

  // Every float primitive starts the same way: say which operation, whether
  // it takes one operand or two, where the first one comes from, and what
  // shape the answer is.  The states below do the rest.
  task automatic fp_begin(input logic [3:0] op, input logic unary,
                          input logic from_int, input logic boxes,
                          input logic negate);
    begin
      fp_op       <= op;
      fp_unary    <= unary;
      fp_from_int <= from_int;
      fp_boxes    <= boxes;
      fp_negate   <= negate;
      state_d       = from_int ? S_FP_SEND_A : S_FP_READ_A;
    end
  endtask

  // The trap port as an I/O bus for vm_io_read/vm_io_write: trap_valid is
  // held, with trap_prim and plain-integer arguments, until trap_ready; a
  // read takes trap_result.  The device acts once per request.
  localparam logic [7:0] TRAP_IO_READ = 8'h01;
  localparam logic [7:0] TRAP_IO_WRITE = 8'h02;
  // The floating-point peripheral answers on the same port.  A double is
  // 64 bits and an argument is 32, so an operand goes over in two halves
  // and the answer comes back the same way.
  localparam logic [7:0] TRAP_FP_A = 8'h10, TRAP_FP_B = 8'h11,
                         TRAP_FP_EXEC = 8'h12, TRAP_FP_HI = 8'h13;
  localparam logic [3:0] FP_ADD = 4'd0, FP_SUB = 4'd1, FP_MUL = 4'd2, FP_DIV = 4'd3,
                         FP_SQRT = 4'd4, FP_LT = 4'd5, FP_LE = 4'd6, FP_EQ = 4'd7,
                         FP_NEG = 4'd8, FP_ABS = 4'd9, FP_OF_INT = 4'd10, FP_TO_INT = 4'd11;
  localparam int DOUBLE_TAG = 253;

  logic [3:0] fp_op;        // what to ask the peripheral for
  logic       fp_unary;     // one operand, so no second box to open
  logic       fp_from_int;  // the operand is an int in accu, not a box
  logic       fp_boxes;     // the answer is a double and needs a box
  logic       fp_negate;    // the answer is the opposite of what was asked
  logic [VALUEW-1:0] fp_lo, fp_hi;

  logic [15:0] str_words;  // caml_ml_string_length: the string's wosize
  logic [ 1:0] str_byte;   // caml_string_get: byte within the word
  logic [ 7:0] byte_value;   // SETBYTESCHAR / caml_bytes_set: the byte to store
  logic        streq_negate; // caml_string_notequal: invert the answer
  logic [HEAP_AW-1:0] str2_addr;  // caml_string_equal: the second string's header
  localparam int STRING_TAG = 252;

  // Sequential divider for DIVINT/MODINT: restoring division of the
  // magnitudes, one quotient bit per cycle, signs applied at the end so the
  // result truncates toward zero (OCaml and C semantics).
  logic [31:0] div_quo;  // dividend shifting out, quotient shifting in
  logic [31:0] div_rem;  // partial remainder
  logic [31:0] div_dsr;  // divisor magnitude
  logic [ 5:0] div_bits_left;
  logic        div_quo_negative;
  logic        div_rem_negative;
  logic        div_want_mod;
  state_t next_state_after_mem;


  logic [STACK_AW-1:0] temp_stack_addr;
  logic [HEAP_AW-1:0] temp_heap_addr;
  logic [GLOBALS_AW-1:0] temp_globals_addr;


  logic [VALUEW-1:0] globals_mem[0:(1<<GLOBALS_AW)-1];

  initial begin
`ifndef SYNTHESIS
    string heap_file, globals_file;
    int heap_words;
`endif
    if (HEAP_INIT != "") $readmemh(HEAP_INIT, heap_mem);
    if (GLOBALS_INIT != "") $readmemh(GLOBALS_INIT, globals_mem);
`ifndef SYNTHESIS
    if ($value$plusargs("heap=%s", heap_file)) $readmemh(heap_file, heap_mem);
    if ($value$plusargs("globals=%s", globals_file)) $readmemh(globals_file, globals_mem);
    if (PROTECT) begin  // an image has no check bits
      for (int i = 0; i < (1 << HEAP_AW); i++) heap_mem[i] = mem_pack(heap_mem[i]);
      for (int i = 0; i < (1 << GLOBALS_AW); i++) globals_mem[i] = mem_pack(globals_mem[i]);
    end
    if ($value$plusargs("heap_words=%d", heap_words)) hp_after_image = heap_words;
    if ($value$plusargs("semispace=%d", heap_words)) gc_semispace_override = heap_words;
`endif
  end

  // ------------------------------------------------------------------
  // Memory ports: at most two accesses per memory per clock.
  //
  // stack_mem, heap_mem and globals_mem each have two ports, A and B, with
  // synchronous reads, so each maps onto one true-dual-port block RAM. The
  // state machine never indexes a memory directly: it asks for reads and
  // writes through the *_read_a/_b and *_write tasks below, which fill in
  // the port requests (blocking temporaries, cleared every cycle), and the
  // only accesses are the port statements at the end of the clocked block.
  // A read requested in one cycle delivers its data in *_rd_a/_b the next.
  //
  // A state that reads memory therefore runs in two cycles, told apart by
  // rd_phase: with rd_phase clear it only requests its reads (from the same
  // addresses its body uses) and holds; with rd_phase set it runs its body
  // on the delivered data. The request cycle writes nothing and changes no
  // register an address depends on, so every read sees exactly the memory
  // state it would have seen when reads were combinational.
  // ------------------------------------------------------------------
  logic                  st_re_a, st_we_a, st_re_b;
  logic [  STACK_AW-1:0] st_addr_a, st_addr_b;
  logic [    VALUEW-1:0] st_wd_a, st_rd_a, st_rd_b;
  logic                  hm_re_a, hm_we_a, hm_re_b;
  logic [   HEAP_AW-1:0] hm_addr_a, hm_addr_b;
  logic [    VALUEW-1:0] hm_wd_a, hm_rd_a, hm_rd_b;
  logic                  gm_re_a, gm_we_a, gm_re_b;
  logic [GLOBALS_AW-1:0] gm_addr_a, gm_addr_b;
  logic [    VALUEW-1:0] gm_wd_a, gm_rd_a, gm_rd_b;
  logic                  rd_phase;

  // ---- The spare bits of a memory word ----
  // A word is 36 bits because a block RAM's is; a value takes bits 31:0, and the collector bit 35 of a header.  With PROTECT
  // bits 34:32 of every word in the three memories are parities of every third bit of the rest.  They are made as a word is
  // written and checked on each word read; they are not seen by anything else, and read as 0.  One wrong bit is always caught,
  // and so are two or three next to each other; there is no room to correct one.  A word of zeros is right as it is,
  // so memory that was never written passes.
  function automatic logic [2:0] mem_parity(input logic [35:0] w);
    mem_parity = '0;
    for (int i = 0; i < 32; i++) mem_parity[i%3] = mem_parity[i%3] ^ w[i];
    mem_parity[2] = mem_parity[2] ^ w[35];
  endfunction
  function automatic logic [35:0] mem_pack(input logic [35:0] w);
    mem_pack = PROTECT ? {w[35], mem_parity(w), w[31:0]} : w;
  endfunction
  function automatic logic [35:0] mem_unpack(input logic [35:0] w);
    mem_unpack = PROTECT ? {w[35], 3'b0, w[31:0]} : w;
  endfunction
  logic [VALUEW-1:0] st_ra_q, st_rb_q, hm_ra_q, hm_rb_q, gm_ra_q, gm_rb_q;  // as they come from the memories
  assign st_rd_a = mem_unpack(st_ra_q);
  assign st_rd_b = mem_unpack(st_rb_q);
  assign hm_rd_a = mem_unpack(hm_ra_q);
  assign hm_rd_b = mem_unpack(hm_rb_q);
  assign gm_rd_a = mem_unpack(gm_ra_q);
  assign gm_rd_b = mem_unpack(gm_rb_q);
  assign mem_bad = PROTECT && (mem_parity(st_ra_q) != st_ra_q[34:32] || mem_parity(st_rb_q) != st_rb_q[34:32]
                          || mem_parity(hm_ra_q) != hm_ra_q[34:32] || mem_parity(hm_rb_q) != hm_rb_q[34:32]
                          || mem_parity(gm_ra_q) != gm_ra_q[34:32]);  // nothing reads the globals through port B
`ifndef SYNTHESIS
  initial if (PROTECT && VALUEW != 36) $error("PROTECT needs the spare bits of a 36-bit word");
`endif

  // tos: a register loaded from stack port A whenever it reads stack[sp],
  // a cycle after the read, instead of a third, always-on read port.
  logic [    VALUEW-1:0] tos_q;
  logic                  st_a_was_tos;
  assign tos = tos_q;
  // Debug outputs of the old closure path, no longer driven by anything.
  assign closure_codeptr = alloc_code;
  assign closure_nvars = nvars[7:0];
  assign closure_i = alloc_i[7:0];

  task automatic stack_read_a(input logic [STACK_AW-1:0] a);
    st_re_a = 1'b1;
    st_addr_a = a;
  endtask
  task automatic stack_read_b(input logic [STACK_AW-1:0] a);
    st_re_b = 1'b1;
    st_addr_b = a;
  endtask
  task automatic heap_read_a(input logic [HEAP_AW-1:0] a);
    hm_re_a = 1'b1;
    hm_addr_a = a;
  endtask
  task automatic heap_read_b(input logic [HEAP_AW-1:0] a);
    hm_re_b = 1'b1;
    hm_addr_b = a;
  endtask
  task automatic globals_read_a(input logic [GLOBALS_AW-1:0] a);
    gm_re_a = 1'b1;
    gm_addr_a = a;
  endtask

  // Each memory is one read/write port (A) and one read-only port (B): a
  // write needs port A, so a state writes a memory at most once per cycle.
  // Two tools' RAM inference depend on this shape (yosys and Vivado).
  task automatic stack_write(input logic [STACK_AW-1:0] a, input logic [VALUEW-1:0] d);
    if (!st_re_a && !st_we_a) begin
      st_we_a = 1'b1;
      st_addr_a = a;
      st_wd_a = d;
    end else begin
`ifndef SYNTHESIS
      $error("stack_mem: port A already in use this cycle (state %s)", state.name());
`endif
    end
  endtask
  task automatic heap_write(input logic [HEAP_AW-1:0] a, input logic [VALUEW-1:0] d);
    if (!hm_re_a && !hm_we_a) begin
      hm_we_a = 1'b1;
      hm_addr_a = a;
      hm_wd_a = d;
    end else begin
`ifndef SYNTHESIS
      $error("heap_mem: port A already in use this cycle (state %s)", state.name());
`endif
    end
  endtask
  task automatic globals_write(input logic [GLOBALS_AW-1:0] a, input logic [VALUEW-1:0] d);
    if (!gm_re_a && !gm_we_a) begin
      gm_we_a = 1'b1;
      gm_addr_a = a;
      gm_wd_a = d;
    end else begin
`ifndef SYNTHESIS
      $error("globals_mem: port A already in use this cycle (state %s)", state.name());
`endif
    end
  endtask

  // The request cycle of a two-cycle state: keep the state (overriding
  // S_EXEC's default move to S_DONE) and run the body next cycle.
  task automatic hold_for_read;
    rd_phase <= 1'b1;
    state_d    = state;
  endtask




  // An uncaught exception stops the machine as STOP does; the request comes
  // from the raise, which has no handler left to run.
  logic uncaught_exn;

  always_ff @(posedge clk) begin
    if (reset) halted <= 1'b0;
    else if ((opcode == STOP && state == S_EXEC) || uncaught_exn) halted <= 1'b1;
  end



  // accu <= heap[Heap_index_of_ptr(ptr_value) + offset_used], in two
  // cycles: request the read, then take the delivered word.
  task read_acc_from_heap;
    input [31:0] ptr_value, offset_used;
    begin
      if (!rd_phase) begin
        heap_read_a(Heap_index_of_ptr(ptr_value) + offset_used);
        hold_for_read();
      end else begin
`ifndef SYNTHESIS
        $display("  [HEAP_READ] op=%s ptr=0x%08x heap_idx=%d offset=%d", opcode.name(), ptr_value,
                 Heap_index_of_ptr(ptr_value), offset_used);
        $display("  [HEAP_READ] addr=%d value=0x%08x is_header=%b",
                 Heap_index_of_ptr(ptr_value) + offset_used, hm_rd_a, (offset_used == 0));
`endif
        accu_d = hm_rd_a;
      end
    end
  endtask
  task caml_ml_open_descriptor_in;
    begin
      `ifndef SYNTHESIS
      $display("caml_ml_open_descriptor_in");
      `endif
      accu_d = 32'hC0010000;
    end
  endtask

  task caml_ml_open_descriptor_out;
    begin
      `ifndef SYNTHESIS
      $display("caml_ml_open_descriptor_out");
      `endif
      accu_d = 32'hF00D0000;
    end
  endtask

  task caml_ml_output_char;
    begin
      `ifndef SYNTHESIS
      $display("caml_ml_output_char %c (%d)", Int_val(st_rd_a), Int_val(st_rd_a));
      `endif
      putc_valid <= 1'b1;
      putc_char  <= st_rd_a[8:1];  // Int_val, low byte
      accu_d = Val_int(0);
    end
  endtask

  task caml_ml_flush;
    begin
      `ifndef SYNTHESIS
      $display("caml_ml_flush");
      `endif
      accu_d = Val_int(0);
    end
  endtask

  task caml_string_get;
    begin
      `ifndef SYNTHESIS
      $display("caml_string_get %x %x", accu, Int_val(st_rd_a));
      `endif
      // bytes pack little-endian after the header; index = Int_val(tos).
      // The safe accessor checks first, and S_STRBOUND_LAST works out the
      // word and the byte once the length is known.
      temp_base_ptr <= accu;
      temp_index    <= Int_val(st_rd_a);
      bound_next    <= S_STRGET_READ;
      state_d         = S_STRBOUND_HDR;
    end
  endtask





  task automatic div_start(input logic signed [31:0] dividend,
                           input logic signed [31:0] divisor, input logic want_mod);
    div_quo          <= dividend[31] ? -dividend : dividend;
    div_dsr          <= divisor[31] ? -divisor : divisor;
    div_rem          <= '0;
    div_bits_left    <= 6'd32;
    div_quo_negative <= dividend[31] ^ divisor[31];
    div_rem_negative <= dividend[31];
    div_want_mod     <= want_mod;
  endtask

`ifndef SYNTHESIS
  // +heapdump=FILE: the heap, as $readmemh words, when the simulation ends (compared with a readback of the board's block RAM)
  final begin
    string fn;
    if ($value$plusargs("heapdump=%s", fn)) $writememh(fn, heap_mem);
  end
  // After a collection (at S_GC_DONE, before the spaces swap): to-space must
  // be a run of blocks from to_lo exactly to gc_free, none left marked
  // forwarded, and every pointer in them, in the live stack and in the
  // globals must land on a block header in to-space or in the image below
  // heap_lo -- never in from-space.
  function automatic bit gc_valid_target(input logic [VALUEW-1:0] v, input bit is_block[int]);
    int p;
    logic [VALUEW-1:0] h;
    p = int'(v >> 2);
    if (p < heap_lo || is_block.exists(p)) return 1;
    h = heap_mem[p];
    return h[7:0] == INFIX_TAG && is_block.exists(p - int'(h[31:16]));
  endfunction

  task automatic gc_check_to_space();
    bit is_block[int];
    int idx, bad, f;
    logic [VALUEW-1:0] hdr, v;
    bad = 0;
    for (idx = to_lo; idx < gc_free; idx += 1 + heap_mem[idx][31:16]) begin
      is_block[idx] = 1;
      if (heap_mem[idx][15:8] == GC_FORWARDED) bad++;
    end
    if (idx != gc_free) begin bad++; $display("BAD walk ended at %0d, gc_free %0d", idx, gc_free); end
    for (idx = to_lo; idx < gc_free; idx += 1 + hdr[31:16]) begin
      hdr = heap_mem[idx];
      if (hdr[7:0] < NO_SCAN_TAG)
        for (f = 1; f <= hdr[31:16]; f++) begin
          v = heap_mem[idx+f];
          if (!v[0] && !v[31] && !gc_valid_target(v, is_block)) begin bad++; $display("BAD heap blk@%0d tag %0d size %0d field %0d = %h", idx, hdr[7:0], hdr[31:16], f, v); end
        end
    end
    for (idx = sp; idx < (1 << STACK_AW) - 1; idx++) begin
      v = stack_mem[idx];
      if (!v[0] && !v[31] && !gc_valid_target(v, is_block)) begin bad++; $display("BAD stack[%0d] = %h", idx, v); end
    end
    for (idx = 0; idx < (1 << GLOBALS_AW); idx++) begin
      v = globals_mem[idx];
      if (!v[0] && !v[31] && !gc_valid_target(v, is_block)) begin bad++; $display("BAD global[%0d] = %h", idx, v); end
    end
    $display("GC %0d: %0d words live, semi-space %0d%s", gc_count + 1, gc_free - to_lo, gc_semi,
             bad ? " -- HEAP CHECK FAILED" : "");
    if (bad) $error("GC: %0d inconsistencies in to-space", bad);
  endtask
`endif

  always_comb begin
    case (opcode)
      MAKEBLOCK1: alloc_need = 2;
      MAKEBLOCK2: alloc_need = 3;
      MAKEBLOCK3: alloc_need = 4;
      MAKEBLOCK: alloc_need = alloc_wosize + 1;
      // ATOMs: a zero-size block of its own -- one header word (see the collector: an empty block is copied each time)
      ATOM0, ATOM, PUSHATOM0, PUSHATOM: alloc_need = 1;
      CLOSURE: alloc_need = 3 + nvars;
      CLOSUREREC: alloc_need = 3 * imm + nvars;  // header + 3f - 1 + nvars
      GRAB: alloc_need = (extra_args < imm) ? 5 + extra_args : 0;
      // caml_create_bytes, and the float primitives that box their answer; a length outside 0..262139 raises before anything is allocated
      C_CALL1: alloc_need = (imm == 16'h052) ? ((Int_val(accu) < 0 || Int_val(accu) > 262139) ? 0 : (Int_val(accu) >> 2) + 2)
                          : (imm == 16'h12f || imm == 16'h000 ||
                             imm == 16'h157 || imm == 16'h077) ? 3 : 0;
      // caml_make_vect len init: a header and len fields; a length outside 0..65535 raises before anything is allocated
      C_CALL2: alloc_need = (imm == 16'h0f1) ? ((Int_val(accu) < 0 || Int_val(accu) > 65535) ? 0 : Int_val(accu) + 1)
                          : (imm == 16'h003 || imm == 16'h166 ||
                             imm == 16'h118 || imm == 16'h054) ? 3 : 0;
      default: alloc_need = 0;
    endcase
  end

  always_ff @(posedge clk) begin
    // No memory requests unless a state makes them this cycle.
    st_re_a = 1'b0;
    st_we_a = 1'b0;
    st_re_b = 1'b0;
    st_addr_a = '0;
    st_addr_b = '0;
    st_wd_a = '0;
    hm_re_a = 1'b0;
    hm_we_a = 1'b0;
    hm_re_b = 1'b0;
    hm_addr_a = '0;
    hm_addr_b = '0;
    hm_wd_a = '0;
    gm_re_a = 1'b0;
    gm_we_a = 1'b0;
    gm_re_b = 1'b0;
    gm_addr_a = '0;
    gm_addr_b = '0;
    gm_wd_a = '0;
    putc_valid <= 1'b0;
    // Protected registers keep their values, corrected, unless assigned below.
    pc_d = pc;
    accu_d = accu;
    env_d = env;
    extra_args_d = extra_args;
    sp_d = sp;
    trapsp_d = trapsp;
    hp_d = hp;
    state_d = state;
    oo_id_d = oo_id;
    heap_lo_d = heap_lo;
    gc_semi_d = gc_semi;
    from_lo_d = from_lo;
    to_lo_d = to_lo;
    hp_limit_d = hp_limit;
    gc_free_d = gc_free;
    gc_scan_d = gc_scan;
    gc_scan_size_d = gc_scan_size;
    gc_i_d = gc_i;
    gc_j_d = gc_j;
    gc_phase_d = gc_phase;

    // Loading an image through port A while reset holds the VM still.
    if (reset && load_we) begin
      if (load_globals) begin
        gm_we_a = 1'b1;
        gm_addr_a = load_addr[GLOBALS_AW-1:0];
        gm_wd_a = load_data;
      end else begin
        hm_we_a = 1'b1;
        hm_addr_a = load_addr;
        hm_wd_a = load_data;
      end
    end

    if (reset) begin
      putc_char    <= '0;
      dbg_gc_active <= 1'b0;
      dbg_gc_beat  <= 1'b0;
      dbg_err      <= 1'b0;
      fp_op        <= '0;
      fp_unary     <= 1'b0;
      fp_from_int  <= 1'b0;
      fp_boxes     <= 1'b0;
      fp_negate    <= 1'b0;
      fp_lo        <= '0;
      fp_hi        <= '0;
      trap_valid   <= 1'b0;
      trap_prim    <= '0;
      trap_arg0    <= '0;
      trap_arg1    <= '0;
      rd_phase     <= 1'b0;
      tos_q        <= '0;
      st_a_was_tos <= 1'b0;
      state_d        = S_BOUNDEXN_MSG_HDR;
      bound_next   <= S_DONE;
      pc_d                    = '0;
      opcode                <= STOP;
      imm                   <= '0;
      imm_b                 <= '0;
      imm2                  <= '0;
      nvars                 <= '0;
      offset                <= '0;
      alloc_wosize          <= '0;
      alloc_tag             <= '0;
      accu_d                  = VAL_UNIT;
      env_d                   = '0;
      extra_args_d            = 8'd0;
      temp_arg1             <= '0;
      temp_arg2             <= '0;
      temp_arg3             <= '0;
      temp_field1           <= '0;
      temp_field2           <= '0;
      temp_field3           <= '0;
      temp_stack_val        <= '0;
      temp_heap_val         <= '0;
      temp_return_pc        <= '0;
      temp_return_env       <= '0;
      temp_extra_args       <= '0;
      op_cycle_count        <= '0;
      next_state_after_mem  <= S_DONE;
      temp_stack_addr       <= '0;
      temp_heap_addr        <= '0;
      temp_globals_addr     <= '0;


      sp_d                    = (1 << STACK_AW) - 1;
      trapsp_d                = (1 << STACK_AW) - 1;
      oo_id_d                 = 0;
      uncaught_exn          <= 1'b0;


      // the dynamic heap starts above the image, and never at index 0
      heap_lo_d  = heap_base;
      gc_semi_d  = semi_space;
      from_lo_d  = heap_base;
      hp_d       = heap_base;
      hp_limit_d = heap_base + semi_space;
      gc_count <= 0;
    end else if (!halted && !ecc_stopped) begin
      // A two-cycle state's request cycle sets this again (hold_for_read).
      rd_phase <= 1'b0;
      unique case (state)




        S_FETCH:
        if (!code_valid) ;  // wait for the fetch unit
        else if (code_oob) state_d = S_BOUND_ERROR;
        else if (sp < STACK_MARGIN[STACK_AW-1:0]) state_d = S_STACK_OVERFLOW;
        else begin
          opcode <= opcode_t'(code_rdata[7:0]);
          imm <= '0;
          nvars <= '0;
          offset <= '0;
          alloc_wosize <= '0;
          alloc_tag <= '0;

          `ifndef SYNTHESIS
          $display("  at fetch, acc=0x%08x, pc=%d, bytecode=%d", accu, pc, code_rdata);
          `endif
          `ifndef SYNTHESIS  // debug peeks; not part of the two-port datapath
          $display("  stack[sp+0]=0x%08x", stack_mem[sp+0]);
          $display("  stack[sp+1]=0x%08x", stack_mem[sp+1]);
          $display("  stack[sp+2]=0x%08x", stack_mem[sp+2]);
          $display("  stack[sp+3]=0x%08x", stack_mem[sp+3]);
          $display("  stack[sp+4]=0x%08x", stack_mem[sp+4]);
          $display("  heap[hp-1]=0x%08x", heap_mem[hp-1]);
          $display("  heap[hp-2]=0x%08x", heap_mem[hp-2]);
          $display("  heap[hp-3]=0x%08x", heap_mem[hp-3]);
          $display("  heap[hp-4]=0x%08x", heap_mem[hp-4]);
          `endif
          pc_d    = pc + 1;
          state_d = S_DECIDE_IMM;
        end




        S_DECIDE_IMM: begin
          if (opcode_has_imm8(opcode)) begin
            state_d = S_FETCH_IMM;
          end else if (opcode_has_imm16(opcode) || opcode == CLOSUREREC) begin
            state_d = S_FETCH_IMM;
            if (opcode == CLOSURE) begin
              nvars <= code_rdata;
              pc_d = pc + 1;
            end else if (opcode == CLOSUREREC) begin

              imm <= code_rdata;
              pc_d  = pc + 1;
            end else if (opcode == MAKEBLOCK) begin

              alloc_wosize <= code_rdata;
              pc_d = pc + 1;
            end else if (opcode == BEQ || opcode == BNEQ || 
                           opcode == BLTINT || opcode == BLEINT ||
                           opcode == BGTINT || opcode == BGEINT ||
                           opcode == BULTINT || opcode == BUGEINT) begin

              imm <= code_rdata;
              pc_d  = pc + 1;
            end else begin  // APPTERM, (PUSH)GETGLOBALFIELD, C_CALLN, GETPUBMET
              imm <= code_rdata;
              pc_d  = pc + 1;
            end
          end else begin
            state_d = S_EXEC;
          end
        end




        S_FETCH_IMM:
        if (!code_valid) ;  // wait for the fetch unit
        else begin
          if (opcode == CLOSUREREC) begin

            nvars <= code_rdata;
            pc_d = pc + 1;
            state_d = S_EXEC;
          end else if (opcode == CLOSURE) begin

            offset <= code_rdata;
            pc_d = pc + 1;
            state_d = S_EXEC;
          end else if (opcode == MAKEBLOCK) begin

            alloc_tag <= code_rdata;
            pc_d = pc + 1;
            state_d = S_EXEC;
          end else if (opcode == BEQ || opcode == BNEQ || opcode == BRANCHIF ||
                       opcode == BLTINT || opcode == BLEINT || opcode == BRANCHIFNOT ||
                       opcode == BGTINT || opcode == BGEINT || opcode == BRANCH ||
                       opcode == BULTINT || opcode == BUGEINT) begin

            offset <= code_rdata;
            pc_d = pc + 1;
            state_d = S_EXEC;
          end else if (opcode_has_imm16(opcode)) begin  // the second operand
            imm2  <= code_rdata;
            pc_d    = pc + 1;
            state_d = S_EXEC;
          end else begin
            imm   <= code_rdata;
            pc_d    = pc + 1;
            state_d = S_EXEC;
          end
        end




        S_EXEC: begin


          state_d = S_DONE;

          if (!rd_phase && alloc_need != 0 && {1'b0, hp} + alloc_need > hp_limit) begin
            gc_need <= alloc_need;  // collect, then run this instruction again
            state_d = S_GC_START;
          end else
          unique case (opcode)






            ACC0: begin
              temp_stack_addr <= sp + 0;
              next_state_after_mem <= S_DONE;
              state_d = S_STACK_READ;
            end





            ACC1: begin
              temp_stack_addr <= sp + 1;
              next_state_after_mem <= S_DONE;
              state_d = S_STACK_READ;
            end

            ACC2: begin
              temp_stack_addr <= sp + 2;
              next_state_after_mem <= S_DONE;
              state_d = S_STACK_READ;
            end

            ACC3: begin
              temp_stack_addr <= sp + 3;
              next_state_after_mem <= S_DONE;
              state_d = S_STACK_READ;
            end

            ACC4: begin
              temp_stack_addr <= sp + 4;
              next_state_after_mem <= S_DONE;
              state_d = S_STACK_READ;
            end

            ACC5: begin
              temp_stack_addr <= sp + 5;
              next_state_after_mem <= S_DONE;
              state_d = S_STACK_READ;
            end

            ACC6: begin
              temp_stack_addr <= sp + 6;
              next_state_after_mem <= S_DONE;
              state_d = S_STACK_READ;
            end

            ACC7: begin
              temp_stack_addr <= sp + 7;
              next_state_after_mem <= S_DONE;
              state_d = S_STACK_READ;
            end

            ACC: begin
              temp_stack_addr <= sp + imm;
              next_state_after_mem <= S_DONE;
              state_d = S_STACK_READ;
            end




            APPLY: begin
              extra_args_d = imm - 1;
              temp_heap_addr <= Heap_index_of_ptr(accu) + 1;  // Read closure[1]
              state_d = S_HEAP_READ;
              next_state_after_mem <= S_APPLY1_SETPC;
            end



            APPLY1:
            if (!rd_phase) begin
              stack_read_a(sp);  // tos
              hold_for_read();
            end else begin
              stack_write(sp - 3, st_rd_a);
              op_cycle_count <= 0;
              state_d          = S_APPLY1_WRITE_FRAME;
            end


            PUSH_RETADDR: begin
              op_cycle_count <= 0;
              state_d = S_PUSH_RETADDR_WRITE_FRAME;
            end



































            // APPLY2/APPLY3: the arguments move down 3 slots, and the return
            // frame (pc, env, extra_args) goes in above them:
            //   sp -= 3; sp[0..n-1] = args; sp[n..n+2] = pc, env, extra_args
            APPLY2, APPLY3:
            if (!rd_phase) begin
              stack_read_a(sp);
              stack_read_b(sp + 1);
              hold_for_read();
            end else begin
              stack_write(sp - 3, st_rd_a);
              temp_arg2 <= st_rd_b;  // written next cycle: one stack write per cycle
              op_cycle_count <= 0;
              state_d = (opcode == APPLY2) ? S_APPLY2_WRITE_FRAME : S_APPLY3_WRITE_FRAME;
            end


































































            APPTERM1:
            if (!rd_phase) begin
              stack_read_a(sp);  // tos
              hold_for_read();
            end else begin
              temp_arg1 <= st_rd_a;
              sp_d        = sp + imm - 1;
              state_d     = S_APPTERM1_WRITE;
            end

























            APPTERM2: begin
              temp_stack_addr <= sp;
              imm_b <= 2;
              op_cycle_count <= 0;
              state_d = S_APPTERM2_READ_ARGS;
            end












































            // APPTERM nargs, slotsize: the nargs arguments slide up over the
            // slotsize - nargs slots of the current frame, top one first
            // (the destination is never below the source), then a jump.
            APPTERM: begin
              op_cycle_count <= imm - 1;
              state_d = S_APPTERM_COPY;
            end

            APPTERM3: begin
              temp_stack_addr <= sp;
              imm_b <= 3;
              op_cycle_count <= 0;
              state_d = S_APPTERM3_READ_ARGS;
            end






















































            NEGINT: begin
              accu_d = Val_int(-Int_val(accu));
            end

            ADDINT:
            if (!rd_phase) begin
              stack_read_a(sp);  // tos
              hold_for_read();
            end else begin
              accu_d = Val_int(Int_val(accu) + Int_val(st_rd_a));
              sp_d   = sp + 1;
            end

            SUBINT:
            if (!rd_phase) begin
              stack_read_a(sp);  // tos
              hold_for_read();
            end else begin
              accu_d = Val_int(Int_val(accu) - Int_val(st_rd_a));
              sp_d   = sp + 1;
            end

            MULINT:
            if (!rd_phase) begin
              stack_read_a(sp);  // tos
              hold_for_read();
            end else begin
              // The product in one cycle is the design's longest path: three
              // DSP48s and the carry chains that add their partial products,
              // 27 levels of logic.  Registering the operands and then the
              // product puts those registers inside the DSPs and costs two
              // cycles on an instruction the programs here rarely execute.
              mul_a <= Int_val(accu);
              mul_b <= Int_val(st_rd_a);
              sp_d    = sp + 1;
              state_d = S_MUL_MUL;
            end

            DIVINT:
            if (!rd_phase) begin
              stack_read_a(sp);  // tos
              hold_for_read();
            end else begin
              sp_d = sp + 1;
              if (Int_val(st_rd_a) == 0) state_d = S_ZERO_DIVIDE;
              else begin
                div_start(Int_val(accu), Int_val(st_rd_a), 1'b0);
                state_d = S_DIV_ITER;
              end
            end

            MODINT:
            if (!rd_phase) begin
              stack_read_a(sp);  // tos
              hold_for_read();
            end else begin
              sp_d = sp + 1;
              if (Int_val(st_rd_a) == 0) state_d = S_ZERO_DIVIDE;
              else begin
                div_start(Int_val(accu), Int_val(st_rd_a), 1'b1);
                state_d = S_DIV_ITER;
              end
            end

            ANDINT:
            if (!rd_phase) begin
              stack_read_a(sp);  // tos
              hold_for_read();
            end else begin
              accu_d = Val_int(Int_val(accu) & Int_val(st_rd_a));
              sp_d   = sp + 1;
            end

            ORINT:
            if (!rd_phase) begin
              stack_read_a(sp);  // tos
              hold_for_read();
            end else begin
              accu_d = Val_int(Int_val(accu) | Int_val(st_rd_a));
              sp_d   = sp + 1;
            end

            XORINT:
            if (!rd_phase) begin
              stack_read_a(sp);  // tos
              hold_for_read();
            end else begin
              accu_d = Val_int(Int_val(accu) ^ Int_val(st_rd_a));
              sp_d   = sp + 1;
            end

            LSLINT:
            if (!rd_phase) begin
              stack_read_a(sp);  // tos
              hold_for_read();
            end else begin
              accu_d = Val_int(Int_val(accu) << Int_val(st_rd_a));
              sp_d   = sp + 1;
            end

            LSRINT:
            if (!rd_phase) begin
              stack_read_a(sp);  // tos
              hold_for_read();
            end else begin
              accu_d = {{(VALUEW-32){1'b0}}, (accu[31:0] >> Int_val(st_rd_a)) | 32'd1};  // unsigned: Int_val would shift the sign in
              sp_d   = sp + 1;
            end

            ASRINT:
            if (!rd_phase) begin
              stack_read_a(sp);  // tos
              hold_for_read();
            end else begin
              accu_d = Val_int($signed(Int_val(accu)) >>> Int_val(st_rd_a));
              sp_d   = sp + 1;
            end


            EQ:
            if (!rd_phase) begin
              stack_read_a(sp);  // tos
              hold_for_read();
            end else if (accu[0] || st_rd_a[0]) begin
              accu_d = (accu == st_rd_a) ? VAL_TRUE : VAL_FALSE;
              sp_d   = sp + 1;
            end else begin
              // two blocks: if they are boxed doubles this is a float
              // comparison.  A language whose operators are shared between
              // the integers and the floats cannot say which it meant, and
              // the tag can.  The immediate case above is untouched, so
              // integer code pays one bit test and no memory access.
              cmp_fp_op <= FP_EQ;
              cmp_negate <= 1'b0;
              temp_heap_addr <= Heap_index_of_ptr(accu);
              state_d = S_CMP_TAG;
            end

            NEQ:
            if (!rd_phase) begin
              stack_read_a(sp);  // tos
              hold_for_read();
            end else if (accu[0] || st_rd_a[0]) begin
              accu_d = (accu != st_rd_a) ? VAL_TRUE : VAL_FALSE;
              sp_d   = sp + 1;
            end else begin
              // two blocks: if they are boxed doubles this is a float
              // comparison.  A language whose operators are shared between
              // the integers and the floats cannot say which it meant, and
              // the tag can.  The immediate case above is untouched, so
              // integer code pays one bit test and no memory access.
              cmp_fp_op <= FP_EQ;
              cmp_negate <= 1'b1;
              temp_heap_addr <= Heap_index_of_ptr(accu);
              state_d = S_CMP_TAG;
            end

            LTINT:
            if (!rd_phase) begin
              stack_read_a(sp);  // tos
              hold_for_read();
            end else if (accu[0] || st_rd_a[0]) begin
              accu_d = (Int_val(accu) < Int_val(st_rd_a)) ? VAL_TRUE : VAL_FALSE;
              sp_d   = sp + 1;
            end else begin
              // two blocks: if they are boxed doubles this is a float
              // comparison.  A language whose operators are shared between
              // the integers and the floats cannot say which it meant, and
              // the tag can.  The immediate case above is untouched, so
              // integer code pays one bit test and no memory access.
              cmp_fp_op <= FP_LT;
              cmp_negate <= 1'b0;
              temp_heap_addr <= Heap_index_of_ptr(accu);
              state_d = S_CMP_TAG;
            end

            LEINT:
            if (!rd_phase) begin
              stack_read_a(sp);  // tos
              hold_for_read();
            end else if (accu[0] || st_rd_a[0]) begin
              accu_d = (Int_val(accu) <= Int_val(st_rd_a)) ? VAL_TRUE : VAL_FALSE;
              sp_d   = sp + 1;
            end else begin
              // two blocks: if they are boxed doubles this is a float
              // comparison.  A language whose operators are shared between
              // the integers and the floats cannot say which it meant, and
              // the tag can.  The immediate case above is untouched, so
              // integer code pays one bit test and no memory access.
              cmp_fp_op <= FP_LE;
              cmp_negate <= 1'b0;
              temp_heap_addr <= Heap_index_of_ptr(accu);
              state_d = S_CMP_TAG;
            end

            GTINT:
            if (!rd_phase) begin
              stack_read_a(sp);  // tos
              hold_for_read();
            end else begin
              accu_d = (Int_val(accu) > Int_val(st_rd_a)) ? VAL_TRUE : VAL_FALSE;
              sp_d   = sp + 1;
            end

            GEINT:
            if (!rd_phase) begin
              stack_read_a(sp);  // tos
              hold_for_read();
            end else begin
              accu_d = (Int_val(accu) >= Int_val(st_rd_a)) ? VAL_TRUE : VAL_FALSE;
              sp_d   = sp + 1;
            end


            CONST0:   accu_d = Val_int(0);
            CONST1:   accu_d = Val_int(1);
            CONST2:   accu_d = Val_int(2);
            CONST3:   accu_d = Val_int(3);
            CONSTINT: accu_d = Val_int($signed(imm));


            OFFSETINT: accu_d = Val_int(Int_val(accu) + $signed(imm));


            PUSHCONST0: begin
              sp_d = sp - 1;
              stack_write(sp-1, accu);
              accu_d = Val_int(0);
            end

            PUSHCONST1: begin
              sp_d = sp - 1;
              stack_write(sp-1, accu);
              accu_d = Val_int(1);
            end

            PUSHCONST2: begin
              sp_d = sp - 1;
              stack_write(sp-1, accu);
              accu_d = Val_int(2);
            end

            PUSHCONST3: begin
              sp_d = sp - 1;
              stack_write(sp-1, accu);
              accu_d = Val_int(3);
            end

            PUSHCONSTINT: begin
              sp_d = sp - 1;
              stack_write(sp-1, accu);
              accu_d = Val_int($signed(imm));
            end





            ASSIGN: begin
              stack_write(sp+imm, accu);
              accu_d  = VAL_UNIT;
              state_d = S_DONE;
            end





            BOOLNOT: accu_d = (accu == VAL_FALSE) ? VAL_TRUE : VAL_FALSE;

            // ISINT: is accu an immediate?  ocamlc emits it for a match on a type with one constant
            // constructor and several others, such as Coq's Z (Z0 | Zpos | Zneg).
            ISINT: accu_d = accu[0] ? VAL_TRUE : VAL_FALSE;

            BRANCH: begin
              pc_d = pc + $signed(offset) - 1;
            end

            BRANCHIF: begin
              if (accu != VAL_FALSE) begin
                pc_d = pc + $signed(offset) - 1;
              end
            end

            BRANCHIFNOT: begin
              if (accu == VAL_FALSE) begin
                pc_d = pc + $signed(offset) - 1;
              end
            end




            BEQ: begin  // an integer constant against a value that may be a block, whose address must not be read as one
              if (accu[0] && $signed(imm) == Int_val(accu)) begin
                pc_d = pc + $signed(offset) - 1;
              end
            end

            BNEQ: begin
              if (!accu[0] || $signed(imm) != Int_val(accu)) begin
                pc_d = pc + $signed(offset) - 1;
              end
            end

            BLTINT: begin
              if ($signed(imm) < Int_val(accu)) begin
                pc_d = pc + $signed(offset) - 1;
              end
            end

            BLEINT: begin
              if ($signed(imm) <= Int_val(accu)) begin
                pc_d = pc + $signed(offset) - 1;
              end
            end

            BGTINT: begin
              if ($signed(imm) > Int_val(accu)) begin
                pc_d = pc + $signed(offset) - 1;
              end
            end

            BGEINT: begin
              if ($signed(imm) >= Int_val(accu)) begin
                pc_d = pc + $signed(offset) - 1;
              end
            end

            BULTINT: begin
              if ($unsigned($signed(imm)) < $unsigned(Int_val(accu))) begin
                pc_d = pc + $signed(offset) - 1;
              end
            end

            BUGEINT: begin
              if ($unsigned($signed(imm)) >= $unsigned(Int_val(accu))) begin
                pc_d = pc + $signed(offset) - 1;
              end
            end


            // SWITCH sizes: a jump table follows, (sizes & 0xFFFF) entries for
            // the constant constructors, then one per block tag.  pc is the
            // table: step to the entry, then jump to table + entry.
            SWITCH:
            if (accu[0]) begin
              temp_index <= Int_val(accu);
              pc_d = pc + Int_val(accu);
              state_d = S_SWITCH_JUMP;
            end else begin
              temp_heap_addr <= Heap_index_of_ptr(accu);  // the tag is in the header
              state_d = S_SWITCH_TAG;
            end


            // GRAB n: enough arguments, or partial application: a closure
            // {RESTART, closinfo, env, the 1 + extra_args arguments} returned
            // to the caller.  RESTART (just before GRAB) unpacks one again.
            GRAB:
            if (extra_args >= imm) begin
              extra_args_d = extra_args - imm;
            end else begin
              alloc_wosize <= 3 + 1 + extra_args;
              alloc_tag <= TAG_CLOSURE;
              alloc_prefix <= 3;
              alloc_nfuncs <= 0;
              alloc_use_accu <= 1'b0;
              alloc_code <= pc - 3;  // the RESTART before this GRAB
              alloc_push_result <= 1'b0;
              alloc_then_return <= 1'b1;
              state_d = S_ALLOC_HDR;
            end

            RESTART: begin
              temp_heap_addr <= Heap_index_of_ptr(env);
              state_d = S_RESTART_HDR;
            end


            STOP: begin

              state_d = S_DONE;
            end





            ENVACC1: begin
              temp_heap_addr <= Heap_index_of_ptr(env) + 1 + 1;
              next_state_after_mem <= S_DONE;
              state_d = S_HEAP_READ;
              next_state_after_mem <= S_ENVACC_DONE;
            end

            ENVACC2: begin
              temp_heap_addr <= Heap_index_of_ptr(env) + 1 + 2;
              state_d = S_HEAP_READ;
              next_state_after_mem <= S_ENVACC_DONE;
            end

            ENVACC3: begin
              temp_heap_addr <= Heap_index_of_ptr(env) + 1 + 3;
              state_d = S_HEAP_READ;
              next_state_after_mem <= S_ENVACC_DONE;
            end

            ENVACC4: begin
              temp_heap_addr <= Heap_index_of_ptr(env) + 1 + 4;
              state_d = S_HEAP_READ;
              next_state_after_mem <= S_ENVACC_DONE;
            end

            ENVACC: begin
              temp_heap_addr <= Heap_index_of_ptr(env) + 1 + imm;
              state_d = S_HEAP_READ;
              next_state_after_mem <= S_ENVACC_DONE;
            end





            GETFIELD0: begin
              temp_heap_addr <= Heap_index_of_ptr(accu) + 1 + 0;
              state_d = S_HEAP_READ;
              next_state_after_mem <= S_GETFIELD_DONE;
            end

            GETFIELD1: begin
              temp_heap_addr <= Heap_index_of_ptr(accu) + 1 + 1;
              state_d = S_HEAP_READ;
              next_state_after_mem <= S_GETFIELD_DONE;
            end

            GETFIELD2: begin
              temp_heap_addr <= Heap_index_of_ptr(accu) + 1 + 2;
              state_d = S_HEAP_READ;
              next_state_after_mem <= S_GETFIELD_DONE;
            end

            GETFIELD3: begin
              temp_heap_addr <= Heap_index_of_ptr(accu) + 1 + 3;
              state_d = S_HEAP_READ;
              next_state_after_mem <= S_GETFIELD_DONE;
            end

            GETFIELD: begin
              temp_heap_addr <= Heap_index_of_ptr(accu) + 1 + imm;
              state_d = S_HEAP_READ;
              next_state_after_mem <= S_GETFIELD_DONE;
            end





            PUSHTRAP: begin
              op_cycle_count <= 0;
              state_d = S_PUSHTRAP_WRITE_FRAME;
            end

            POPTRAP: state_d = S_POPTRAP;

            // RERAISE and RAISE_NOTRACE differ only in the backtrace, which
            // this machine does not keep.
            RAISE, RERAISE, RAISE_NOTRACE: state_d = S_RAISE_ENTER;

            GETGLOBAL: begin
              temp_globals_addr <= imm[GLOBALS_AW-1:0];
              state_d = S_GLOBALS_READ;
              next_state_after_mem <= S_DONE;
            end




            SETGLOBAL: begin
              globals_write(imm[GLOBALS_AW-1:0], accu);
              accu_d = VAL_UNIT;
              state_d = S_DONE;
            end



            // MAKEBLOCK n,tag (both operands fetched into alloc_wosize,
            // alloc_tag) and MAKEBLOCK1-3 tag: field 0 = accu, then sp[0]...
            MAKEBLOCK, MAKEBLOCK1, MAKEBLOCK2, MAKEBLOCK3: begin
              if (opcode != MAKEBLOCK) begin
                alloc_wosize <= (opcode == MAKEBLOCK1) ? 1 : (opcode == MAKEBLOCK2) ? 2 : 3;
                alloc_tag    <= imm;
              end
              alloc_prefix <= 0;
              alloc_nfuncs <= 0;
              alloc_use_accu <= 1'b1;
              alloc_push_result <= 1'b0;
              alloc_then_return <= 1'b0;
              state_d = S_ALLOC_HDR;
            end





























































            // OFFSETREF n: Field(accu, 0) += n (as an OCaml int); accu = unit
            OFFSETREF:
            if (!rd_phase) begin
              heap_read_a(Heap_index_of_ptr(accu) + 1);
              hold_for_read();
            end else begin
              heap_write(Heap_index_of_ptr(accu) + 1, hm_rd_a + (imm << 1));
              accu_d = VAL_UNIT;
            end











            POP: begin
              sp_d = sp + imm;
              state_d = S_DONE;
            end





            PUSH: begin
              sp_d = sp - 1;
              stack_write(sp-1, accu);
              state_d = S_DONE;
            end





            PUSHACC0: begin
              temp_stack_addr <= sp - 1;
              state_d = S_PUSHACC_WRITE;
            end

            PUSHACC1: begin
              temp_stack_addr <= sp + 0;
              state_d = S_PUSHACC_WRITE;
            end

            PUSHACC2: begin
              temp_stack_addr <= sp + 1;
              state_d = S_PUSHACC_WRITE;
            end

            PUSHACC3: begin
              temp_stack_addr <= sp + 2;
              state_d = S_PUSHACC_WRITE;
            end

            PUSHACC4: begin
              temp_stack_addr <= sp + 3;
              state_d = S_PUSHACC_WRITE;
            end

            PUSHACC5: begin
              temp_stack_addr <= sp + 4;
              state_d = S_PUSHACC_WRITE;
            end

            PUSHACC6: begin
              temp_stack_addr <= sp + 5;
              state_d = S_PUSHACC_WRITE;
            end

            PUSHACC7: begin
              temp_stack_addr <= sp + 6;
              state_d = S_PUSHACC_WRITE;
            end

            PUSHACC: begin
              temp_stack_addr <= sp + imm - 1;
              state_d = S_PUSHACC_WRITE;
            end





            PUSHENVACC1: begin
              sp_d = sp - 1;
              stack_write(sp-1, accu);
              temp_heap_addr <= Heap_index_of_ptr(env) + 1 + 1;
              state_d = S_HEAP_READ;
              next_state_after_mem <= S_ENVACC_DONE;
            end

            PUSHENVACC2: begin
              sp_d = sp - 1;
              stack_write(sp-1, accu);
              temp_heap_addr <= Heap_index_of_ptr(env) + 1 + 2;
              state_d = S_HEAP_READ;
              next_state_after_mem <= S_ENVACC_DONE;
            end

            PUSHENVACC3: begin
              sp_d = sp - 1;
              stack_write(sp-1, accu);
              temp_heap_addr <= Heap_index_of_ptr(env) + 1 + 3;
              state_d = S_HEAP_READ;
              next_state_after_mem <= S_ENVACC_DONE;
            end

            PUSHENVACC4: begin
              sp_d = sp - 1;
              stack_write(sp-1, accu);
              temp_heap_addr <= Heap_index_of_ptr(env) + 1 + 4;
              state_d = S_HEAP_READ;
              next_state_after_mem <= S_ENVACC_DONE;
            end

            PUSHENVACC: begin
              sp_d = sp - 1;
              stack_write(sp-1, accu);
              temp_heap_addr <= Heap_index_of_ptr(env) + 1 + imm;
              state_d = S_HEAP_READ;
              next_state_after_mem <= S_ENVACC_DONE;
            end





            PUSHOFFSETCLOSURE: begin
              sp_d = sp - 1;
              stack_write(sp-1, accu);
              accu_d = env + (Sext32(imm) << 2);   // a sibling before this closure has a negative offset
            end





            RETURN:
            if (extra_args != 0) begin  // over-application: apply the result
              sp_d = sp + imm;
              extra_args_d = extra_args - 1;
              temp_heap_addr <= Heap_index_of_ptr(accu) + 1;
              state_d = S_HEAP_READ;
              next_state_after_mem <= S_APPLY1_SETPC;  // pc = Code_val(accu), env = accu
            end else begin
              op_cycle_count <= 0;
              state_d = S_RETURN_READ_FRAME;
            end

































            SETFIELD0:
            if (!rd_phase) begin
              stack_read_a(sp);  // tos
              hold_for_read();
            end else begin
              heap_write(Heap_index_of_ptr(accu) + 1 + 0, st_rd_a);
              sp_d = sp + 1;  // Field(accu, n) = *sp++; accu = unit
              accu_d = VAL_UNIT;
              state_d = S_DONE;
            end

            SETFIELD1:
            if (!rd_phase) begin
              stack_read_a(sp);  // tos
              hold_for_read();
            end else begin
              heap_write(Heap_index_of_ptr(accu) + 1 + 1, st_rd_a);
              sp_d = sp + 1;  // Field(accu, n) = *sp++; accu = unit
              accu_d = VAL_UNIT;
              state_d = S_DONE;
            end

            SETFIELD2:
            if (!rd_phase) begin
              stack_read_a(sp);  // tos
              hold_for_read();
            end else begin
              heap_write(Heap_index_of_ptr(accu) + 1 + 2, st_rd_a);
              sp_d = sp + 1;  // Field(accu, n) = *sp++; accu = unit
              accu_d = VAL_UNIT;
              state_d = S_DONE;
            end

            SETFIELD3:
            if (!rd_phase) begin
              stack_read_a(sp);  // tos
              hold_for_read();
            end else begin
              heap_write(Heap_index_of_ptr(accu) + 1 + 3, st_rd_a);
              sp_d = sp + 1;  // Field(accu, n) = *sp++; accu = unit
              accu_d = VAL_UNIT;
              state_d = S_DONE;
            end

            SETFIELD:
            if (!rd_phase) begin
              stack_read_a(sp);  // tos
              hold_for_read();
            end else begin
              heap_write(Heap_index_of_ptr(accu) + 1 + imm, st_rd_a);
              sp_d = sp + 1;  // Field(accu, n) = *sp++; accu = unit
              accu_d = VAL_UNIT;
              state_d = S_DONE;
            end

            VECTLENGTH: begin
              temp_heap_addr <= Heap_index_of_ptr(accu);
              state_d = S_HEAP_READ;
              next_state_after_mem <= S_VECTLENGTH_CALC;
            end

            // GETSTRINGCHAR / GETBYTESCHAR: accu = the byte at Int_val sp[0]; pops it.  OCaml leaves an index outside
            // the string undefined here; this machine checks it, as caml_string_get does, and raises Invalid_argument.
            GETSTRINGCHAR, GETBYTESCHAR:
            if (!rd_phase) begin
              stack_read_a(sp);  // index
              hold_for_read();
            end else begin
              temp_base_ptr <= accu;
              temp_index    <= Int_val(st_rd_a);
              bound_next    <= S_STRGET_READ;
              sp_d = sp + 1;
              state_d = S_STRBOUND_HDR;
            end

            // SETBYTESCHAR: accu.[Int_val sp[0]] <- Int_val sp[1]; pops both; accu = unit.  The index is checked, as caml_bytes_set's is.
            SETBYTESCHAR:
            if (!rd_phase) begin
              stack_read_a(sp);  // index
              stack_read_b(sp + 1);  // the char
              hold_for_read();
            end else begin
              temp_base_ptr <= accu;
              temp_index    <= Int_val(st_rd_a);
              bound_next    <= S_BYTESET_RMW;
              byte_value <= st_rd_b[8:1];
              sp_d = sp + 2;
              accu_d = VAL_UNIT;
              state_d = S_STRBOUND_HDR;
            end

            // SETVECTITEM: accu.(Int_val sp[0]) <- sp[1]; pops both.  OCaml leaves an index outside the array undefined
            // here and in GETVECTITEM; this machine checks both, as caml_array_set and caml_array_get do.
            SETVECTITEM:
            if (!rd_phase) begin
              stack_read_a(sp);  // index
              stack_read_b(sp + 1);  // value
              hold_for_read();
            end else begin
              temp_index <= Int_val(st_rd_a);
              temp_value <= st_rd_b;
              temp_base_ptr <= accu;
              temp_heap_addr <= Heap_index_of_ptr(accu);  // the header, for the array's size
              state_d = S_HEAP_READ;
              next_state_after_mem <= S_ARRBOUND_SET;
            end

            GETVECTITEM:
            if (!rd_phase) begin
              stack_read_a(sp);  // the index
              hold_for_read();
            end else begin
              temp_index <= Int_val(st_rd_a);  // Get index from stack
              sp_d = sp + 1;  // Pop index from stack
              temp_heap_addr <= Heap_index_of_ptr(accu);  // the header, for the array's size
              state_d = S_HEAP_READ;
              next_state_after_mem <= S_ARRBOUND_GET;
            end

            C_CALL1: begin
              unique case (imm)
                16'h0fd: caml_ml_flush();
                16'h103: caml_ml_open_descriptor_in();
                16'h104: caml_ml_open_descriptor_out();
                16'h136: begin  // caml_obj_dup: copy a block (array literals)
                  if (accu[0]) state_d = S_DONE;  // an immediate is its own copy
                  else begin
                    temp_heap_addr <= Heap_index_of_ptr(accu);
                    state_d = S_DUP_HDR;
                  end
                end
                16'h052: begin  // caml_create_bytes len: zero-filled, padded like a string; more than 65535 words, or a negative length, raises Invalid_argument
                  if (Int_val(accu) < 0 || Int_val(accu) > 262139) state_d = S_BOUND_ERROR;
                  else begin
                    alloc_base <= hp;
                    alloc_wosize <= (Int_val(accu) >> 2) + 1;
                    temp_index <= Int_val(accu);
                    heap_write(hp, Make_header((Int_val(accu) >> 2) + 1, STRING_TAG));
                    alloc_i <= 0;
                    state_d = S_CREATE_BYTES;
                  end
                end
                16'h164: ;  // caml_string_of_bytes: the same block (safe-string)
                16'h0f7, 16'h116: begin  // caml_ml_bytes_length, caml_ml_string_length
                  temp_heap_addr <= Heap_index_of_ptr(accu);
                  state_d = S_STRLEN_HDR;
                end
                16'h193: begin  // vm_io_read addr
                  trap_valid <= 1'b1;
                  trap_prim  <= TRAP_IO_READ;
                  trap_arg0  <= Int_val(accu);
                  state_d      = S_IO_WAIT;
                end
                // caml_ensure_stack_capacity: ocamlc emits this ahead of any
                // code block whose stack use passes its threshold -- a module
                // with enough top-level definitions does it.  The stack here is
                // a fixed block RAM, so there is nothing to grow: answer unit.
                16'h05a: accu_d = VAL_UNIT;
                // The float primitives that take one operand.  gt and ge are
                // lt and le with the operands the other way round, and neq
                // is eq negated, so the peripheral needs neither.
                16'h12f: fp_begin(FP_NEG,    1'b1, 1'b0, 1'b1, 1'b0);  // caml_neg_float
                16'h000: fp_begin(FP_ABS,    1'b1, 1'b0, 1'b1, 1'b0);  // caml_abs_float
                16'h157: fp_begin(FP_SQRT,   1'b1, 1'b0, 1'b1, 1'b0);  // caml_sqrt_float
                16'h077: fp_begin(FP_OF_INT, 1'b1, 1'b1, 1'b1, 1'b0);  // caml_float_of_int
                16'h0e1: fp_begin(FP_TO_INT, 1'b1, 1'b0, 1'b0, 1'b0);  // caml_int_of_float
                16'h084: begin  // caml_fresh_oo_id: the next identity
                  accu_d  = Val_int(oo_id);
                  oo_id_d = oo_id + 1;
                end
                default: begin
                  `ifndef SYNTHESIS
                  $display("Unsupported C_CALL1: 0x%x", imm);
                  `endif
                  accu_d = VAL_UNIT;
                end
              endcase
            end

            C_CALL2:
            if (!rd_phase) begin
              stack_read_a(sp);  // tos, printed by the primitives
              hold_for_read();
            end else begin
              unique case (imm)
                16'h108: caml_ml_output_char();
                16'h00d, 16'h00c: begin  // caml_array_get_addr, caml_array_get: Field(accu, Int_val(tos))
                  // the safe accessor, so the index is checked: read the
                  // header, not the field, and decide there
                  temp_index     <= Int_val(st_rd_a);
                  temp_heap_addr <= Heap_index_of_ptr(accu);
                  state_d = S_HEAP_READ;
                  next_state_after_mem <= S_ARRBOUND_GET;
                end
                16'h0f1: begin  // caml_make_vect len init: Atom(0) for 0, else len fields all init; a length outside 0..65535 raises Invalid_argument
                  if (Int_val(accu) < 0 || Int_val(accu) > 65535) state_d = S_BOUND_ERROR;
                  else if (Int_val(accu) == 0) begin
                    alloc_wosize <= '0; alloc_tag <= '0; alloc_prefix <= 0; alloc_nfuncs <= 0; alloc_use_accu <= 1'b0;
                    alloc_push_result <= 1'b0; alloc_then_return <= 1'b0;
                    state_d = S_ALLOC_HDR;
                  end else begin
                    vec_init     <= st_rd_a;
                    alloc_base   <= hp;
                    alloc_wosize <= Int_val(accu);
                    heap_write(hp, Make_header(Int_val(accu), 0));
                    alloc_i <= 0;
                    state_d = S_MAKEVECT;
                  end
                end
                16'h15b, 16'h03a: caml_string_get();  // caml_string_get, caml_bytes_get
                16'h15a, 16'h163: begin  // caml_string_equal, caml_string_notequal
                  temp_heap_addr <= Heap_index_of_ptr(accu);
                  str2_addr <= Heap_index_of_ptr(st_rd_a);
                  streq_negate <= imm == 16'h163;
                  state_d = S_STREQ_HDR;
                end
                16'h003: fp_begin(FP_ADD, 1'b0, 1'b0, 1'b1, 1'b0);  // caml_add_float
                16'h166: fp_begin(FP_SUB, 1'b0, 1'b0, 1'b1, 1'b0);  // caml_sub_float
                16'h118: fp_begin(FP_MUL, 1'b0, 1'b0, 1'b1, 1'b0);  // caml_mul_float
                16'h054: fp_begin(FP_DIV, 1'b0, 1'b0, 1'b1, 1'b0);  // caml_div_float
                16'h068: fp_begin(FP_EQ,  1'b0, 1'b0, 1'b0, 1'b0);  // caml_eq_float
                16'h130: fp_begin(FP_EQ,  1'b0, 1'b0, 1'b0, 1'b1);  // caml_neq_float
                16'h0ee: fp_begin(FP_LT,  1'b0, 1'b0, 1'b0, 1'b0);  // caml_lt_float
                16'h0e6: fp_begin(FP_LE,  1'b0, 1'b0, 1'b0, 1'b0);  // caml_le_float
                16'h194: begin  // vm_io_write addr data
                  trap_valid <= 1'b1;
                  trap_prim  <= TRAP_IO_WRITE;
                  trap_arg0  <= Int_val(accu);
                  trap_arg1  <= Int_val(st_rd_a);
                  state_d      = S_IO_WAIT;
                end
                default: begin
                  `ifndef SYNTHESIS
                  $display("Unsupported C_CALL2: 0x%x", imm);
                  `endif
                  accu_d = VAL_UNIT;
                end
              endcase
              sp_d = sp + 1;
            end

            C_CALL3:
            if (imm == 16'h044) begin  // caml_bytes_set: SETBYTESCHAR's layout
              if (!rd_phase) begin
                stack_read_a(sp);  // index
                stack_read_b(sp + 1);  // the char
                hold_for_read();
              end else begin
                temp_base_ptr <= accu;
                temp_index    <= Int_val(st_rd_a);
                byte_value    <= st_rd_b[8:1];
                sp_d   = sp + 2;
                accu_d = VAL_UNIT;
                bound_next <= S_BYTESET_RMW;
                state_d      = S_STRBOUND_HDR;
              end
            end else if (imm == 16'h00f || imm == 16'h00e) begin  // caml_array_set_addr, caml_array_set
              if (!rd_phase) begin
                stack_read_a(sp);  // index
                stack_read_b(sp + 1);  // value
                hold_for_read();
              end else begin
                temp_index <= Int_val(st_rd_a);
                temp_value <= st_rd_b;
                temp_base_ptr <= accu;
                temp_heap_addr <= Heap_index_of_ptr(accu);
                state_d = S_HEAP_READ;             // the header, to check the index
                next_state_after_mem <= S_ARRBOUND_SET;
              end
            end else begin
              `ifndef SYNTHESIS
              $display("Unsupported C_CALL3: 0x%x", imm);
              `endif
              accu_d = VAL_UNIT;
              sp_d = sp + 2;
            end

            C_CALL4: begin

              accu_d = VAL_UNIT;
              sp_d = sp + 3;
            end

            C_CALL5: begin

              accu_d = VAL_UNIT;
              sp_d = sp + 4;
            end

            C_CALLN: begin

              accu_d = VAL_UNIT;
              sp_d = sp + imm;
            end

            // ATOM n, ATOM0 and the PUSH forms: an empty block of tag n.  The runtime's Atom(n) is one shared static block; here it is a
            // fresh header-only block each time (nothing is static in this heap), which is as good as long as nothing compares them by address.
            ATOM0, ATOM, PUSHATOM0, PUSHATOM: begin
              logic [31:0] old_sp;
              old_sp = sp;
              if (opcode == PUSHATOM0 || opcode == PUSHATOM) begin
                sp_d = sp - 1;
                stack_write(old_sp - 1, accu);
              end
              alloc_wosize <= '0;
              alloc_tag    <= (opcode == ATOM || opcode == PUSHATOM) ? imm : '0;
              alloc_prefix <= 0;
              alloc_nfuncs <= 0;
              alloc_use_accu <= 1'b0;
              alloc_push_result <= 1'b0;
              alloc_then_return <= 1'b0;
              state_d = S_ALLOC_HDR;
            end

            // CLOSURE nvars,ofs and CLOSUREREC 1,nvars,ofs: a closure block
            // {code, closinfo, accu, sp[0], ...}; CLOSUREREC then pushes it.
            CLOSURE: begin
              alloc_wosize <= 2 + nvars;
              alloc_tag <= TAG_CLOSURE;
              alloc_prefix <= 2;
              alloc_code <= $signed(pc) + $signed(offset) - 1;
              alloc_nfuncs <= 0;
              alloc_use_accu <= nvars != 0;
              alloc_push_result <= 1'b0;
              alloc_then_return <= 1'b0;
              state_d = S_ALLOC_HDR;
            end

            // CLOSUREREC f, v, offsets: f closures in one block (see
            // alloc_nfuncs); pc is at the offset table.
            CLOSUREREC: begin
              alloc_wosize <= 3 * imm - 1 + nvars;
              alloc_tag <= TAG_CLOSURE;
              alloc_prefix <= 3 * imm - 1;
              alloc_nfuncs <= imm;
              alloc_table <= pc;
              alloc_use_accu <= nvars != 0;
              alloc_push_result <= 1'b1;
              alloc_then_return <= 1'b0;
              state_d = S_ALLOC_HDR;
            end

            // OFFSETCLOSURE n: accu = env + n words -- a sibling in a CLOSUREREC block
            OFFSETCLOSURE0:  accu_d = env;
            OFFSETCLOSURE3:  accu_d = env + 12;
            OFFSETCLOSUREM3: accu_d = env - 12;
            OFFSETCLOSURE:   accu_d = env + (Sext32(imm) << 2);   // a sibling before this closure has a negative offset

            PUSHOFFSETCLOSURE0: begin
              logic [31:0] old_sp;
              old_sp = sp;
              sp_d = sp - 1;
              stack_write(old_sp-1, accu);
              accu_d = env;
            end

            PUSHOFFSETCLOSURE3: begin
              logic [31:0] old_sp;
              old_sp = sp;
              sp_d = sp - 1;
              stack_write(old_sp-1, accu);
              accu_d = env + 12;
            end

            PUSHOFFSETCLOSUREM3: begin
              logic [31:0] old_sp;
              old_sp = sp;
              sp_d = sp - 1;
              stack_write(old_sp-1, accu);
              accu_d = env - 12;
            end

            PUSHGETGLOBAL:
            if (!rd_phase) begin
              globals_read_a(imm);
              hold_for_read();
            end else begin
              logic [31:0] old_sp;
              old_sp = sp;
              sp_d = sp - 1;
              stack_write(old_sp - 1, accu);  // push accu, then load the global
              accu_d = gm_rd_a;
            end

            // accu = Field(global[imm], imm2); the PUSH form pushes accu first
            GETGLOBALFIELD, PUSHGETGLOBALFIELD:
            if (!rd_phase) begin
              globals_read_a(imm);
              hold_for_read();
            end else begin
              if (opcode == PUSHGETGLOBALFIELD) begin
                stack_write(sp - 1, accu);
                sp_d = sp - 1;
              end
              temp_heap_addr <= Heap_index_of_ptr(gm_rd_a) + 1 + imm2;
              state_d = S_HEAP_READ;
              next_state_after_mem <= S_GETFIELD_DONE;
            end


            CHECK_SIGNALS: begin
            end

            default: begin
              `ifndef SYNTHESIS
              $display(
                  "almost complete, unhandled ops go to trap instead of silently wrong behavior.");
              `endif
              trap_valid <= 1'b1;
              trap_prim  <= 8'hFF;
              trap_arg0  <= Val_int(opcode);
              state_d      = S_TRAP_WAIT;
            end
          endcase
        end





        // ---- GC: roots, then Cheney scan of to-space ----
        S_GC_START: begin
          ver_seen <= 1'b0;
          if (DEBUG_TRACE) begin begin if (DEBUG_LETTERS) begin putc_valid <= 1'b1; putc_char <= "G"; end dbg_gc_active <= 1'b1; end end
          to_lo_d = (from_lo == heap_lo) ? heap_lo + gc_semi : heap_lo;
          gc_free_d = (from_lo == heap_lo) ? heap_lo + gc_semi : heap_lo;
          gc_scan_d = (from_lo == heap_lo) ? heap_lo + gc_semi : heap_lo;
          gc_phase_d = GC_ACCU;
          gc_i_d = {1'b0, sp};
          gc_infix_off <= 0;
          state_d = S_GC_ROOT;
        end

        S_GC_ROOT:
        case (gc_phase)
          GC_ACCU, GC_ENV: begin
            gc_val <= (gc_phase == GC_ACCU) ? accu : env;
            gc_return_to_scan <= 1'b0;
            if (gc_points_to_from((gc_phase == GC_ACCU) ? accu : env)) state_d = S_GC_FWD;
            else gc_phase_d = gc_phase + 1;
          end
          GC_STACK:  // the live stack: sp up to (not including) the top slot
          if (gc_i >= (1 << STACK_AW) - 1) begin
            gc_i_d = 0;
            gc_phase_d = GC_GLOBALS;
          end else if (!rd_phase) begin
            stack_read_a(gc_i[STACK_AW-1:0]);
            hold_for_read();
          end else begin
            gc_val <= st_rd_a;
            gc_return_to_scan <= 1'b0;
            if (gc_points_to_from(st_rd_a)) state_d = S_GC_FWD;
            else gc_i_d = gc_i + 1;
          end
          GC_GLOBALS:
          if (gc_i >= (1 << GLOBALS_AW)) gc_phase_d = GC_SCAN;
          else if (!rd_phase) begin
            globals_read_a(gc_i[GLOBALS_AW-1:0]);
            hold_for_read();
          end else begin
            gc_val <= gm_rd_a;
            gc_return_to_scan <= 1'b0;
            if (gc_points_to_from(gm_rd_a)) state_d = S_GC_FWD;
            else gc_i_d = gc_i + 1;
          end
          default: state_d = S_GC_SCAN;
        endcase

        S_GC_ROOT_WB: begin  // store the forwarded root
          if (DEBUG_TRACE && !gc_new[0] && (gc_new[HEAP_AW+1:2] < to_lo || gc_new[HEAP_AW+1:2] > gc_free)) begin
            begin if (DEBUG_LETTERS) begin putc_valid <= 1'b1; putc_char <= "P"; end dbg_err <= 1'b1; end            // a root forwarded to somewhere other than to-space
          end
          gc_infix_off <= 0;
          case (gc_phase)
            GC_ACCU: accu_d = gc_new;
            GC_ENV: env_d = gc_new;
            GC_STACK: stack_write(gc_i[STACK_AW-1:0], gc_new);
            default: globals_write(gc_i[GLOBALS_AW-1:0], gc_new);
          endcase
          if (gc_phase == GC_ACCU || gc_phase == GC_ENV) gc_phase_d = gc_phase + 1;
          else gc_i_d = gc_i + 1;
          state_d = S_GC_ROOT;
        end

        // Forward gc_val: its new address in gc_new, copying the block to
        // gc_free unless an earlier copy left a forwarding header.
        S_GC_FWD:
        if (!rd_phase) begin
          heap_read_a(gc_val[HEAP_AW+1:2]);      // header
          heap_read_b(gc_val[HEAP_AW+1:2] + 1);  // field 0: the forward pointer, if copied
          hold_for_read();
        end else if (hm_rd_a[VALUEW-1]) begin
          // an empty block copied before: its header is its new address (see S_GC_MARK)
          gc_new <= {1'b0, hm_rd_a[VALUEW-2:0]};
          state_d  = gc_return_to_scan ? S_GC_SCAN_WB : S_GC_ROOT_WB;
        end else if (hm_rd_a[7:0] == INFIX_TAG) begin
          // inside a CLOSUREREC block: forward the block, keep the offset
          gc_val <= gc_val - {hm_rd_a[31:16], 2'b00};
          gc_infix_off <= gc_infix_off + hm_rd_a[31:16];
        end else if (hm_rd_a[15:8] == GC_FORWARDED) begin
          if (DEBUG_TRACE && (hm_rd_b[HEAP_AW+1:2] < to_lo || hm_rd_b[HEAP_AW+1:2] >= gc_free)) begin
            begin if (DEBUG_LETTERS) begin putc_valid <= 1'b1; putc_char <= "F"; end dbg_err <= 1'b1; end            // a forwarding pointer that does not point into to-space
          end
          gc_new <= hm_rd_b + {gc_infix_off, 2'b00};
          state_d = gc_return_to_scan ? S_GC_SCAN_WB : S_GC_ROOT_WB;
        end else begin
          heap_write(gc_free, hm_rd_a);
          gc_obj <= gc_val[HEAP_AW+1:2];
          gc_hdr <= hm_rd_a;
          gc_size <= hm_rd_a[31:16];
          gc_new <= Ptr_of_heap_index(gc_free) + {gc_infix_off, 2'b00};
          gc_new_idx <= gc_free;
          gc_rd <= 0;
          gc_wr <= 0;
          gc_copy_valid <= 1'b0;
          state_d = S_GC_COPY;
        end

        // One word per cycle: port B reads from-space field gc_rd while port
        // A writes the field read the cycle before.
        S_GC_COPY: begin
          if (gc_copy_valid) begin
            heap_write(gc_new_idx + 1 + gc_wr, hm_rd_b);
            gc_wr <= gc_wr + 1;
          end
          if (gc_rd < gc_size) begin
            heap_read_b(gc_obj + 1 + gc_rd);
            gc_rd <= gc_rd + 1;
            gc_copy_valid <= 1'b1;
          end else gc_copy_valid <= 1'b0;
          if (gc_wr + gc_copy_valid == gc_size && gc_rd == gc_size) begin
            gc_mark_second <= 1'b0;
            if (DEBUG_TRACE) begin chk_f <= 0; state_d = S_GC_VERIFY; end
            else state_d = S_GC_MARK;
          end
        end

        // Leave a forwarding header (and pointer in field 0) in from-space.
        S_GC_MARK:
        if (!gc_mark_second) begin
          if (gc_size == 0) begin
            // no field 0 for a forward pointer: it replaces the header, with the top bit, which no header has, set.  (Copied
            // again for every reference, empty blocks could outgrow to-space, and one block became several.)
            heap_write(gc_obj, {1'b1, {(VALUEW-3-HEAP_AW){1'b0}}, gc_new_idx[HEAP_AW-1:0], 2'b00});
            gc_free_d = gc_free + 1;
            state_d = gc_return_to_scan ? S_GC_SCAN_WB : S_GC_ROOT_WB;
          end else begin
            heap_write(gc_obj, {gc_hdr[31:16], GC_FORWARDED, gc_hdr[7:0]});
            gc_mark_second <= 1'b1;
          end
        end else begin
          heap_write(gc_obj + 1, Ptr_of_heap_index(gc_new_idx));  // the block's new address
          gc_free_d = gc_free + 1 + gc_size;
          state_d = gc_return_to_scan ? S_GC_SCAN_WB : S_GC_ROOT_WB;
        end

        // Cheney scan: every block copied to to-space has its fields forwarded.
        S_GC_SCAN:
        if (gc_scan == gc_free) begin
          if (DEBUG_TRACE) begin chk_ph <= 0; chk_idx <= to_lo; chk_f <= 0; chk_seen <= 0; state_d = S_GC_CHECK; end
          else state_d = S_GC_DONE;
        end
        else if (!rd_phase) begin
          heap_read_a(gc_scan);
          hold_for_read();
        end else if (hm_rd_a[7:0] >= NO_SCAN_TAG || hm_rd_a[31:16] == 0) begin
          gc_scan_d = gc_scan + 1 + hm_rd_a[31:16];
        end else begin
          gc_scan_size_d = hm_rd_a[31:16];
          gc_j_d = 0;
          state_d = S_GC_SCAN_FIELD;
        end

        S_GC_SCAN_FIELD:
        if (gc_j == gc_scan_size) begin
          gc_scan_d = gc_scan + 1 + gc_scan_size;
          state_d = S_GC_SCAN;
        end else if (!rd_phase) begin
          heap_read_a(gc_scan + 1 + gc_j);
          hold_for_read();
        end else if (gc_points_to_from(hm_rd_a)) begin
          gc_val <= hm_rd_a;
          gc_return_to_scan <= 1'b1;
          state_d = S_GC_FWD;
        end else gc_j_d = gc_j + 1;

        S_GC_SCAN_WB: begin
          if (DEBUG_TRACE && !gc_new[0] && (gc_new[HEAP_AW+1:2] < to_lo || gc_new[HEAP_AW+1:2] > gc_free)) begin
            begin if (DEBUG_LETTERS) begin putc_valid <= 1'b1; putc_char <= "Q"; end dbg_err <= 1'b1; end            // a field forwarded to somewhere other than to-space
          end
          gc_infix_off <= 0;
          heap_write(gc_scan + 1 + gc_j, gc_new);
          gc_j_d = gc_j + 1;
          state_d = S_GC_SCAN_FIELD;
        end

        // After the copy, before the spaces swap: no root and no field of a live block may still point into the old
        // space.  One letter, once per kind per collection, for the first that does: a accu, e env, h a heap
        // field, s a stack word, g a global.  (The simulator's gc_check_to_space, in a form that synthesizes.)
        // The copy just made, word for word against its original (both still in place): the header and the fields
        S_GC_VERIFY:
        if (chk_f > gc_size) begin gc_mark_second <= 1'b0; state_d = S_GC_MARK; end
        else if (!rd_phase) begin
          heap_read_a(gc_new_idx + HEAP_AW'(chk_f));
          heap_read_b(gc_obj + HEAP_AW'(chk_f));
          hold_for_read();
        end else begin
          if (hm_rd_a != hm_rd_b && !ver_seen) begin begin if (DEBUG_LETTERS) begin putc_valid <= 1'b1; putc_char <= "X"; end dbg_err <= 1'b1; end ver_seen <= 1'b1; end
          chk_f <= chk_f + 1;
        end

        S_GC_CHECK:
        case (chk_ph)
          3'd0: begin
            if (gc_points_to_from(accu) && !chk_seen[0]) begin begin if (DEBUG_LETTERS) begin putc_valid <= 1'b1; putc_char <= "a"; end dbg_err <= 1'b1; end chk_seen[0] <= 1'b1; end
            chk_ph <= 3'd1;
          end
          3'd1: begin
            if (gc_points_to_from(env) && !chk_seen[1]) begin begin if (DEBUG_LETTERS) begin putc_valid <= 1'b1; putc_char <= "e"; end dbg_err <= 1'b1; end chk_seen[1] <= 1'b1; end
            chk_ph <= 3'd2;
          end
          3'd2:
          if (chk_idx >= gc_free) begin chk_ph <= 3'd3; chk_i <= {1'b0, sp}; end
          else if (!rd_phase) begin heap_read_a(chk_idx[HEAP_AW-1:0] + HEAP_AW'(chk_f)); hold_for_read(); end
          else if (chk_f == 0) begin
            chk_size <= hm_rd_a[31:16];
            if (hm_rd_a[7:0] >= NO_SCAN_TAG || hm_rd_a[31:16] == 0) chk_idx <= chk_idx + 1 + hm_rd_a[31:16];
            else chk_f <= 1;
          end else begin
            if (gc_points_to_from(hm_rd_a) && !chk_seen[2]) begin begin if (DEBUG_LETTERS) begin putc_valid <= 1'b1; putc_char <= "h"; end dbg_err <= 1'b1; end chk_seen[2] <= 1'b1; end
            if (chk_f == chk_size) begin chk_idx <= chk_idx + 1 + chk_size; chk_f <= 0; end
            else chk_f <= chk_f + 1;
          end
          3'd3:
          if (chk_i >= (1 << STACK_AW) - 1) begin chk_ph <= 3'd4; chk_i <= 0; end
          else if (!rd_phase) begin stack_read_a(chk_i[STACK_AW-1:0]); hold_for_read(); end
          else begin
            if (gc_points_to_from(st_rd_a) && !chk_seen[3]) begin begin if (DEBUG_LETTERS) begin putc_valid <= 1'b1; putc_char <= "s"; end dbg_err <= 1'b1; end chk_seen[3] <= 1'b1; end
            chk_i <= chk_i + 1;
          end
          3'd4:
          if (chk_i >= (1 << GLOBALS_AW)) chk_ph <= 3'd5;
          else if (!rd_phase) begin globals_read_a(chk_i[GLOBALS_AW-1:0]); hold_for_read(); end
          else begin
            if (gc_points_to_from(gm_rd_a) && !chk_seen[4]) begin putc_valid <= 1'b1; putc_char <= "g"; chk_seen[4] <= 1'b1; end
            chk_i <= chk_i + 1;
          end
          default: state_d = S_GC_DONE;
        endcase

        S_GC_DONE: begin
          if (DEBUG_TRACE) begin begin if (DEBUG_LETTERS) begin putc_valid <= 1'b1; putc_char <= "D"; end dbg_gc_active <= 1'b0; dbg_gc_beat <= ~dbg_gc_beat; end end
`ifndef SYNTHESIS
          gc_check_to_space();
`endif
          from_lo_d = to_lo;
          hp_d = gc_free;
          hp_limit_d = to_lo + gc_semi;
          gc_count <= gc_count + 1;
          if (gc_free + gc_need > to_lo + gc_semi) begin
            `ifndef SYNTHESIS
            $display("GC: out of memory (%0d words live, %0d needed, semi-space %0d)",
                     gc_free - to_lo, gc_need, gc_semi);
            `endif
            state_d = S_OUT_OF_MEMORY;
          end else state_d = S_EXEC;  // run the allocating instruction again
        end

        // caml_obj_dup: a new block with the source's header and fields,
        // copied one field per two cycles (read, then write, both on port A).
        S_DUP_HDR:
        if (!rd_phase) begin
          heap_read_a(temp_heap_addr);
          hold_for_read();
        end else if ({1'b0, hp} + hm_rd_a[31:16] + 1 > hp_limit) begin
          gc_need <= hm_rd_a[31:16] + 1;  // collect, then C_CALL1 runs again
          state_d = S_GC_START;
        end else begin
          heap_write(hp, hm_rd_a);  // same size and tag
          alloc_base <= hp;
          alloc_wosize <= hm_rd_a[31:16];
          alloc_i <= 0;
          state_d = S_DUP_FIELD;
        end

        S_DUP_FIELD:
        if (alloc_i == alloc_wosize) begin
          hp_d = alloc_base + 1 + alloc_wosize;
          accu_d = Ptr_of_heap_index(alloc_base);
          state_d = S_DONE;
        end else if (!rd_phase) begin
          heap_read_a(temp_heap_addr + 1 + alloc_i);
          hold_for_read();
        end else begin
          heap_write(alloc_base + 1 + alloc_i, hm_rd_a);
          alloc_i <= alloc_i + 1;
        end

        // RESTART: env is a GRAB closure {code, closinfo, env', args...}:
        // push the args, env = env', extra_args += their count.
        S_RESTART_HDR:
        if (!rd_phase) begin
          heap_read_a(temp_heap_addr);
          hold_for_read();
        end else begin
          restart_n <= hm_rd_a[31:16] - 3;
          sp_d = sp - (hm_rd_a[31:16] - 3);
          alloc_i <= 0;
          state_d = S_RESTART_ARG;
        end

        S_RESTART_ARG:
        if (alloc_i == restart_n) state_d = S_RESTART_ENV;
        else if (!rd_phase) begin
          heap_read_a(Heap_index_of_ptr(env) + 1 + 3 + alloc_i);
          hold_for_read();
        end else begin
          stack_write(sp + alloc_i, hm_rd_a);
          alloc_i <= alloc_i + 1;
        end

        S_RESTART_ENV:
        if (!rd_phase) begin
          heap_read_a(Heap_index_of_ptr(env) + 1 + 2);
          hold_for_read();
        end else begin
          env_d = hm_rd_a;
          extra_args_d = extra_args + restart_n;
          state_d = S_DONE;
        end

        S_SWITCH_TAG:
        if (!rd_phase) begin
          heap_read_a(temp_heap_addr);
          hold_for_read();
        end else begin
          temp_index <= imm[15:0] + hm_rd_a[7:0];
          pc_d = pc + imm[15:0] + hm_rd_a[7:0];
          state_d = S_SWITCH_JUMP;
        end

        S_SWITCH_JUMP:  // code_rdata is the table entry at pc
        if (!code_valid) ;  // wait for the fetch unit
        else begin
          pc_d = pc - temp_index + $signed(code_rdata);
          state_d = S_DONE;
        end

        S_VECTLENGTH_CALC: begin  // temp_heap_val holds the block's header
          accu_d  = Val_long(Wosize_hd(temp_heap_val));
          state_d = S_DONE;
        end

        S_ALLOC_HDR: begin
          heap_write(hp, Make_header(alloc_wosize, alloc_tag));
          alloc_base <= hp;
          alloc_i <= 0;
          alloc_fn_i <= 0;
          alloc_phase <= 1;  // field 0 is function 0's code
          alloc_push_i <= 0;
          state_d = S_ALLOC_FIELD;
        end

        S_ALLOC_FIELD: begin
          logic [15:0] item;         // index into [accu,] sp[0], sp[1], ...
          logic [15:0] stack_item;   // index into sp[0], sp[1], ...
          logic field_is_accu, field_from_stack;
          logic [VALUEW-1:0] prefix_field;
          logic rec_code_field;      // a CLOSUREREC code pointer: read from the table first
          item = alloc_i - alloc_prefix;
          field_is_accu = alloc_i >= alloc_prefix && alloc_use_accu && item == 0;
          field_from_stack = alloc_i >= alloc_prefix && !field_is_accu;
          stack_item = alloc_use_accu ? item - 1 : item;
          if (alloc_nfuncs != 0)
            case (alloc_phase)
              2'd0: prefix_field = Make_header(3 * alloc_fn_i, INFIX_TAG);
              2'd1: prefix_field = Make_codeptr($signed(alloc_table) + $signed(code_rdata));
              default: prefix_field = ((3 * (alloc_nfuncs - alloc_fn_i) - 1) << 1) | 1;  // closinfo
            endcase
          else
            prefix_field = (alloc_i == 0) ? Make_codeptr(alloc_code) : (alloc_i == 1) ? CLOSINFO : env;
          rec_code_field = alloc_nfuncs != 0 && alloc_i < alloc_prefix && alloc_phase == 1;
          if (alloc_i == alloc_wosize) state_d = S_ALLOC_DONE;
          else if (field_from_stack && !rd_phase) begin
            stack_read_a(sp + stack_item);
            hold_for_read();
          end else if (rec_code_field && (!rd_phase || !code_valid)) begin
            pc_d = alloc_table + alloc_fn_i;  // the offset, once the fetch unit has it
            hold_for_read();
          end else begin
            heap_write(alloc_base + 1 + alloc_i,
                       (alloc_i < alloc_prefix) ? prefix_field : field_is_accu ? accu : st_rd_a);
            alloc_i <= alloc_i + 1;
            alloc_phase <= (alloc_phase == 2) ? 2'd0 : alloc_phase + 1;
            if (alloc_phase == 2) alloc_fn_i <= alloc_fn_i + 1;
          end
        end

        S_ALLOC_DONE: begin
          logic [STACK_AW-1:0] sp_after;  // the stacked fields popped
          sp_after = sp + (alloc_wosize - alloc_prefix - alloc_use_accu);
          hp_d = alloc_base + 1 + alloc_wosize;
          accu_d = Ptr_of_heap_index(alloc_base);
          sp_d = sp_after;
          if (alloc_nfuncs != 0) pc_d = alloc_table + alloc_nfuncs;  // past the offset table
          if (alloc_push_result) state_d = S_ALLOC_PUSH;
          else if (alloc_then_return) begin  // GRAB: return the closure through the frame
            imm <= 0;
            op_cycle_count <= 0;
            state_d = S_RETURN_READ_FRAME;
          end else state_d = S_DONE;
        end

        // CLOSUREREC pushes the block, then each further function's infix
        // pointer (block + 3i words), one stack write a cycle.
        S_ALLOC_PUSH:
        if (alloc_push_i == alloc_nfuncs) state_d = S_DONE;
        else begin
          stack_write(sp - 1, Ptr_of_heap_index(alloc_base + 3 * alloc_push_i));
          sp_d = sp - 1;
          alloc_push_i <= alloc_push_i + 1;
        end

        S_MUL_MUL: begin
          mul_p <= mul_a * mul_b;
          state_d = S_MUL_DONE;
        end

        S_MUL_DONE: begin
          accu_d  = Val_int(mul_p[VALUEW-2:0]);
          state_d = S_DONE;
        end

        S_DIV_ITER: begin
          logic [32:0] trial;  // {remainder, next dividend bit} - divisor
          logic divisor_fits, divide_by_zero;
          logic [31:0] quotient, remainder;
          trial = {div_rem, div_quo[31]} - {1'b0, div_dsr};
          divisor_fits = !trial[32];
          if (div_bits_left != 0) begin
            div_rem       <= divisor_fits ? trial[31:0] : {div_rem[30:0], div_quo[31]};
            div_quo       <= {div_quo[30:0], divisor_fits};
            div_bits_left <= div_bits_left - 1;
          end else begin
            // x / 0 and x mod 0 give 0, as the combinational operators did in simulation
            divide_by_zero = (div_dsr == 0);
            quotient = div_quo_negative ? -div_quo : div_quo;
            remainder = div_rem_negative ? -div_rem : div_rem;
            accu_d  = Val_int(divide_by_zero ? 32'd0 : div_want_mod ? remainder : quotient);
            state_d = S_DONE;
          end
        end

        S_STRLEN_HDR:
        if (!rd_phase) begin
          heap_read_a(temp_heap_addr);
          hold_for_read();
        end else begin
          str_words <= hm_rd_a[31:16];
          temp_heap_addr <= temp_heap_addr + hm_rd_a[31:16];  // the last word
          state_d = S_STRLEN_LAST;
        end

        S_STRLEN_LAST:
        if (!rd_phase) begin
          heap_read_a(temp_heap_addr);
          hold_for_read();
        end else begin
          // length = 4 * wosize - 1 - padding, the padding in the last byte
          accu_d  = Val_int({str_words, 2'b00} - 1 - hm_rd_a[31:24]);
          state_d = S_DONE;
        end

        // A byte store: read the word, write it back with one byte replaced.
        S_BYTESET_RMW:
        if (!rd_phase) begin
          heap_read_a(temp_heap_addr);
          hold_for_read();
        end else begin
          logic [VALUEW-1:0] word;
          word = hm_rd_a;
          word[8*str_byte+:8] = byte_value;
          heap_write(temp_heap_addr, word);
          state_d = S_DONE;
        end

        // caml_create_bytes: the header is written; now the zero fields, the
        // last carrying the padding count in its top byte, as OCaml's strings.
        S_CREATE_BYTES:
        if (alloc_i == alloc_wosize) begin
          hp_d = alloc_base + 1 + alloc_wosize;
          accu_d = Ptr_of_heap_index(alloc_base);
          state_d = S_DONE;
        end else begin
          heap_write(alloc_base + 1 + alloc_i,
                     (alloc_i == alloc_wosize - 1) ? {8'(4 * alloc_wosize - 1 - temp_index), 24'd0} : '0);
          alloc_i <= alloc_i + 1;
        end

        // caml_make_vect: the header is written; now the fields, each the initial value
        S_MAKEVECT:
        if (alloc_i == alloc_wosize) begin
          hp_d = alloc_base + 1 + alloc_wosize;
          accu_d = Ptr_of_heap_index(alloc_base);
          state_d = S_DONE;
        end else begin
          heap_write(alloc_base + 1 + alloc_i, vec_init);
          alloc_i <= alloc_i + 1;
        end

        // caml_string_equal: both headers, then word by word (equal lengths
        // pad alike, so whole words compare), reading both on ports A and B.
        S_STREQ_HDR:
        if (!rd_phase) begin
          heap_read_a(temp_heap_addr);
          heap_read_b(str2_addr);
          hold_for_read();
        end else if (hm_rd_a[31:16] != hm_rd_b[31:16]) begin
          accu_d = streq_negate ? VAL_TRUE : VAL_FALSE;
          state_d = S_DONE;
        end else begin
          alloc_wosize <= hm_rd_a[31:16];
          alloc_i <= 0;
          state_d = S_STREQ_WORD;
        end

        S_STREQ_WORD:
        if (alloc_i == alloc_wosize) begin
          accu_d = streq_negate ? VAL_FALSE : VAL_TRUE;
          state_d = S_DONE;
        end else if (!rd_phase) begin
          heap_read_a(temp_heap_addr + 1 + alloc_i);
          heap_read_b(str2_addr + 1 + alloc_i);
          hold_for_read();
        end else if (hm_rd_a != hm_rd_b) begin
          accu_d = streq_negate ? VAL_TRUE : VAL_FALSE;
          state_d = S_DONE;
        end else alloc_i <= alloc_i + 1;

        S_STRGET_READ:
        if (!rd_phase) begin
          heap_read_a(temp_heap_addr);
          hold_for_read();
        end else begin
          accu_d  = Val_int(hm_rd_a[8*str_byte+:8]);
          state_d = S_DONE;
        end

        // ---- floating point ------------------------------------------
        // A double lives in a two-word box, so both words come back in one
        // read on the two ports.  The peripheral takes an operand in two
        // halves over the trap port, and gives the answer back the same way.
        // The header of the first operand of a block comparison.  A boxed
        // double goes to the floating-point peripheral, which already
        // implements caml_lt_float and its neighbours; anything else keeps
        // the comparison it would have had before, which for two pointers
        // is what it always was.
        S_CMP_TAG:
        if (!rd_phase) begin
          heap_read_a(temp_heap_addr);
          hold_for_read();
        end else if (hm_rd_a[7:0] == DOUBLE_TAG) begin
          sp_d = sp + 1;
          fp_begin(cmp_fp_op, 1'b0, 1'b0, 1'b0, cmp_negate);
        end else begin
          accu_d = (cmp_negate ^ (accu == st_rd_a)) ? VAL_TRUE : VAL_FALSE;
          sp_d    = sp + 1;
          state_d = S_DONE;
        end

        S_FP_READ_A:
        if (!rd_phase) begin
          heap_read_a(Heap_index_of_ptr(accu) + 1);
          heap_read_b(Heap_index_of_ptr(accu) + 2);
          hold_for_read();
        end else begin
          fp_lo <= hm_rd_a;
          fp_hi <= hm_rd_b;
          state_d = S_FP_SEND_A;
        end

        S_FP_READ_B:
        if (!rd_phase) begin
          heap_read_a(Heap_index_of_ptr(st_rd_a) + 1);
          heap_read_b(Heap_index_of_ptr(st_rd_a) + 2);
          hold_for_read();
        end else begin
          fp_lo <= hm_rd_a;
          fp_hi <= hm_rd_b;
          state_d = S_FP_SEND_B;
        end

        S_FP_SEND_A:
        if (!trap_valid) begin
          trap_valid <= 1'b1;
          trap_prim  <= TRAP_FP_A;
          // caml_float_of_int hands over an int, not a box; the sign fills
          // the upper half so the peripheral sees the whole number.
          trap_arg0  <= fp_from_int ? Int_val(accu) : fp_lo;
          // Int_val is an arithmetic shift, so its sign is accu's own; a
          // bit-select of a function call is also more than yosys will read.
          trap_arg1  <= fp_from_int ? {VALUEW{accu[VALUEW-1]}} : fp_hi;
        end else if (trap_ready) begin
          trap_valid <= 1'b0;
          state_d      = fp_unary ? S_FP_EXEC : S_FP_READ_B;
        end

        S_FP_SEND_B:
        if (!trap_valid) begin
          trap_valid <= 1'b1;
          trap_prim  <= TRAP_FP_B;
          trap_arg0  <= fp_lo;
          trap_arg1  <= fp_hi;
        end else if (trap_ready) begin
          trap_valid <= 1'b0;
          state_d      = S_FP_EXEC;
        end

        S_FP_EXEC:
        if (!trap_valid) begin
          trap_valid <= 1'b1;
          trap_prim  <= TRAP_FP_EXEC;
          trap_arg0  <= {{(VALUEW-4){1'b0}}, fp_op};
          trap_arg1  <= '0;
        end else if (trap_ready) begin
          trap_valid <= 1'b0;
          if (fp_boxes) begin
            fp_lo <= trap_result;
            state_d = S_FP_HI;
          end else if (fp_op == FP_TO_INT) begin
            accu_d  = Val_int(trap_result);
            state_d = S_DONE;
          end else begin
            // a comparison: the peripheral answers with the bit, and
            // caml_neq_float is caml_eq_float the other way about
            accu_d  = (trap_result[0] ^ fp_negate) ? VAL_TRUE : VAL_FALSE;
            state_d = S_DONE;
          end
        end

        S_FP_HI:
        if (!trap_valid) begin
          trap_valid <= 1'b1;
          trap_prim  <= TRAP_FP_HI;
          trap_arg0  <= '0;
          trap_arg1  <= '0;
        end else if (trap_ready) begin
          trap_valid <= 1'b0;
          fp_hi      <= trap_result;
          alloc_i    <= 0;
          state_d      = S_FP_BOX;
        end

        // The box: a header saying two words of no-scan data, then the
        // double itself.  Double_tag is above NO_SCAN_TAG, so the collector
        // steps over the contents rather than reading them as pointers.
        S_FP_BOX:
        case (alloc_i)
          16'd0: begin heap_write(hp,     Make_header(2, DOUBLE_TAG)); alloc_i <= 1; end
          16'd1: begin heap_write(hp + 1, fp_lo);                      alloc_i <= 2; end
          16'd2: begin heap_write(hp + 2, fp_hi);                      alloc_i <= 3; end
          default: begin
            accu_d    = Ptr_of_heap_index(hp);
            hp_d      = hp + 3;
            alloc_i <= 0;
            state_d   = S_DONE;
          end
        endcase

        S_IO_WAIT:
        if (trap_ready) begin
          trap_valid <= 1'b0;
          accu_d = (trap_prim == TRAP_IO_READ) ? Val_int(trap_result) : VAL_UNIT;
          state_d = S_DONE;
        end

        S_TRAP_WAIT: begin
`ifndef SYNTHESIS
          $finish;  // an unimplemented opcode: stop the simulation
`endif

          if (trap_ready) begin
            accu_d  = trap_result;
            state_d = S_DONE;
          end
        end















        S_STACK_READ:
        if (!rd_phase) begin
          stack_read_a(temp_stack_addr);
          hold_for_read();
        end else begin
          accu_d  = st_rd_a;
          state_d = next_state_after_mem;
        end

        S_HEAP_READ:
        if (!rd_phase) begin
          heap_read_a(temp_heap_addr);
          hold_for_read();
        end else begin
          temp_heap_val <= hm_rd_a;
          state_d = next_state_after_mem;
        end

        // PUSHTRAP: a four-word trap frame -- the handler's address, the
        // trap stack below it, the environment and the argument count --
        // and trapsp then points at it.  (interp.c's PUSHTRAP.)
        S_PUSHTRAP_WRITE_FRAME: begin
          case (op_cycle_count)
            0: begin
              stack_write(sp - 4, Make_codeptr($signed(pc - 1) + $signed(imm)));
              op_cycle_count <= 1;
            end
            1: begin
              stack_write(sp - 3, {{(VALUEW-STACK_AW-1){1'b0}}, trapsp, 1'b1});  // Val_long(trapsp)
              op_cycle_count <= 2;
            end
            2: begin
              stack_write(sp - 2, env);
              op_cycle_count <= 3;
            end
            3: begin
              stack_write(sp - 1, Val_int(extra_args));
              sp_d     = sp - 4;
              trapsp_d = sp - 4;
              state_d  = S_DONE;
            end
          endcase
        end

        // POPTRAP: the frame goes, and with it the handler.
        S_POPTRAP:
        if (!rd_phase) begin
          stack_read_a(sp + 1);  // the trap stack this frame saved
          hold_for_read();
        end else begin
          trapsp_d = st_rd_a[STACK_AW:1];
          sp_d     = sp + 4;
          state_d  = S_DONE;
        end

        // RAISE: the stack goes back to the innermost trap frame and the
        // handler runs with the exception in accu.  With no frame left the
        // exception is uncaught, and this machine has nowhere to print it:
        // it stops, which is what an uncaught exception does to a program.
        S_RAISE_READ:
        if (!rd_phase) begin
          stack_read_a(trapsp);      // the handler
          stack_read_b(trapsp + 1);  // the trap stack below this frame
          hold_for_read();
        end else begin
          pc_d             = Codeptr_val(st_rd_a);
          trapsp_d         = st_rd_b[STACK_AW:1];
          temp_stack_addr <= trapsp;
          state_d          = S_RAISE_FRAME;
        end

        S_RAISE_FRAME:
        if (!rd_phase) begin
          stack_read_a(temp_stack_addr + 2);  // env
          stack_read_b(temp_stack_addr + 3);  // extra_args
          hold_for_read();
        end else begin
          env_d        = st_rd_a;
          extra_args_d = Int_val(st_rd_b);
          sp_d         = temp_stack_addr + 4;
          state_d      = S_DONE;
        end

        // Division by zero raises Division_by_zero, which the global data
        // holds at the index the runtime's fail.h gives it (5).  The value
        // goes in accu and the raise proceeds as any other.
        S_ZERO_DIVIDE:
        if (!rd_phase) begin
          globals_read_a(ZERO_DIVIDE_EXN[GLOBALS_AW-1:0]);
          hold_for_read();
        end else begin
          accu_d  = gm_rd_a;
          state_d = S_RAISE_ENTER;
        end

        // Too deep to go on: raise Stack_overflow, which unwinds to the
        // innermost handler and in doing so gives the stack back.  A handler
        // installed deep enough to be under the margin itself re-raises here
        // on its first instruction, unwinding further -- trapsp rises each
        // time, so this walks out rather than spinning.
        S_STACK_OVERFLOW:
        if (!rd_phase) begin
          if (DEBUG_TRACE) begin begin if (DEBUG_LETTERS) begin putc_valid <= 1'b1; putc_char <= "S"; end dbg_err <= 1'b1; end end
          globals_read_a(STACK_OVERFLOW_EXN[GLOBALS_AW-1:0]);
          hold_for_read();
        end else begin
          accu_d  = gm_rd_a;
          state_d = S_RAISE_ENTER;
        end

        // Built once, coming out of reset and before the first instruction:
        // the message string, the two-word exception block that carries it,
        // and the globals slot that keeps it reachable.
        S_BOUNDEXN_MSG_HDR: begin
          heap_write(hp, Make_header(BOUND_MSG_WORDS, STRING_TAG));
          temp_heap_addr <= hp;        // the string's header, so its pointer
          alloc_i <= 0;
          state_d = S_BOUNDEXN_MSG;
        end

        S_BOUNDEXN_MSG:
        if (alloc_i == BOUND_MSG_WORDS) begin
          hp_d = hp + 1 + BOUND_MSG_WORDS[HEAP_AW-1:0];
          state_d = S_BOUNDEXN_EXN_HDR;
        end else begin
          heap_write(temp_heap_addr + 1 + HEAP_AW'(alloc_i), bound_msg_word(alloc_i[2:0]));
          alloc_i <= alloc_i + 1;
        end

        S_BOUNDEXN_EXN_HDR: begin
          heap_write(hp, Make_header(2, 0));
          temp_field1 <= Ptr_of_heap_index(hp);
          state_d = S_BOUNDEXN_ID;
        end

        // field 0 is the exception's identity, which the image's globals
        // hold at the index fail.h fixes for Invalid_argument
        S_BOUNDEXN_ID:
        if (!rd_phase) begin
          globals_read_a(INVALID_EXN[GLOBALS_AW-1:0]);
          hold_for_read();
        end else begin
          heap_write(Heap_index_of_ptr(temp_field1) + 1, gm_rd_a);
          state_d = S_BOUNDEXN_MSG_FIELD;
        end

        S_BOUNDEXN_MSG_FIELD: begin
          heap_write(Heap_index_of_ptr(temp_field1) + 2, Ptr_of_heap_index(temp_heap_addr));
          hp_d = hp + 3;
          state_d = S_BOUNDEXN_STORE;
        end

        S_BOUNDEXN_STORE: begin
          globals_write(BOUND_EXN_SLOT[GLOBALS_AW-1:0], temp_field1);
          state_d = S_FETCH;
        end

        // An index outside its array or string: raise the exception built at
        // reset, and unwind as any other raise does.
        S_BOUND_ERROR:
        if (!rd_phase) begin
          globals_read_a(BOUND_EXN_SLOT[GLOBALS_AW-1:0]);
          hold_for_read();
        end else begin
          accu_d  = gm_rd_a;
          state_d = S_RAISE_ENTER;
        end

        // caml_array_get/set: the block's header is in temp_heap_val, so the
        // index is checked against its size before the field is touched.
        // The compare is unsigned, so a negative index -- which Int_val
        // leaves as a very large one -- fails the same test.
        S_ARRBOUND_GET:
        if (temp_index >= Wosize_hd(temp_heap_val)) state_d = S_BOUND_ERROR;
        else begin
          temp_heap_addr <= temp_heap_addr + 1 + temp_index[HEAP_AW-1:0];
          state_d = S_HEAP_READ;
          next_state_after_mem <= S_GETFIELD_DONE;
        end

        S_ARRBOUND_SET:
        if (temp_index >= Wosize_hd(temp_heap_val)) state_d = S_BOUND_ERROR;
        else state_d = S_SETVECTITEM_WRITE;

        // A string or bytes index needs the length, not the word count: the
        // header gives the words and the last byte the padding, as
        // caml_ml_string_length computes it.
        S_STRBOUND_HDR:
        if (!rd_phase) begin
          heap_read_a(Heap_index_of_ptr(temp_base_ptr));
          hold_for_read();
        end else begin
          str_words <= hm_rd_a[31:16];
          temp_heap_addr <= Heap_index_of_ptr(temp_base_ptr) + hm_rd_a[31:16];
          state_d = S_STRBOUND_LAST;
        end

        S_STRBOUND_LAST:
        if (!rd_phase) begin
          heap_read_a(temp_heap_addr);
          hold_for_read();
        end else if (temp_index >= ({str_words, 2'b00} - 1 - hm_rd_a[31:24]))
          state_d = S_BOUND_ERROR;
        else begin
          temp_heap_addr <= Heap_index_of_ptr(temp_base_ptr) + 1 + temp_index[HEAP_AW+1:2];
          str_byte       <= temp_index[1:0];
          state_d          = bound_next;
        end

        // The collection freed too little to carry on.  This used to raise
        // trap 0xF1 and wait for the machine around it to answer, but
        // nothing ever did -- ethmin_vm_core answers the I/O and
        // floating-point traps and no others -- so the VM stopped there for
        // good, which is what a program that outgrew the heap looked like
        // from outside.  Raise Out_of_memory instead: it takes no
        // allocation, it unwinds to the innermost handler, and dropping
        // everything between is what lets the next collection succeed.
        S_OUT_OF_MEMORY:
        if (!rd_phase) begin
          if (DEBUG_TRACE) begin begin if (DEBUG_LETTERS) begin putc_valid <= 1'b1; putc_char <= "O"; end dbg_err <= 1'b1; end end
          globals_read_a(OUT_OF_MEMORY_EXN[GLOBALS_AW-1:0]);
          hold_for_read();
        end else begin
          accu_d  = gm_rd_a;
          state_d = S_RAISE_ENTER;
        end

        S_RAISE_ENTER: begin
          if (trapsp == {STACK_AW{1'b1}}) begin
            uncaught_exn <= 1'b1;   // no handler left: stop, as STOP does
            if (DEBUG_TRACE) begin begin if (DEBUG_LETTERS) begin putc_valid <= 1'b1; putc_char <= "H"; end dbg_err <= 1'b1; end end
            state_d        = S_DONE;
          end else begin
            sp_d    = trapsp;
            state_d = S_RAISE_READ;
          end
        end

        S_GLOBALS_READ:
        if (!rd_phase) begin
          globals_read_a(temp_globals_addr);
          hold_for_read();
        end else begin
          accu_d  = gm_rd_a;
          state_d = next_state_after_mem;
        end





        S_PUSHACC_WRITE: begin

          stack_write(sp-1, accu);
          sp_d = sp - 1;
          state_d = S_PUSHACC_READ;
        end

        S_PUSHACC_READ:
        if (!rd_phase) begin
          stack_read_a(temp_stack_addr);
          hold_for_read();
        end else begin
          accu_d  = st_rd_a;
          state_d = S_DONE;
        end





        S_ENVACC_DONE: begin
          accu_d  = temp_heap_val;
          state_d = S_DONE;
        end

        S_GETFIELD_DONE: begin
          accu_d  = temp_heap_val;
          state_d = S_DONE;
        end







        S_APPTERM1_WRITE: begin
          stack_write(sp, temp_arg1);
          temp_heap_addr <= Heap_index_of_ptr(accu) + 1;
          state_d = S_HEAP_READ;
          next_state_after_mem <= S_APPTERM1_SETPC;
        end

        S_APPTERM1_SETPC: begin
          pc_d = Codeptr_val(temp_heap_val);
          env_d = accu;
          state_d = S_DONE;
        end





        S_APPTERM2_READ_ARGS:
        if (!rd_phase) begin
          stack_read_a(sp + op_cycle_count);  // sp, sp+1
          hold_for_read();
        end else begin
          case (op_cycle_count)
            0: begin
              temp_arg1 <= st_rd_a;
              op_cycle_count <= 1;
            end
            1: begin
              temp_arg2 <= st_rd_a;
              sp_d = sp + imm - 2;
              op_cycle_count <= 0;
              state_d = S_APPTERM2_WRITE_ARGS;
            end
          endcase
        end

        S_APPTERM2_WRITE_ARGS: begin
          case (op_cycle_count)
            0: begin
              stack_write(sp, temp_arg1);
              op_cycle_count <= 1;
            end
            1: begin
              stack_write(sp+1, temp_arg2);
              extra_args_d = extra_args + 1;
              temp_heap_addr <= Heap_index_of_ptr(accu) + 1;
              state_d = S_HEAP_READ;
              next_state_after_mem <= S_APPTERM2_SETPC;
            end
          endcase
        end

        S_APPTERM2_SETPC: begin
          pc_d = Codeptr_val(temp_heap_val);
          env_d = accu;
          state_d = S_DONE;
        end





        S_APPTERM3_READ_ARGS:
        if (!rd_phase) begin
          stack_read_a(sp + op_cycle_count);  // sp, sp+1, sp+2
          hold_for_read();
        end else begin
          case (op_cycle_count)
            0: begin
              temp_arg1 <= st_rd_a;
              op_cycle_count <= 1;
            end
            1: begin
              temp_arg2 <= st_rd_a;
              op_cycle_count <= 2;
            end
            2: begin
              temp_arg3 <= st_rd_a;
              sp_d = sp + imm - 3;
              op_cycle_count <= 0;
              state_d = S_APPTERM3_WRITE_ARGS;
            end
          endcase
        end

        S_APPTERM3_WRITE_ARGS: begin
          case (op_cycle_count)
            0: begin
              stack_write(sp, temp_arg1);  // sp is already sp + imm - 3
              op_cycle_count <= 1;
            end
            1: begin
              stack_write(sp + 1, temp_arg2);
              op_cycle_count <= 2;
            end
            2: begin
              stack_write(sp + 2, temp_arg3);
              extra_args_d = extra_args + 2;
              temp_heap_addr <= Heap_index_of_ptr(accu) + 1;
              state_d = S_HEAP_READ;
              next_state_after_mem <= S_APPTERM3_SETPC;
            end
          endcase
        end

        S_APPTERM_COPY:
        if (!rd_phase) begin
          stack_read_a(sp + op_cycle_count);
          hold_for_read();
        end else begin
          stack_write(sp + imm2 - imm + op_cycle_count, st_rd_a);
          if (op_cycle_count == 0) begin
            sp_d = sp + imm2 - imm;
            extra_args_d = extra_args + imm - 1;
            temp_heap_addr <= Heap_index_of_ptr(accu) + 1;
            state_d = S_HEAP_READ;
            next_state_after_mem <= S_APPTERM3_SETPC;  // pc = Code_val(accu), env = accu
          end else op_cycle_count <= op_cycle_count - 1;
        end

        S_APPTERM3_SETPC: begin
          pc_d = Codeptr_val(temp_heap_val);
          env_d = accu;
          state_d = S_DONE;
        end





        S_APPLY1_WRITE_FRAME: begin
          case (op_cycle_count)
            0: begin
              stack_write(sp-2, Make_codeptr(pc));
              op_cycle_count  <= 1;
            end
            1: begin
              stack_write(sp-1, env);
              op_cycle_count  <= 2;
            end
            2: begin
              stack_write(sp-0, Val_int(extra_args));
              sp_d = sp - 3;
              extra_args_d = 0;
              temp_heap_addr <= Heap_index_of_ptr(accu) + 1;
              state_d = S_HEAP_READ;
              next_state_after_mem <= S_APPLY1_SETPC;
            end
          endcase
        end

        S_APPLY1_SETPC: begin
          pc_d = Codeptr_val(temp_heap_val);
          env_d = accu;
          state_d = S_DONE;
        end





        S_APPLY2_WRITE_FRAME: begin  // arg 1 already at old sp-3
          case (op_cycle_count)
            0: begin
              stack_write(sp - 2, temp_arg2);
              op_cycle_count <= 1;
            end
            1: begin
              stack_write(sp - 1, Make_codeptr(pc));
              op_cycle_count <= 2;
            end
            2: begin
              stack_write(sp, env);
              op_cycle_count <= 3;
            end
            3: begin
              stack_write(sp + 1, Val_int(extra_args));
              sp_d = sp - 3;
              extra_args_d = 1;
              temp_heap_addr <= Heap_index_of_ptr(accu) + 1;
              state_d = S_HEAP_READ;
              next_state_after_mem <= S_APPLY2_SETPC;
            end
          endcase
        end

        S_APPLY2_SETPC: begin
          pc_d = Codeptr_val(temp_heap_val);
          env_d = accu;
          state_d = S_DONE;
        end





        S_APPLY3_WRITE_FRAME: begin  // arg 1 already at old sp-3
          case (op_cycle_count)
            0:
            if (!rd_phase) begin
              stack_read_a(sp + 2);  // arg 3
              hold_for_read();
            end else begin
              stack_write(sp - 2, temp_arg2);
              temp_arg3 <= st_rd_a;
              op_cycle_count <= 1;
            end
            1: begin
              stack_write(sp - 1, temp_arg3);
              op_cycle_count <= 2;
            end
            2: begin
              stack_write(sp, Make_codeptr(pc));
              op_cycle_count <= 3;
            end
            3: begin
              stack_write(sp + 1, env);
              op_cycle_count <= 4;
            end
            4: begin
              stack_write(sp + 2, Val_int(extra_args));
              sp_d = sp - 3;
              extra_args_d = 2;
              temp_heap_addr <= Heap_index_of_ptr(accu) + 1;
              state_d = S_HEAP_READ;
              next_state_after_mem <= S_APPLY3_SETPC;
            end
          endcase
        end

        S_APPLY3_SETPC: begin
          pc_d = Codeptr_val(temp_heap_val);
          env_d = accu;
          state_d = S_DONE;
        end





        S_RETURN_READ_FRAME:
        if (!rd_phase) begin
          stack_read_a(sp + imm + op_cycle_count);  // pc, env, extra_args
          hold_for_read();
        end else begin
          case (op_cycle_count)
            0: begin
              temp_return_pc <= st_rd_a;
              op_cycle_count <= 1;
            end
            1: begin
              temp_return_env <= st_rd_a;
              op_cycle_count  <= 2;
            end
            2: begin
              temp_extra_args <= Int_val(st_rd_a);
              sp_d = sp + imm + 3;
              state_d = S_RETURN_RESTORE;
            end
          endcase
        end

        S_RETURN_RESTORE: begin
          pc_d = Codeptr_val(temp_return_pc);
          env_d = temp_return_env;
          extra_args_d = temp_extra_args;
          state_d = S_DONE;
        end






        S_PUSH_RETADDR_WRITE_FRAME: begin
          case (op_cycle_count)
            0: begin
              stack_write(sp-3, Make_codeptr($signed(pc - 1) + $signed(imm)));
              op_cycle_count  <= 1;
            end
            1: begin
              stack_write(sp-2, env);
              op_cycle_count  <= 2;
            end
            2: begin
              stack_write(sp-1, Val_int(extra_args));
              sp_d = sp - 3;
              state_d = S_DONE;
            end
          endcase
        end


        S_GETVECTITEM_DONE: begin  // not entered: GETVECTITEM goes through S_ARRBOUND_GET
          accu_d  = temp_heap_val;  // Array element now in accu
          state_d = S_DONE;
        end

        S_SETVECTITEM_WRITE: begin
          // Write to array[index + 1] (skip header)
          heap_write(Heap_index_of_ptr(temp_base_ptr)+temp_index+1, temp_value);
          sp_d = sp + 2;  // Pop index and value
          accu_d = VAL_UNIT;
          state_d = S_DONE;
        end


        S_DONE: begin
          `ifndef SYNTHESIS
          $display("  instruction done, acc=0x%08x, pc=%d", accu, pc);
          `endif
          `ifndef SYNTHESIS  // debug peeks; not part of the two-port datapath
          $display("  stack[sp+0]=0x%08x", stack_mem[sp+0]);
          $display("  stack[sp+1]=0x%08x", stack_mem[sp+1]);
          $display("  stack[sp+2]=0x%08x", stack_mem[sp+2]);
          $display("  stack[sp+3]=0x%08x", stack_mem[sp+3]);
          $display("  stack[sp+4]=0x%08x", stack_mem[sp+4]);
          $display("  heap[hp-1]=0x%08x", heap_mem[hp-1]);
          $display("  heap[hp-2]=0x%08x", heap_mem[hp-2]);
          $display("  heap[hp-3]=0x%08x", heap_mem[hp-3]);
          $display("  heap[hp-4]=0x%08x", heap_mem[hp-4]);
          `endif
`ifndef SYNTHESIS
          if (accu == 32'h00000043) begin
            $display("[TRACK] accu=0x43 set by %s at PC=%d", opcode.name(), pc);
          end
`endif
          state_d = S_FETCH;
        end

        default: begin
          `ifndef SYNTHESIS
          $display("Invalid state %d", state);
          `endif
`ifndef SYNTHESIS
          $finish;
`endif
        end
      endcase
    end

    // ---- The memory ports: the only accesses to the three memories. ----
    if (st_we_a) stack_mem[st_addr_a] <= mem_pack(st_wd_a)`MEM_UPSET;
    if (st_re_a) st_ra_q <= stack_mem[st_addr_a];
    if (st_re_b) st_rb_q <= stack_mem[st_addr_b];
    if (hm_we_a) heap_mem[hm_addr_a] <= mem_pack(hm_wd_a)`MEM_UPSET;
    if (hm_re_a) hm_ra_q <= heap_mem[hm_addr_a];
    if (hm_re_b) hm_rb_q <= heap_mem[hm_addr_b];
    if (gm_we_a) globals_mem[gm_addr_a] <= mem_pack(gm_wd_a)`MEM_UPSET;
    if (gm_re_a) gm_ra_q <= globals_mem[gm_addr_a];
    if (gm_re_b) gm_rb_q <= globals_mem[gm_addr_b];

    // tos follows stack port A's reads of stack[sp], a cycle later.
    st_a_was_tos <= st_re_a && (st_addr_a == sp);
    if (st_a_was_tos) tos_q <= st_rd_a;

    // ---- The protected registers: their only assignments.  One that is beyond repair stays as it is, for all to see. ----
    if (reset || !ecc_bad) begin
      pc_q <= pc_d;
      accu_q <= accu_d;
      env_q <= env_d;
      extra_args_q <= extra_args_d;
      sp_q <= sp_d;
      trapsp_q <= trapsp_d;
      hp_q <= hp_d;
      state_q <= state_d;
      oo_id_q <= oo_id_d;
      heap_lo_q <= heap_lo_d;
      gc_semi_q <= gc_semi_d;
      from_lo_q <= from_lo_d;
      to_lo_q <= to_lo_d;
      hp_limit_q <= hp_limit_d;
      gc_free_q <= gc_free_d;
      gc_scan_q <= gc_scan_d;
      gc_scan_size_q <= gc_scan_size_d;
      gc_i_q <= gc_i_d;
      gc_j_q <= gc_j_d;
      gc_phase_q <= gc_phase_d;
      if (PROTECT) begin
        pc_c <= ecc_bits(36'(pc_d));
        accu_c <= ecc_bits(36'(accu_d));
        env_c <= ecc_bits(36'(env_d));
        extra_args_c <= ecc_bits(36'(extra_args_d));
        sp_c <= ecc_bits(36'(sp_d));
        trapsp_c <= ecc_bits(36'(trapsp_d));
        hp_c <= ecc_bits(36'(hp_d));
        state_c <= ecc_bits(36'(state_d));
        oo_id_c <= ecc_bits(36'(oo_id_d));
        heap_lo_c <= ecc_bits(36'(heap_lo_d));
        gc_semi_c <= ecc_bits(36'(gc_semi_d));
        from_lo_c <= ecc_bits(36'(from_lo_d));
        to_lo_c <= ecc_bits(36'(to_lo_d));
        hp_limit_c <= ecc_bits(36'(hp_limit_d));
        gc_free_c <= ecc_bits(36'(gc_free_d));
        gc_scan_c <= ecc_bits(36'(gc_scan_d));
        gc_scan_size_c <= ecc_bits(36'(gc_scan_size_d));
        gc_i_c <= ecc_bits(36'(gc_i_d));
        gc_j_c <= ecc_bits(36'(gc_j_d));
        gc_phase_c <= ecc_bits(36'(gc_phase_d));
      end
    end
`ifdef VM_UPSET
    unique case (upset_reg)
      5'd0: begin pc_q <= pc_d ^ upset_q[PCW-1:0]; pc_c <= (PROTECT ? ecc_bits(36'(pc_d)) : '0) ^ upset_c; end
      5'd1: begin accu_q <= accu_d ^ upset_q[VALUEW-1:0]; accu_c <= (PROTECT ? ecc_bits(36'(accu_d)) : '0) ^ upset_c; end
      5'd2: begin env_q <= env_d ^ upset_q[VALUEW-1:0]; env_c <= (PROTECT ? ecc_bits(36'(env_d)) : '0) ^ upset_c; end
      5'd3: begin extra_args_q <= extra_args_d ^ upset_q[8-1:0]; extra_args_c <= (PROTECT ? ecc_bits(36'(extra_args_d)) : '0) ^ upset_c; end
      5'd4: begin sp_q <= sp_d ^ upset_q[STACK_AW-1:0]; sp_c <= (PROTECT ? ecc_bits(36'(sp_d)) : '0) ^ upset_c; end
      5'd5: begin trapsp_q <= trapsp_d ^ upset_q[STACK_AW-1:0]; trapsp_c <= (PROTECT ? ecc_bits(36'(trapsp_d)) : '0) ^ upset_c; end
      5'd6: begin hp_q <= hp_d ^ upset_q[HEAP_AW-1:0]; hp_c <= (PROTECT ? ecc_bits(36'(hp_d)) : '0) ^ upset_c; end
      5'd7: begin state_q <= state_d ^ upset_q[7-1:0]; state_c <= (PROTECT ? ecc_bits(36'(state_d)) : '0) ^ upset_c; end
      5'd8: begin oo_id_q <= oo_id_d ^ upset_q[VALUEW-1:0]; oo_id_c <= (PROTECT ? ecc_bits(36'(oo_id_d)) : '0) ^ upset_c; end
      5'd9: begin heap_lo_q <= heap_lo_d ^ upset_q[HEAP_AW+1-1:0]; heap_lo_c <= (PROTECT ? ecc_bits(36'(heap_lo_d)) : '0) ^ upset_c; end
      5'd10: begin gc_semi_q <= gc_semi_d ^ upset_q[HEAP_AW+1-1:0]; gc_semi_c <= (PROTECT ? ecc_bits(36'(gc_semi_d)) : '0) ^ upset_c; end
      5'd11: begin from_lo_q <= from_lo_d ^ upset_q[HEAP_AW+1-1:0]; from_lo_c <= (PROTECT ? ecc_bits(36'(from_lo_d)) : '0) ^ upset_c; end
      5'd12: begin to_lo_q <= to_lo_d ^ upset_q[HEAP_AW+1-1:0]; to_lo_c <= (PROTECT ? ecc_bits(36'(to_lo_d)) : '0) ^ upset_c; end
      5'd13: begin hp_limit_q <= hp_limit_d ^ upset_q[HEAP_AW+1-1:0]; hp_limit_c <= (PROTECT ? ecc_bits(36'(hp_limit_d)) : '0) ^ upset_c; end
      5'd14: begin gc_free_q <= gc_free_d ^ upset_q[HEAP_AW+1-1:0]; gc_free_c <= (PROTECT ? ecc_bits(36'(gc_free_d)) : '0) ^ upset_c; end
      5'd15: begin gc_scan_q <= gc_scan_d ^ upset_q[HEAP_AW+1-1:0]; gc_scan_c <= (PROTECT ? ecc_bits(36'(gc_scan_d)) : '0) ^ upset_c; end
      5'd16: begin gc_scan_size_q <= gc_scan_size_d ^ upset_q[16-1:0]; gc_scan_size_c <= (PROTECT ? ecc_bits(36'(gc_scan_size_d)) : '0) ^ upset_c; end
      5'd17: begin gc_i_q <= gc_i_d ^ upset_q[STACK_AW+1-1:0]; gc_i_c <= (PROTECT ? ecc_bits(36'(gc_i_d)) : '0) ^ upset_c; end
      5'd18: begin gc_j_q <= gc_j_d ^ upset_q[16-1:0]; gc_j_c <= (PROTECT ? ecc_bits(36'(gc_j_d)) : '0) ^ upset_c; end
      5'd19: begin gc_phase_q <= gc_phase_d ^ upset_q[3-1:0]; gc_phase_c <= (PROTECT ? ecc_bits(36'(gc_phase_d)) : '0) ^ upset_c; end
      default: ;
    endcase
`endif
    ecc_dead <= !reset && ecc_stopped;
  end

endmodule

