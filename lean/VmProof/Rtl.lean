import VmProof.Spec
/-
What the hardware DOES: ocaml4142_vm_rtl.sv, transcribed by hand for the specification's instructions, one
`cycle` per clock edge.  Register and state names follow the RTL.  The fetch unit in front of it
(block RAM with a one-word prefetch) is the one in ethmin_vm_core.v and main_rtl.cpp.
`cosim` checks this file against the real RTL, cycle by cycle.
-/
namespace Vm

abbrev W := BitVec 36                                  -- VALUEW

inductive St
  | FETCH | DECIDE_IMM | FETCH_IMM | EXEC | DONE | MUL_MUL | MUL_DONE | DIV_ITER
  | STACK_READ | HEAP_READ | GLOBALS_READ | PUSHACC_WRITE | PUSHACC_READ | ENVACC_DONE | GETFIELD_DONE
  | PUSH_RETADDR_WRITE_FRAME | APPLY1_WRITE_FRAME | APPLY2_WRITE_FRAME | APPLY3_WRITE_FRAME
  | APPLY1_SETPC | APPLY2_SETPC | APPLY3_SETPC
  | APPTERM1_WRITE | APPTERM2_READ_ARGS | APPTERM2_WRITE_ARGS | APPTERM3_READ_ARGS | APPTERM3_WRITE_ARGS
  | APPTERM_COPY | APPTERM1_SETPC | APPTERM2_SETPC | APPTERM3_SETPC
  | RETURN_READ_FRAME | RETURN_RESTORE | RESTART_HDR | RESTART_ARG | RESTART_ENV
  | ALLOC_HDR | ALLOC_FIELD | ALLOC_DONE | ALLOC_PUSH | SWITCH_TAG | SWITCH_JUMP | CMP_TAG
  | GC_START | GC_ROOT | GC_ROOT_WB | GC_FWD | GC_COPY | GC_MARK | GC_SCAN | GC_SCAN_FIELD | GC_SCAN_WB | GC_DONE
  | GC_VERIFY | GC_CHECK                              -- self-checks: DEBUG_TRACE, on by default
  | PUSHTRAP_WRITE_FRAME | POPTRAP | RAISE_ENTER | RAISE_READ | RAISE_FRAME
  | VECTLENGTH_CALC | ARRBOUND_GET | ARRBOUND_SET | SETVECTITEM_WRITE | MAKEVECT
  | STRLEN_HDR | STRLEN_LAST | STRBOUND_HDR | STRBOUND_LAST | STRGET_READ | STREQ_HDR | STREQ_WORD | BYTESET_RMW | CREATE_BYTES
  | UNCAUGHT                                           -- S_DONE with uncaught_exn: the machine halts
  | ZERO_DIVIDE | STACK_OVERFLOW | BOUND_ERROR | OUT_OF_MEMORY
  | OUTSIDE                                            -- a path that is not modelled
  deriving DecidableEq, Repr

/-- The collector's registers. -/
structure Gc where
  heap_lo : BitVec 19             -- the dynamic heap starts here; below it are the image's constants
  semi : BitVec 19                -- the size of each half
  from_lo : BitVec 19             -- the half in use
  to_lo : BitVec 19
  free : BitVec 19
  scan : BitVec 19
  obj : BitVec 19
  new_idx : BitVec 19
  val : W
  new : W
  hdr : W
  size : BitVec 16
  rd : BitVec 16
  wr : BitVec 16
  j : BitVec 16
  scan_size : BitVec 16
  copy_valid : Bool
  mark_second : Bool
  i : BitVec 16
  need : BitVec 32
  phase : BitVec 3
  return_to_scan : Bool
  infix_off : BitVec 16
  hm_rd_b : W
  chk_ph : BitVec 3
  chk_idx : BitVec 19
  chk_f : BitVec 17
  chk_size : BitVec 16
  chk_i : BitVec 16

structure Rtl where
  state : St
  pc : BitVec 24
  opcode : Op
  imm : BitVec 32
  imm2 : BitVec 32
  nvars : BitVec 32
  offset : BitVec 32
  accu : W
  env : W
  extra_args : BitVec 8
  trapsp : BitVec 15
  sp : BitVec 15
  hp : BitVec 18
  hp_limit : BitVec 19
  stack_mem : BitVec 15 → W
  heap_mem : BitVec 18 → W
  globals_mem : BitVec 13 → W
  st_rd_a : W
  st_rd_b : W
  hm_rd_a : W
  gm_rd_a : W
  rd_phase : Bool
  mul_a : W
  mul_b : W
  mul_p : BitVec 72
  div_quo : BitVec 32
  div_rem : BitVec 32
  div_dsr : BitVec 32
  div_bits_left : BitVec 6
  div_quo_negative : Bool
  div_rem_negative : Bool
  div_want_mod : Bool
  temp_stack_addr : BitVec 15
  temp_heap_addr : BitVec 18
  temp_globals_addr : BitVec 13
  next_state_after_mem : St
  temp_heap_val : W
  temp_arg1 : W
  temp_arg2 : W
  temp_arg3 : W
  temp_return_pc : W
  temp_return_env : W
  temp_extra_args : BitVec 8
  temp_index : W
  temp_base_ptr : W
  temp_value : W
  vec_init : W
  bound_next : St
  str_words : BitVec 16
  str_byte : BitVec 2
  byte_value : BitVec 8
  str2_addr : BitVec 18
  streq_negate : Bool
  cmp_negate : Bool
  op_cycle_count : BitVec 8
  restart_n : BitVec 8
  alloc_wosize : BitVec 32
  alloc_tag : BitVec 32
  alloc_base : BitVec 32
  alloc_i : BitVec 16
  alloc_prefix : BitVec 16
  alloc_nfuncs : BitVec 8
  alloc_table : BitVec 24
  alloc_fn_i : BitVec 8
  alloc_phase : BitVec 2
  alloc_push_i : BitVec 8
  alloc_use_accu : Bool
  alloc_code : BitVec 24
  alloc_push_result : Bool
  alloc_then_return : Bool
  gc : Gc

/-- `Val_int`: the argument is a 32-bit SystemVerilog `integer`. -/
def Val_int (n : BitVec 32) : W := ((n <<< 1) ||| 1#32).setWidth 36
/-- `Int_val`: `$signed(v[31:0]) >>> 1`. -/
def Int_val (v : W) : BitVec 32 := (v.setWidth 32).sshiftRight 1

def VAL_FALSE : W := Val_int 0
def VAL_TRUE : W := Val_int 1
def ite' (b : Bool) : W := if b then VAL_TRUE else VAL_FALSE

/-- `Make_codeptr`: bit 31 marks a code address. -/
def Make_codeptr (p : BitVec 24) : W := (1#36 <<< 31) ||| (p.setWidth 36 <<< 2)
def Codeptr_val (v : W) : BitVec 24 := v.extractLsb' 2 24
def Ptr_of_heap_index (i : BitVec 18) : W := i.setWidth 36 <<< 2
def Heap_index_of_ptr (v : W) : BitVec 18 := v.extractLsb' 2 18
def Make_header (size tag : BitVec 32) : W := (size.setWidth 16 ++ 0#8 ++ tag.setWidth 8 : BitVec 32).setWidth 36
def hdr_size (h : W) : BitVec 16 := h.extractLsb' 16 16
def hdr_tag (h : W) : BitVec 8 := h.extractLsb' 0 8
def Sext32 (v : BitVec 32) : W := v.signExtend 36

def has_imm8 : Op → Bool
  | .branch | .branchif | .branchifnot | .constint | .pushconstint | .offsetint
  | .acc none | .pushacc none | .pop | .assign | .envacc none | .pushenvacc none | .getfield none | .setfield none
  | .offsetclosure none | .pushoffsetclosure none | .getglobal | .pushgetglobal | .setglobal
  | .push_retaddr | .apply | .appterm1 | .appterm2 | .appterm3 | .return | .grab
  | .makeblock1 | .makeblock2 | .makeblock3 | .atom | .pushatom | .switch | .pushtrap | .ccall1 | .ccall2 | .ccall3 => true
  | _ => false
def has_imm16 : Op → Bool
  | .brcmp _ | .appterm | .closure | .closurerec | .getglobalfield | .pushgetglobalfield | .makeblock => true
  | _ => false

/-- S_DECIDE_IMM: where the first of two operands goes. -/
def set_first (op : Op) (w : BitVec 32) (r : Rtl) : Rtl :=
  match op with
  | .closure => { r with nvars := w }
  | .makeblock => { r with alloc_wosize := w }
  | _ => { r with imm := w }
/-- S_FETCH_IMM: where the last (or only) operand goes. -/
def set_last (op : Op) (w : BitVec 32) (r : Rtl) : Rtl :=
  match op with
  | .closurerec => { r with nvars := w }
  | .closure => { r with offset := w }
  | .makeblock => { r with alloc_tag := w }
  | .brcmp _ | .branch | .branchif | .branchifnot => { r with offset := w }
  | .appterm | .getglobalfield | .pushgetglobalfield => { r with imm2 := w }
  | _ => { r with imm := w }

def write {w : Nat} {α : Type} (m : BitVec w → α) (a : BitVec w) (d : α) : BitVec w → α := fun x => if x = a then d else m x

def neg_if (b : Bool) (x : BitVec 32) : BitVec 32 := if b then -x else x

/-- The one-cycle arms: accu's new value from accu and the popped word. -/
def alu (b : Bin) (accu tos : W) : W :=
  match b with
  | .add => Val_int (Int_val accu + Int_val tos)
  | .sub => Val_int (Int_val accu - Int_val tos)
  | .and => Val_int (Int_val accu &&& Int_val tos)
  | .or  => Val_int (Int_val accu ||| Int_val tos)
  | .xor => Val_int (Int_val accu ^^^ Int_val tos)
  | .lsl => Val_int (Int_val accu <<< (Int_val tos).toNat)
  | .lsr => ((accu.setWidth 32 >>> (Int_val tos).toNat) ||| 1#32).setWidth 36
  | .asr => Val_int ((Int_val accu).sshiftRight (Int_val tos).toNat)
  | _ => accu

/-- LSRINT as it was before 25 December 2026. -/
def lsr_before_fix (accu tos : W) : W := Val_int ((Int_val accu).sshiftRight (Int_val tos).toNat)

def cmp (c : Cmp) (accu tos : W) : Bool :=
  match c with
  | .eq => accu == tos
  | .neq => accu != tos
  | .lt => (Int_val accu).slt (Int_val tos)
  | .le => (Int_val accu).sle (Int_val tos)
  | .gt => (Int_val tos).slt (Int_val accu)
  | .ge => (Int_val tos).sle (Int_val accu)

def brcmp (c : BrCmp) (imm : BitVec 32) (accu : W) : Bool :=
  match c with
  | .eq => accu.getLsbD 0 && imm == Int_val accu
  | .neq => !accu.getLsbD 0 || imm != Int_val accu
  | .lt => imm.slt (Int_val accu)
  | .le => imm.sle (Int_val accu)
  | .gt => (Int_val accu).slt imm
  | .ge => (Int_val accu).sle imm
  | .ult => imm.ult (Int_val accu)
  | .uge => (Int_val accu).ule imm

/-- The combinational `alloc_need`: words the instruction will allocate, header included. -/
def alloc_need (r : Rtl) : BitVec 32 :=
  match r.opcode with
  | .makeblock1 => 2 | .makeblock2 => 3 | .makeblock3 => 4
  | .makeblock => r.alloc_wosize + 1
  | .atom0 | .atom | .pushatom0 | .pushatom => 1
  | .closure => 3 + r.nvars
  | .closurerec => 3 * r.imm + r.nvars
  | .grab => if r.extra_args.setWidth 32 < r.imm then 5 + r.extra_args.setWidth 32 else 0
  | .ccall1 => if r.imm = 82 then if 262139#32 < Int_val r.accu then 0 else (Int_val r.accu >>> 2) + 2 else 0
  | .ccall2 => if r.imm = 241 then if 65535#32 < Int_val r.accu then 0 else Int_val r.accu + 1 else 0
  | _ => 0

/-- S_EXEC. -/
def exec_body (r : Rtl) : Rtl :=
  let d := { r with state := .DONE, rd_phase := false }
  let request := { r with st_rd_a := r.stack_mem r.sp, rd_phase := true }   -- stack_read_a(sp); hold_for_read
  let jump := r.pc + r.offset.setWidth 24 - 1
  match r.opcode with
  | .bin b =>
    if !r.rd_phase then request
    else match b with
      | .mul => { d with mul_a := (Int_val r.accu).signExtend 36, mul_b := (Int_val r.st_rd_a).signExtend 36,
                         sp := r.sp + 1, state := .MUL_MUL }
      | .div | .mod =>
        if Int_val r.st_rd_a = 0 then { d with sp := r.sp + 1, state := .ZERO_DIVIDE }
        else
          let x := Int_val r.accu
          let y := Int_val r.st_rd_a
          { d with sp := r.sp + 1, state := .DIV_ITER,                       -- div_start
                   div_quo := neg_if x.msb x, div_dsr := neg_if y.msb y, div_rem := 0, div_bits_left := 32,
                   div_quo_negative := x.msb ^^ y.msb, div_rem_negative := x.msb, div_want_mod := b = .mod }
      | b => { d with accu := alu b r.accu r.st_rd_a, sp := r.sp + 1 }
  | .cmp c =>
    if !r.rd_phase then request
    else
      let immediate := r.accu.getLsbD 0 || r.st_rd_a.getLsbD 0
      let block_compare := match c with | .gt | .ge => false | _ => true     -- these two have no float case
      if block_compare && !immediate then
        match c with
        | .eq => { d with cmp_negate := false, temp_heap_addr := Heap_index_of_ptr r.accu, state := .CMP_TAG }
        | .neq => { d with cmp_negate := true, temp_heap_addr := Heap_index_of_ptr r.accu, state := .CMP_TAG }
        | _ => { d with state := .OUTSIDE }                                  -- the order of two boxed floats
      else { d with accu := ite' (cmp c r.accu r.st_rd_a), sp := r.sp + 1 }
  | .neg => { d with accu := Val_int (-(Int_val r.accu)) }
  | .boolnot => { d with accu := ite' (r.accu == VAL_FALSE) }
  | .isint => { d with accu := ite' (r.accu.getLsbD 0) }
  | .offsetint => { d with accu := Val_int (Int_val r.accu + r.imm) }
  | .const k => { d with accu := Val_int (k.setWidth 32) }
  | .constint => { d with accu := Val_int r.imm }
  | .pushconst k => { d with sp := r.sp - 1, stack_mem := write r.stack_mem (r.sp - 1) r.accu, accu := Val_int (k.setWidth 32) }
  | .pushconstint => { d with sp := r.sp - 1, stack_mem := write r.stack_mem (r.sp - 1) r.accu, accu := Val_int r.imm }
  | .branch => { d with pc := jump }
  | .branchif => { d with pc := if r.accu != VAL_FALSE then jump else r.pc }
  | .branchifnot => { d with pc := if r.accu == VAL_FALSE then jump else r.pc }
  | .brcmp c => { d with pc := if brcmp c r.imm r.accu then jump else r.pc }
  | .acc k => { d with temp_stack_addr := r.sp + (k.getD r.imm).setWidth 15, next_state_after_mem := .DONE, state := .STACK_READ }
  | .push => { d with sp := r.sp - 1, stack_mem := write r.stack_mem (r.sp - 1) r.accu }
  | .pushacc k => { d with temp_stack_addr := r.sp + (k.getD r.imm).setWidth 15 - 1, state := .PUSHACC_WRITE }
  | .pop => { d with sp := r.sp + r.imm.setWidth 15 }
  | .assign => { d with stack_mem := write r.stack_mem (r.sp + r.imm.setWidth 15) r.accu, accu := Val_int 0 }
  | .envacc k => { d with temp_heap_addr := Heap_index_of_ptr r.env + 1 + (k.getD r.imm).setWidth 18, state := .HEAP_READ,
                          next_state_after_mem := .ENVACC_DONE }
  | .pushenvacc k => { d with temp_heap_addr := Heap_index_of_ptr r.env + 1 + (k.getD r.imm).setWidth 18, state := .HEAP_READ,
                              next_state_after_mem := .ENVACC_DONE,
                              sp := r.sp - 1, stack_mem := write r.stack_mem (r.sp - 1) r.accu }
  | .getfield k => { d with temp_heap_addr := Heap_index_of_ptr r.accu + 1 + (k.getD r.imm).setWidth 18, state := .HEAP_READ,
                            next_state_after_mem := .GETFIELD_DONE }
  | .setfield k =>
    if !r.rd_phase then request
    else { d with heap_mem := write r.heap_mem (Heap_index_of_ptr r.accu + 1 + (k.getD r.imm).setWidth 18) r.st_rd_a,
                  sp := r.sp + 1, accu := Val_int 0 }
  | .offsetclosure k => { d with accu := r.env + (Sext32 (k.getD r.imm) <<< 2) }
  | .pushoffsetclosure k => { d with accu := r.env + (Sext32 (k.getD r.imm) <<< 2),
                                     sp := r.sp - 1, stack_mem := write r.stack_mem (r.sp - 1) r.accu }
  | .getglobal => { d with temp_globals_addr := r.imm.setWidth 13, next_state_after_mem := .DONE, state := .GLOBALS_READ }
  | .pushgetglobal =>
    if !r.rd_phase then { r with gm_rd_a := r.globals_mem (r.imm.setWidth 13), rd_phase := true }
    else { d with sp := r.sp - 1, stack_mem := write r.stack_mem (r.sp - 1) r.accu, accu := r.gm_rd_a }
  | .setglobal => { d with globals_mem := write r.globals_mem (r.imm.setWidth 13) r.accu, accu := Val_int 0 }
  | .getglobalfield =>
    if !r.rd_phase then { r with gm_rd_a := r.globals_mem (r.imm.setWidth 13), rd_phase := true }
    else { d with temp_heap_addr := Heap_index_of_ptr r.gm_rd_a + 1 + r.imm2.setWidth 18, state := .HEAP_READ,
                  next_state_after_mem := .GETFIELD_DONE }
  | .pushgetglobalfield =>
    if !r.rd_phase then { r with gm_rd_a := r.globals_mem (r.imm.setWidth 13), rd_phase := true }
    else { d with temp_heap_addr := Heap_index_of_ptr r.gm_rd_a + 1 + r.imm2.setWidth 18, state := .HEAP_READ,
                  next_state_after_mem := .GETFIELD_DONE,
                  sp := r.sp - 1, stack_mem := write r.stack_mem (r.sp - 1) r.accu }
  | .push_retaddr => { d with op_cycle_count := 0, state := .PUSH_RETADDR_WRITE_FRAME }
  | .apply => { d with extra_args := (r.imm - 1).setWidth 8, temp_heap_addr := Heap_index_of_ptr r.accu + 1,
                       state := .HEAP_READ, next_state_after_mem := .APPLY1_SETPC }
  | .apply1 =>
    if !r.rd_phase then request
    else { d with stack_mem := write r.stack_mem (r.sp - 3) r.st_rd_a, op_cycle_count := 0, state := .APPLY1_WRITE_FRAME }
  | .apply2 =>
    if !r.rd_phase then { request with st_rd_b := r.stack_mem (r.sp + 1) }
    else { d with stack_mem := write r.stack_mem (r.sp - 3) r.st_rd_a, temp_arg2 := r.st_rd_b, op_cycle_count := 0,
                  state := .APPLY2_WRITE_FRAME }
  | .apply3 =>
    if !r.rd_phase then { request with st_rd_b := r.stack_mem (r.sp + 1) }
    else { d with stack_mem := write r.stack_mem (r.sp - 3) r.st_rd_a, temp_arg2 := r.st_rd_b, op_cycle_count := 0,
                  state := .APPLY3_WRITE_FRAME }
  | .appterm1 =>
    if !r.rd_phase then request
    else { d with temp_arg1 := r.st_rd_a, sp := r.sp + r.imm.setWidth 15 - 1, state := .APPTERM1_WRITE }
  | .appterm2 => { d with temp_stack_addr := r.sp, op_cycle_count := 0, state := .APPTERM2_READ_ARGS }
  | .appterm3 => { d with temp_stack_addr := r.sp, op_cycle_count := 0, state := .APPTERM3_READ_ARGS }
  | .appterm => { d with op_cycle_count := (r.imm - 1).setWidth 8, state := .APPTERM_COPY }
  | .return =>
    if r.extra_args ≠ 0 then
      { d with sp := r.sp + r.imm.setWidth 15, extra_args := r.extra_args - 1,
               temp_heap_addr := Heap_index_of_ptr r.accu + 1, state := .HEAP_READ, next_state_after_mem := .APPLY1_SETPC }
    else { d with op_cycle_count := 0, state := .RETURN_READ_FRAME }
  | .grab =>
    if r.imm ≤ r.extra_args.setWidth 32 then { d with extra_args := (r.extra_args.setWidth 32 - r.imm).setWidth 8 }
    else { d with alloc_wosize := 4 + r.extra_args.setWidth 32, alloc_tag := 247, alloc_prefix := 3, alloc_nfuncs := 0,
                  alloc_use_accu := false, alloc_code := r.pc - 3, alloc_push_result := false, alloc_then_return := true,
                  state := .ALLOC_HDR }
  | .restart => { d with temp_heap_addr := Heap_index_of_ptr r.env, state := .RESTART_HDR }
  | .closure => { d with alloc_wosize := 2 + r.nvars, alloc_tag := 247, alloc_prefix := 2, alloc_code := jump, alloc_nfuncs := 0,
                         alloc_use_accu := r.nvars ≠ 0, alloc_push_result := false, alloc_then_return := false, state := .ALLOC_HDR }
  | .closurerec => { d with alloc_wosize := 3 * r.imm - 1 + r.nvars, alloc_tag := 247, alloc_prefix := (3 * r.imm - 1).setWidth 16,
                            alloc_nfuncs := r.imm.setWidth 8, alloc_table := r.pc, alloc_use_accu := r.nvars ≠ 0,
                            alloc_push_result := true, alloc_then_return := false, state := .ALLOC_HDR }
  | .makeblock => { d with alloc_prefix := 0, alloc_nfuncs := 0, alloc_use_accu := true,
                           alloc_push_result := false, alloc_then_return := false, state := .ALLOC_HDR }
  | .makeblock1 => { d with alloc_wosize := 1, alloc_tag := r.imm, alloc_prefix := 0, alloc_nfuncs := 0, alloc_use_accu := true,
                            alloc_push_result := false, alloc_then_return := false, state := .ALLOC_HDR }
  | .makeblock2 => { d with alloc_wosize := 2, alloc_tag := r.imm, alloc_prefix := 0, alloc_nfuncs := 0, alloc_use_accu := true,
                            alloc_push_result := false, alloc_then_return := false, state := .ALLOC_HDR }
  | .makeblock3 => { d with alloc_wosize := 3, alloc_tag := r.imm, alloc_prefix := 0, alloc_nfuncs := 0, alloc_use_accu := true,
                            alloc_push_result := false, alloc_then_return := false, state := .ALLOC_HDR }
  | .atom0 => { d with alloc_wosize := 0, alloc_tag := 0, alloc_prefix := 0, alloc_nfuncs := 0, alloc_use_accu := false,
                       alloc_push_result := false, alloc_then_return := false, state := .ALLOC_HDR }
  | .atom => { d with alloc_wosize := 0, alloc_tag := r.imm, alloc_prefix := 0, alloc_nfuncs := 0, alloc_use_accu := false,
                      alloc_push_result := false, alloc_then_return := false, state := .ALLOC_HDR }
  | .pushatom0 => { d with alloc_wosize := 0, alloc_tag := 0, alloc_prefix := 0, alloc_nfuncs := 0, alloc_use_accu := false,
                           alloc_push_result := false, alloc_then_return := false, state := .ALLOC_HDR,
                           sp := r.sp - 1, stack_mem := write r.stack_mem (r.sp - 1) r.accu }
  | .pushatom => { d with alloc_wosize := 0, alloc_tag := r.imm, alloc_prefix := 0, alloc_nfuncs := 0, alloc_use_accu := false,
                          alloc_push_result := false, alloc_then_return := false, state := .ALLOC_HDR,
                          sp := r.sp - 1, stack_mem := write r.stack_mem (r.sp - 1) r.accu }
  | .switch =>
    if r.accu.getLsbD 0 then { d with temp_index := (Int_val r.accu).signExtend 36, pc := r.pc + (Int_val r.accu).setWidth 24,
                                      state := .SWITCH_JUMP }
    else { d with temp_heap_addr := Heap_index_of_ptr r.accu, state := .SWITCH_TAG }
  | .check_signals => d
  | .pushtrap => { d with op_cycle_count := 0, state := .PUSHTRAP_WRITE_FRAME }
  | .poptrap => { d with state := .POPTRAP }
  | .raise => { d with state := .RAISE_ENTER }
  | .getbyte =>
    if !r.rd_phase then request
    else { d with temp_base_ptr := r.accu, temp_index := (Int_val r.st_rd_a).signExtend 36, bound_next := .STRGET_READ, sp := r.sp + 1, state := .STRBOUND_HDR }
  | .setbyte =>
    if !r.rd_phase then { request with st_rd_b := r.stack_mem (r.sp + 1) }
    else { d with temp_base_ptr := r.accu, temp_index := (Int_val r.st_rd_a).signExtend 36, byte_value := r.st_rd_b.extractLsb' 1 8,
                  sp := r.sp + 2, accu := Val_int 0, bound_next := .BYTESET_RMW, state := .STRBOUND_HDR }
  | .getvect =>
    if !r.rd_phase then request
    else { d with temp_index := (Int_val r.st_rd_a).signExtend 36, temp_heap_addr := Heap_index_of_ptr r.accu, sp := r.sp + 1, state := .HEAP_READ, next_state_after_mem := .ARRBOUND_GET }
  | .setvect =>
    if !r.rd_phase then { request with st_rd_b := r.stack_mem (r.sp + 1) }
    else { d with temp_index := (Int_val r.st_rd_a).signExtend 36, temp_value := r.st_rd_b, temp_base_ptr := r.accu, temp_heap_addr := Heap_index_of_ptr r.accu,
                  state := .HEAP_READ, next_state_after_mem := .ARRBOUND_SET }
  | .vectlength => { d with temp_heap_addr := Heap_index_of_ptr r.accu, state := .HEAP_READ, next_state_after_mem := .VECTLENGTH_CALC }
  -- the C primitives; the others are not modelled
  | .ccall1 => if r.imm = 278 ∨ r.imm = 247 then { d with temp_heap_addr := Heap_index_of_ptr r.accu, state := .STRLEN_HDR }
    else if r.imm = 82 then
      if 262139#32 < Int_val r.accu then { d with state := .BOUND_ERROR }
      else { d with alloc_base := r.hp.setWidth 32, alloc_wosize := (Int_val r.accu >>> 2) + 1, temp_index := (Int_val r.accu).signExtend 36,
                    heap_mem := write r.heap_mem r.hp (Make_header ((Int_val r.accu >>> 2) + 1) 252), alloc_i := 0, state := .CREATE_BYTES }
    else if r.imm = 356 then d
    else { d with state := .OUTSIDE }
  | .ccall2 =>
    if !r.rd_phase then request
    else
      let d := { d with sp := r.sp + 1 }
      if r.imm = 13 ∨ r.imm = 12 then
        { d with temp_index := (Int_val r.st_rd_a).signExtend 36, temp_heap_addr := Heap_index_of_ptr r.accu, state := .HEAP_READ, next_state_after_mem := .ARRBOUND_GET }
      else if r.imm = 241 then
        if 65535#32 < Int_val r.accu then { d with state := .BOUND_ERROR }
        else if Int_val r.accu = 0 then
          { d with alloc_wosize := 0, alloc_tag := 0, alloc_prefix := 0, alloc_nfuncs := 0, alloc_use_accu := false, alloc_push_result := false, alloc_then_return := false, state := .ALLOC_HDR }
        else { d with vec_init := r.st_rd_a, alloc_base := r.hp.setWidth 32, alloc_wosize := Int_val r.accu, heap_mem := write r.heap_mem r.hp (Make_header (Int_val r.accu) 0),
                      alloc_i := 0, state := .MAKEVECT }
      else if r.imm = 347 ∨ r.imm = 58 then
        { d with temp_base_ptr := r.accu, temp_index := (Int_val r.st_rd_a).signExtend 36, bound_next := .STRGET_READ, state := .STRBOUND_HDR }
      else if r.imm = 346 ∨ r.imm = 355 then
        { d with temp_heap_addr := Heap_index_of_ptr r.accu, str2_addr := Heap_index_of_ptr r.st_rd_a, streq_negate := r.imm == 355, state := .STREQ_HDR }
      else { d with state := .OUTSIDE }
  | .ccall3 =>
    if r.imm = 15 ∨ r.imm = 14 then
      if !r.rd_phase then { request with st_rd_b := r.stack_mem (r.sp + 1) }
      else { d with temp_index := (Int_val r.st_rd_a).signExtend 36, temp_value := r.st_rd_b, temp_base_ptr := r.accu, temp_heap_addr := Heap_index_of_ptr r.accu,
                    state := .HEAP_READ, next_state_after_mem := .ARRBOUND_SET }
    else if r.imm = 68 then
      if !r.rd_phase then { request with st_rd_b := r.stack_mem (r.sp + 1) }
      else { d with temp_base_ptr := r.accu, temp_index := (Int_val r.st_rd_a).signExtend 36, byte_value := r.st_rd_b.extractLsb' 1 8, sp := r.sp + 2, accu := Val_int 0,
                    bound_next := .BYTESET_RMW, state := .STRBOUND_HDR }
    else { d with state := .OUTSIDE }

/-- S_EXEC: an instruction that would not fit in the heap goes to the collector instead. -/
def exec_arm (r : Rtl) : Rtl :=
  if !r.rd_phase && alloc_need r != 0 && (r.hp_limit.setWidth 32).ult (r.hp.setWidth 32 + alloc_need r) then
    { r with gc := { r.gc with need := alloc_need r }, state := .GC_START }
  else exec_body r

/-- One quotient bit of S_DIV_ITER. -/
def div_bit (quo rem dsr : BitVec 32) : BitVec 32 × BitVec 32 :=
  let shifted : BitVec 33 := rem ++ quo.extractLsb' 31 1       -- {div_rem, div_quo[31]}
  let trial := shifted - dsr.setWidth 33
  let fits := !trial.getLsbD 32
  (quo.extractLsb' 0 31 ++ BitVec.ofBool fits,
   if fits then trial.setWidth 32 else shifted.setWidth 32)

/-- S_ALLOC_FIELD: one field of the block being built. -/
def alloc_field (valid : Bool) (rdata : BitVec 32) (r : Rtl) : Rtl :=
  let item := r.alloc_i - r.alloc_prefix
  let field_is_accu := r.alloc_prefix ≤ r.alloc_i && r.alloc_use_accu && item == 0
  let field_from_stack := r.alloc_prefix ≤ r.alloc_i && !field_is_accu
  let stack_item := if r.alloc_use_accu then item - 1 else item
  let prefix_field : W :=
    if r.alloc_nfuncs ≠ 0 then
      if r.alloc_phase = 0 then Make_header (3 * r.alloc_fn_i.setWidth 32) 249
      else if r.alloc_phase = 1 then Make_codeptr (r.alloc_table + rdata.setWidth 24)
      else ((3 * (r.alloc_nfuncs.setWidth 36 - r.alloc_fn_i.setWidth 36) - 1) <<< 1) ||| 1
    else if r.alloc_i = 0 then Make_codeptr r.alloc_code else if r.alloc_i = 1 then 5 else r.env
  let rec_code_field := r.alloc_nfuncs ≠ 0 && r.alloc_i < r.alloc_prefix && r.alloc_phase == 1
  if r.alloc_i.setWidth 32 = r.alloc_wosize then { r with rd_phase := false, state := .ALLOC_DONE }
  else if field_from_stack && !r.rd_phase then
    { r with st_rd_a := r.stack_mem (r.sp + stack_item.setWidth 15), rd_phase := true }
  else if rec_code_field && (!r.rd_phase || !valid) then
    { r with pc := r.alloc_table + r.alloc_fn_i.setWidth 24, rd_phase := true }
  else
    { r with heap_mem := write r.heap_mem (r.alloc_base.setWidth 18 + 1 + r.alloc_i.setWidth 18)
               (if r.alloc_i < r.alloc_prefix then prefix_field else if field_is_accu then r.accu else r.st_rd_a)
             rd_phase := false
             alloc_i := r.alloc_i + 1
             alloc_phase := if r.alloc_phase = 2 then 0 else r.alloc_phase + 1
             alloc_fn_i := if r.alloc_phase = 2 then r.alloc_fn_i + 1 else r.alloc_fn_i }

/-! ### The garbage collector (with gc.patch) -/

/-- `gc_points_to_from`: a pointer into the half being emptied. -/
def points_to_from (g : Gc) (v : W) : Bool :=
  !v.getLsbD 0 && !v.getLsbD 31 && decide (g.from_lo.setWidth 36 ≤ v >>> 2) && decide (v >>> 2 < g.from_lo.setWidth 36 + g.semi.setWidth 36)

/-- `{off, 2'b00}` as a word. -/
def off4 (o : BitVec 16) : W := o.setWidth 36 <<< 2

/-- The collector's states. -/
def gc_edge (r : Rtl) : Rtl :=
  let g := r.gc
  let body := { r with rd_phase := false }
  let forwarded : St := if g.return_to_scan then .GC_SCAN_WB else .GC_ROOT_WB
  match r.state with
  | .GC_START =>
    let lo := if g.from_lo = g.heap_lo then g.heap_lo + g.semi else g.heap_lo
    { body with gc := { g with to_lo := lo, free := lo, scan := lo, phase := 0, i := r.sp.setWidth 16, infix_off := 0 }, state := .GC_ROOT }
  | .GC_ROOT =>
    let root (v : W) (skip : Gc → Gc) : Rtl :=
      if points_to_from g v then { body with gc := { g with val := v, return_to_scan := false }, state := .GC_FWD }
      else { body with gc := skip { g with val := v, return_to_scan := false } }
    if g.phase = 0 then root r.accu fun g => { g with phase := 1 }
    else if g.phase = 1 then root r.env fun g => { g with phase := 2 }
    else if g.phase = 2 then
      if 32767#16 ≤ g.i then { body with gc := { g with i := 0, phase := 3 } }
      else if !r.rd_phase then { r with st_rd_a := r.stack_mem (g.i.setWidth 15), rd_phase := true }
      else root r.st_rd_a fun g => { g with i := g.i + 1 }
    else if g.phase = 3 then
      if 8192#16 ≤ g.i then { body with gc := { g with phase := 4 } }
      else if !r.rd_phase then { r with gm_rd_a := r.globals_mem (g.i.setWidth 13), rd_phase := true }
      else root r.gm_rd_a fun g => { g with i := g.i + 1 }
    else { body with state := .GC_SCAN }
  | .GC_ROOT_WB =>
    let body := { body with state := .GC_ROOT }
    if g.phase = 0 then { body with accu := g.new, gc := { g with infix_off := 0, phase := 1 } }
    else if g.phase = 1 then { body with env := g.new, gc := { g with infix_off := 0, phase := 2 } }
    else if g.phase = 2 then { body with stack_mem := write r.stack_mem (g.i.setWidth 15) g.new, gc := { g with infix_off := 0, i := g.i + 1 } }
    else { body with globals_mem := write r.globals_mem (g.i.setWidth 13) g.new, gc := { g with infix_off := 0, i := g.i + 1 } }
  | .GC_FWD =>
    if !r.rd_phase then
      { r with hm_rd_a := r.heap_mem (Heap_index_of_ptr g.val), gc := { g with hm_rd_b := r.heap_mem (Heap_index_of_ptr g.val + 1) }, rd_phase := true }
    else if r.hm_rd_a.getLsbD 35 then { body with gc := { g with new := (r.hm_rd_a.setWidth 35).setWidth 36 }, state := forwarded }
    else if hdr_tag r.hm_rd_a = 249 then
      { body with gc := { g with val := g.val - off4 (hdr_size r.hm_rd_a), infix_off := g.infix_off + hdr_size r.hm_rd_a } }
    else if r.hm_rd_a.extractLsb' 8 8 = 255#8 then { body with gc := { g with new := g.hm_rd_b + off4 g.infix_off }, state := forwarded }
    else
      { body with heap_mem := write r.heap_mem (g.free.setWidth 18) r.hm_rd_a, state := .GC_COPY
                  gc := { g with obj := (Heap_index_of_ptr g.val).setWidth 19, hdr := r.hm_rd_a, size := hdr_size r.hm_rd_a
                                 new := Ptr_of_heap_index (g.free.setWidth 18) + off4 g.infix_off, new_idx := g.free
                                 rd := 0, wr := 0, copy_valid := false } }
  | .GC_COPY =>
    let wr' := if g.copy_valid then g.wr + 1 else g.wr
    let more := decide (g.rd < g.size)
    { body with
      heap_mem := if g.copy_valid then write r.heap_mem (g.new_idx.setWidth 18 + 1 + g.wr.setWidth 18) g.hm_rd_b else r.heap_mem
      state := if wr' = g.size ∧ g.rd = g.size then .GC_VERIFY else .GC_COPY
      gc := { g with
        chk_f := if wr' = g.size ∧ g.rd = g.size then 0 else g.chk_f
        wr := wr', copy_valid := more, rd := if more then g.rd + 1 else g.rd
        hm_rd_b := if more then r.heap_mem (g.obj.setWidth 18 + 1 + g.rd.setWidth 18) else g.hm_rd_b
        mark_second := if wr' = g.size ∧ g.rd = g.size then false else g.mark_second } }
  | .GC_MARK =>
    if !g.mark_second then
      if g.size = 0 then
        { body with heap_mem := write r.heap_mem (g.obj.setWidth 18) ((1#36 <<< 35) ||| Ptr_of_heap_index (g.new_idx.setWidth 18))
                    gc := { g with free := g.free + 1 }, state := forwarded }
      else { body with heap_mem := write r.heap_mem (g.obj.setWidth 18) ((hdr_size g.hdr ++ 255#8 ++ hdr_tag g.hdr : BitVec 32).setWidth 36)
                       gc := { g with mark_second := true } }
    else { body with heap_mem := write r.heap_mem (g.obj.setWidth 18 + 1) (Ptr_of_heap_index (g.new_idx.setWidth 18))
                     gc := { g with free := g.free + 1 + g.size.setWidth 19 }, state := forwarded }
  | .GC_SCAN =>
    if g.scan = g.free then { body with gc := { g with chk_ph := 0, chk_idx := g.to_lo, chk_f := 0 }, state := .GC_CHECK }
    else if !r.rd_phase then { r with hm_rd_a := r.heap_mem (g.scan.setWidth 18), rd_phase := true }
    else if 251#8 ≤ hdr_tag r.hm_rd_a ∨ hdr_size r.hm_rd_a = 0 then
      { body with gc := { g with scan := g.scan + 1 + (hdr_size r.hm_rd_a).setWidth 19 } }
    else { body with gc := { g with scan_size := hdr_size r.hm_rd_a, j := 0 }, state := .GC_SCAN_FIELD }
  | .GC_SCAN_FIELD =>
    if g.j = g.scan_size then { body with gc := { g with scan := g.scan + 1 + g.scan_size.setWidth 19 }, state := .GC_SCAN }
    else if !r.rd_phase then { r with hm_rd_a := r.heap_mem (g.scan.setWidth 18 + 1 + g.j.setWidth 18), rd_phase := true }
    else if points_to_from g r.hm_rd_a then { body with gc := { g with val := r.hm_rd_a, return_to_scan := true }, state := .GC_FWD }
    else { body with gc := { g with j := g.j + 1 } }
  | .GC_SCAN_WB =>
    { body with heap_mem := write r.heap_mem (g.scan.setWidth 18 + 1 + g.j.setWidth 18) g.new
                gc := { g with infix_off := 0, j := g.j + 1 }, state := .GC_SCAN_FIELD }
  | .GC_VERIFY =>                    -- the copy against the original
    if g.size.setWidth 17 < g.chk_f then { body with gc := { g with mark_second := false }, state := .GC_MARK }
    else if !r.rd_phase then
      { r with hm_rd_a := r.heap_mem (g.new_idx.setWidth 18 + g.chk_f.setWidth 18), rd_phase := true
               gc := { g with hm_rd_b := r.heap_mem (g.obj.setWidth 18 + g.chk_f.setWidth 18) } }
    else { body with gc := { g with chk_f := g.chk_f + 1 } }
  | .GC_CHECK =>                     -- does anything still point into the old half?
    if g.chk_ph = 0 then { body with gc := { g with chk_ph := 1 } }
    else if g.chk_ph = 1 then { body with gc := { g with chk_ph := 2 } }
    else if g.chk_ph = 2 then
      if g.free ≤ g.chk_idx then { body with gc := { g with chk_ph := 3, chk_i := r.sp.setWidth 16 } }
      else if !r.rd_phase then { r with hm_rd_a := r.heap_mem (g.chk_idx.setWidth 18 + g.chk_f.setWidth 18), rd_phase := true }
      else if g.chk_f = 0 then
        { body with gc := if 251#8 ≤ hdr_tag r.hm_rd_a ∨ hdr_size r.hm_rd_a = 0
            then { g with chk_size := hdr_size r.hm_rd_a, chk_idx := g.chk_idx + 1 + (hdr_size r.hm_rd_a).setWidth 19 }
            else { g with chk_size := hdr_size r.hm_rd_a, chk_f := 1 } }
      else
        { body with gc := if g.chk_f = g.chk_size.setWidth 17 then { g with chk_idx := g.chk_idx + 1 + g.chk_size.setWidth 19, chk_f := 0 }
            else { g with chk_f := g.chk_f + 1 } }
    else if g.chk_ph = 3 then
      if 32767#16 ≤ g.chk_i then { body with gc := { g with chk_ph := 4, chk_i := 0 } }
      else if !r.rd_phase then { r with st_rd_a := r.stack_mem (g.chk_i.setWidth 15), rd_phase := true }
      else { body with gc := { g with chk_i := g.chk_i + 1 } }
    else if g.chk_ph = 4 then
      if 8192#16 ≤ g.chk_i then { body with gc := { g with chk_ph := 5 } }
      else if !r.rd_phase then { r with gm_rd_a := r.globals_mem (g.chk_i.setWidth 13), rd_phase := true }
      else { body with gc := { g with chk_i := g.chk_i + 1 } }
    else { body with state := .GC_DONE }
  | .GC_DONE =>
    { body with gc := { g with from_lo := g.to_lo }, hp := g.free.setWidth 18, hp_limit := g.to_lo + g.semi
                state := if g.to_lo.setWidth 32 + g.semi.setWidth 32 < g.free.setWidth 32 + g.need then .OUT_OF_MEMORY else .EXEC }
  | _ => body

/-- The machine's registers after a clock edge.  `valid`, `oob` and `rdata` come from the fetch unit. -/
def vm_edge (valid oob : Bool) (rdata : BitVec 32) (r : Rtl) : Rtl :=
  let c := r.op_cycle_count
  let body := { r with rd_phase := false }                -- rd_phase is cleared unless a read is requested
  let read_stack (a : BitVec 15) := { r with st_rd_a := r.stack_mem a, rd_phase := true }
  let read_heap (a : BitVec 18) := { r with hm_rd_a := r.heap_mem a, rd_phase := true }
  let closure_code (n : St) (r : Rtl) :=                  -- fetch the code address of the closure in accu
    { r with temp_heap_addr := Heap_index_of_ptr r.accu + 1, state := .HEAP_READ, next_state_after_mem := n }
  let put (a : BitVec 15) (d : W) (r : Rtl) := { r with stack_mem := write r.stack_mem a d, op_cycle_count := c + 1 }
  match r.state with
  | .FETCH =>
    if !valid then body
    else if oob then { body with state := .BOUND_ERROR }
    else if r.sp < 256#15 then { body with state := .STACK_OVERFLOW }
    else match decode (rdata.setWidth 8) with
      | some op => { body with opcode := op, imm := 0, nvars := 0, offset := 0, alloc_wosize := 0, alloc_tag := 0,
                               pc := r.pc + 1, state := .DECIDE_IMM }
      | none => { body with state := .OUTSIDE }
  | .DECIDE_IMM =>
    if has_imm8 r.opcode then { body with state := .FETCH_IMM }
    else if has_imm16 r.opcode then
      set_first r.opcode rdata { body with pc := r.pc + 1, state := .FETCH_IMM }                    -- not gated by valid
    else { body with state := .EXEC }
  | .FETCH_IMM => if !valid then body else set_last r.opcode rdata { body with pc := r.pc + 1, state := .EXEC }
  | .EXEC => exec_arm r
  | .MUL_MUL => { body with mul_p := r.mul_a.signExtend 72 * r.mul_b.signExtend 72, state := .MUL_DONE }
  | .MUL_DONE => { body with accu := Val_int ((r.mul_p.extractLsb' 0 35).setWidth 32), state := .DONE }
  | .DIV_ITER =>
    if r.div_bits_left ≠ 0 then
      let b := div_bit r.div_quo r.div_rem r.div_dsr
      { body with div_quo := b.1, div_rem := b.2, div_bits_left := r.div_bits_left - 1 }
    else
      let quotient := neg_if r.div_quo_negative r.div_quo
      let remainder := neg_if r.div_rem_negative r.div_rem
      { body with state := .DONE
                  accu := Val_int (if r.div_dsr = 0 then 0 else if r.div_want_mod then remainder else quotient) }
  | .STACK_READ =>
    if !r.rd_phase then read_stack r.temp_stack_addr else { body with accu := r.st_rd_a, state := r.next_state_after_mem }
  | .HEAP_READ =>
    if !r.rd_phase then read_heap r.temp_heap_addr else { body with temp_heap_val := r.hm_rd_a, state := r.next_state_after_mem }
  | .GLOBALS_READ =>
    if !r.rd_phase then { r with gm_rd_a := r.globals_mem r.temp_globals_addr, rd_phase := true }
    else { body with accu := r.gm_rd_a, state := r.next_state_after_mem }
  | .PUSHACC_WRITE => { body with stack_mem := write r.stack_mem (r.sp - 1) r.accu, sp := r.sp - 1, state := .PUSHACC_READ }
  | .PUSHACC_READ => if !r.rd_phase then read_stack r.temp_stack_addr else { body with accu := r.st_rd_a, state := .DONE }
  | .ENVACC_DONE | .GETFIELD_DONE => { body with accu := r.temp_heap_val, state := .DONE }
  | .PUSH_RETADDR_WRITE_FRAME =>
    if c = 0 then put (r.sp - 3) (Make_codeptr (r.pc - 1 + r.imm.setWidth 24)) body
    else if c = 1 then put (r.sp - 2) r.env body
    else if c = 2 then { body with stack_mem := write r.stack_mem (r.sp - 1) (Val_int (r.extra_args.setWidth 32)), sp := r.sp - 3, state := .DONE }
    else body
  | .APPLY1_WRITE_FRAME =>
    if c = 0 then put (r.sp - 2) (Make_codeptr r.pc) body
    else if c = 1 then put (r.sp - 1) r.env body
    else if c = 2 then closure_code .APPLY1_SETPC
      { body with stack_mem := write r.stack_mem r.sp (Val_int (r.extra_args.setWidth 32)), sp := r.sp - 3, extra_args := 0 }
    else body
  | .APPLY2_WRITE_FRAME =>
    if c = 0 then put (r.sp - 2) r.temp_arg2 body
    else if c = 1 then put (r.sp - 1) (Make_codeptr r.pc) body
    else if c = 2 then put r.sp r.env body
    else if c = 3 then closure_code .APPLY2_SETPC
      { body with stack_mem := write r.stack_mem (r.sp + 1) (Val_int (r.extra_args.setWidth 32)), sp := r.sp - 3, extra_args := 1 }
    else body
  | .APPLY3_WRITE_FRAME =>
    if c = 0 then
      if !r.rd_phase then read_stack (r.sp + 2) else { put (r.sp - 2) r.temp_arg2 body with temp_arg3 := r.st_rd_a }
    else if c = 1 then put (r.sp - 1) r.temp_arg3 body
    else if c = 2 then put r.sp (Make_codeptr r.pc) body
    else if c = 3 then put (r.sp + 1) r.env body
    else if c = 4 then closure_code .APPLY3_SETPC
      { body with stack_mem := write r.stack_mem (r.sp + 2) (Val_int (r.extra_args.setWidth 32)), sp := r.sp - 3, extra_args := 2 }
    else body
  | .APPLY1_SETPC | .APPLY2_SETPC | .APPLY3_SETPC | .APPTERM1_SETPC | .APPTERM2_SETPC | .APPTERM3_SETPC =>
    { body with pc := Codeptr_val r.temp_heap_val, env := r.accu, state := .DONE }
  | .APPTERM1_WRITE => closure_code .APPTERM1_SETPC { body with stack_mem := write r.stack_mem r.sp r.temp_arg1 }
  | .APPTERM2_READ_ARGS =>
    if !r.rd_phase then read_stack (r.sp + c.setWidth 15)
    else if c = 0 then { body with temp_arg1 := r.st_rd_a, op_cycle_count := 1 }
    else if c = 1 then { body with temp_arg2 := r.st_rd_a, sp := r.sp + r.imm.setWidth 15 - 2, op_cycle_count := 0, state := .APPTERM2_WRITE_ARGS }
    else body
  | .APPTERM2_WRITE_ARGS =>
    if c = 0 then put r.sp r.temp_arg1 body
    else if c = 1 then closure_code .APPTERM2_SETPC
      { body with stack_mem := write r.stack_mem (r.sp + 1) r.temp_arg2, extra_args := r.extra_args + 1 }
    else body
  | .APPTERM3_READ_ARGS =>
    if !r.rd_phase then read_stack (r.sp + c.setWidth 15)
    else if c = 0 then { body with temp_arg1 := r.st_rd_a, op_cycle_count := 1 }
    else if c = 1 then { body with temp_arg2 := r.st_rd_a, op_cycle_count := 2 }
    else if c = 2 then { body with temp_arg3 := r.st_rd_a, sp := r.sp + r.imm.setWidth 15 - 3, op_cycle_count := 0, state := .APPTERM3_WRITE_ARGS }
    else body
  | .APPTERM3_WRITE_ARGS =>
    if c = 0 then put r.sp r.temp_arg1 body
    else if c = 1 then put (r.sp + 1) r.temp_arg2 body
    else if c = 2 then closure_code .APPTERM3_SETPC
      { body with stack_mem := write r.stack_mem (r.sp + 2) r.temp_arg3, extra_args := r.extra_args + 2 }
    else body
  | .APPTERM_COPY =>
    if !r.rd_phase then read_stack (r.sp + c.setWidth 15)
    else
      let m := write r.stack_mem (r.sp + (r.imm2 - r.imm).setWidth 15 + c.setWidth 15) r.st_rd_a
      if c = 0 then closure_code .APPTERM3_SETPC
        { body with stack_mem := m, sp := r.sp + (r.imm2 - r.imm).setWidth 15,
                    extra_args := (r.extra_args.setWidth 32 + r.imm - 1).setWidth 8 }
      else { body with stack_mem := m, op_cycle_count := c - 1 }
  | .RETURN_READ_FRAME =>
    if !r.rd_phase then read_stack (r.sp + r.imm.setWidth 15 + c.setWidth 15)
    else if c = 0 then { body with temp_return_pc := r.st_rd_a, op_cycle_count := 1 }
    else if c = 1 then { body with temp_return_env := r.st_rd_a, op_cycle_count := 2 }
    else if c = 2 then { body with temp_extra_args := (Int_val r.st_rd_a).setWidth 8, sp := r.sp + r.imm.setWidth 15 + 3, state := .RETURN_RESTORE }
    else body
  | .RETURN_RESTORE => { body with pc := Codeptr_val r.temp_return_pc, env := r.temp_return_env, extra_args := r.temp_extra_args, state := .DONE }
  | .RESTART_HDR =>
    if !r.rd_phase then read_heap r.temp_heap_addr
    else { body with restart_n := (hdr_size r.hm_rd_a - 3).setWidth 8, sp := r.sp - (hdr_size r.hm_rd_a - 3).setWidth 15,
                     alloc_i := 0, state := .RESTART_ARG }
  | .RESTART_ARG =>
    if r.alloc_i = r.restart_n.setWidth 16 then { body with state := .RESTART_ENV }
    else if !r.rd_phase then read_heap (Heap_index_of_ptr r.env + 1 + 3 + r.alloc_i.setWidth 18)
    else { body with stack_mem := write r.stack_mem (r.sp + r.alloc_i.setWidth 15) r.hm_rd_a, alloc_i := r.alloc_i + 1 }
  | .RESTART_ENV =>
    if !r.rd_phase then read_heap (Heap_index_of_ptr r.env + 1 + 2)
    else { body with env := r.hm_rd_a, extra_args := r.extra_args + r.restart_n, state := .DONE }
  | .ALLOC_HDR =>
    { body with heap_mem := write r.heap_mem r.hp (Make_header r.alloc_wosize r.alloc_tag), alloc_base := r.hp.setWidth 32,
                alloc_i := 0, alloc_fn_i := 0, alloc_phase := 1, alloc_push_i := 0, state := .ALLOC_FIELD }
  | .ALLOC_FIELD => alloc_field valid rdata r
  | .ALLOC_DONE =>
    let r' := { body with
      sp := r.sp + (r.alloc_wosize - r.alloc_prefix.setWidth 32 - (BitVec.ofBool r.alloc_use_accu).setWidth 32).setWidth 15
      hp := (r.alloc_base + 1 + r.alloc_wosize).setWidth 18
      accu := Ptr_of_heap_index (r.alloc_base.setWidth 18)
      pc := if r.alloc_nfuncs ≠ 0 then r.alloc_table + r.alloc_nfuncs.setWidth 24 else r.pc }
    if r.alloc_push_result then { r' with state := .ALLOC_PUSH }
    else if r.alloc_then_return then { r' with imm := 0, op_cycle_count := 0, state := .RETURN_READ_FRAME }
    else { r' with state := .DONE }
  | .ALLOC_PUSH =>
    if r.alloc_push_i = r.alloc_nfuncs then { body with state := .DONE }
    else { body with stack_mem := write r.stack_mem (r.sp - 1) (Ptr_of_heap_index ((r.alloc_base + 3 * r.alloc_push_i.setWidth 32).setWidth 18)),
                     sp := r.sp - 1, alloc_push_i := r.alloc_push_i + 1 }
  | .SWITCH_TAG =>
    if !r.rd_phase then read_heap r.temp_heap_addr
    else
      let i : BitVec 24 := (r.imm.setWidth 16).setWidth 24 + (hdr_tag r.hm_rd_a).setWidth 24
      { body with temp_index := i.setWidth 36, pc := r.pc + i, state := .SWITCH_JUMP }
  | .SWITCH_JUMP => if !valid then body else { body with pc := r.pc - r.temp_index.setWidth 24 + rdata.setWidth 24, state := .DONE }
  | .PUSHTRAP_WRITE_FRAME =>
    if c = 0 then put (r.sp - 4) (Make_codeptr (r.pc - 1 + r.imm.setWidth 24)) body
    else if c = 1 then put (r.sp - 3) (r.trapsp.setWidth 35 ++ 1#1) body
    else if c = 2 then put (r.sp - 2) r.env body
    else if c = 3 then { body with stack_mem := write r.stack_mem (r.sp - 1) (Val_int (r.extra_args.setWidth 32)), sp := r.sp - 4, trapsp := r.sp - 4, state := .DONE }
    else body
  | .POPTRAP =>
    if !r.rd_phase then read_stack (r.sp + 1)
    else { body with trapsp := r.st_rd_a.extractLsb' 1 15, sp := r.sp + 4, state := .DONE }
  | .RAISE_ENTER => if r.trapsp = 32767#15 then { body with state := .UNCAUGHT } else { body with sp := r.trapsp, state := .RAISE_READ }
  | .RAISE_READ =>
    if !r.rd_phase then { read_stack r.trapsp with st_rd_b := r.stack_mem (r.trapsp + 1) }
    else { body with pc := Codeptr_val r.st_rd_a, trapsp := r.st_rd_b.extractLsb' 1 15, temp_stack_addr := r.trapsp, state := .RAISE_FRAME }
  | .RAISE_FRAME =>
    if !r.rd_phase then { read_stack (r.temp_stack_addr + 2) with st_rd_b := r.stack_mem (r.temp_stack_addr + 3) }
    else { body with env := r.st_rd_a, extra_args := (Int_val r.st_rd_b).setWidth 8, sp := r.temp_stack_addr + 4, state := .DONE }
  | .ZERO_DIVIDE =>
    if !r.rd_phase then { r with gm_rd_a := r.globals_mem 5, rd_phase := true }
    else { body with accu := r.gm_rd_a, state := .RAISE_ENTER }
  | .CMP_TAG =>
    if !r.rd_phase then read_heap r.temp_heap_addr
    else if hdr_tag r.hm_rd_a = 253#8 then { body with state := .OUTSIDE }         -- boxed floats: the floating-point unit
    else { body with accu := ite' (r.cmp_negate ^^ (r.accu == r.st_rd_a)), sp := r.sp + 1, state := .DONE }
  | .VECTLENGTH_CALC => { body with accu := ((hdr_size r.temp_heap_val).setWidth 36 <<< 1) ||| 1, state := .DONE }
  | .BOUND_ERROR =>
    if !r.rd_phase then { r with gm_rd_a := r.globals_mem 8191, rd_phase := true }
    else { body with accu := r.gm_rd_a, state := .RAISE_ENTER }
  | .ARRBOUND_GET =>
    if (hdr_size r.temp_heap_val).setWidth 36 ≤ r.temp_index then { body with state := .BOUND_ERROR }
    else { body with temp_heap_addr := r.temp_heap_addr + 1 + r.temp_index.setWidth 18, state := .HEAP_READ, next_state_after_mem := .GETFIELD_DONE }
  | .ARRBOUND_SET =>
    if (hdr_size r.temp_heap_val).setWidth 36 ≤ r.temp_index then { body with state := .BOUND_ERROR } else { body with state := .SETVECTITEM_WRITE }
  | .SETVECTITEM_WRITE =>
    { body with heap_mem := write r.heap_mem (Heap_index_of_ptr r.temp_base_ptr + r.temp_index.setWidth 18 + 1) r.temp_value, sp := r.sp + 2, accu := Val_int 0, state := .DONE }
  | .MAKEVECT =>
    if r.alloc_i.setWidth 32 = r.alloc_wosize then
      { body with hp := (r.alloc_base + 1 + r.alloc_wosize).setWidth 18, accu := Ptr_of_heap_index (r.alloc_base.setWidth 18), state := .DONE }
    else { body with heap_mem := write r.heap_mem (r.alloc_base.setWidth 18 + 1 + r.alloc_i.setWidth 18) r.vec_init, alloc_i := r.alloc_i + 1 }
  | .STRLEN_HDR =>
    if !r.rd_phase then read_heap r.temp_heap_addr
    else { body with str_words := hdr_size r.hm_rd_a, temp_heap_addr := r.temp_heap_addr + (hdr_size r.hm_rd_a).setWidth 18, state := .STRLEN_LAST }
  | .STRLEN_LAST =>
    if !r.rd_phase then read_heap r.temp_heap_addr
    else { body with accu := Val_int ((r.str_words.setWidth 32 <<< 2) - 1 - (r.hm_rd_a.extractLsb' 24 8).setWidth 32), state := .DONE }
  | .STRBOUND_HDR =>
    if !r.rd_phase then read_heap (Heap_index_of_ptr r.temp_base_ptr)
    else { body with str_words := hdr_size r.hm_rd_a, temp_heap_addr := Heap_index_of_ptr r.temp_base_ptr + (hdr_size r.hm_rd_a).setWidth 18, state := .STRBOUND_LAST }
  | .STRBOUND_LAST =>
    if !r.rd_phase then read_heap r.temp_heap_addr
    else if (r.str_words.setWidth 36 <<< 2) - 1 - (r.hm_rd_a.extractLsb' 24 8).setWidth 36 ≤ r.temp_index then { body with state := .BOUND_ERROR }
    else { body with temp_heap_addr := Heap_index_of_ptr r.temp_base_ptr + 1 + r.temp_index.extractLsb' 2 18, str_byte := r.temp_index.extractLsb' 0 2, state := r.bound_next }
  | .STRGET_READ =>
    if !r.rd_phase then read_heap r.temp_heap_addr
    else { body with accu := Val_int ((r.hm_rd_a >>> (8 * r.str_byte.toNat)).setWidth 8 |>.setWidth 32), state := .DONE }
  | .BYTESET_RMW =>
    if !r.rd_phase then read_heap r.temp_heap_addr
    else { body with heap_mem := write r.heap_mem r.temp_heap_addr ((r.hm_rd_a &&& ~~~(255#36 <<< (8 * r.str_byte.toNat))) ||| (r.byte_value.setWidth 36 <<< (8 * r.str_byte.toNat))),
                     state := .DONE }
  | .CREATE_BYTES =>
    if r.alloc_i.setWidth 32 = r.alloc_wosize then
      { body with hp := (r.alloc_base + 1 + r.alloc_wosize).setWidth 18, accu := Ptr_of_heap_index (r.alloc_base.setWidth 18), state := .DONE }
    else { body with heap_mem := write r.heap_mem (r.alloc_base.setWidth 18 + 1 + r.alloc_i.setWidth 18)
                       (if r.alloc_i.setWidth 32 = r.alloc_wosize - 1 then (((4 * r.alloc_wosize - 1).setWidth 8 - r.temp_index.setWidth 8) ++ 0#24 : BitVec 32).setWidth 36 else 0)
                     alloc_i := r.alloc_i + 1 }
  | .STREQ_HDR =>
    if !r.rd_phase then { read_heap r.temp_heap_addr with gc := { r.gc with hm_rd_b := r.heap_mem r.str2_addr } }
    else if hdr_size r.hm_rd_a ≠ hdr_size r.gc.hm_rd_b then { body with accu := ite' r.streq_negate, state := .DONE }
    else { body with alloc_wosize := (hdr_size r.hm_rd_a).setWidth 32, alloc_i := 0, state := .STREQ_WORD }
  | .STREQ_WORD =>
    if r.alloc_i.setWidth 32 = r.alloc_wosize then { body with accu := ite' !r.streq_negate, state := .DONE }
    else if !r.rd_phase then { read_heap (r.temp_heap_addr + 1 + r.alloc_i.setWidth 18) with gc := { r.gc with hm_rd_b := r.heap_mem (r.str2_addr + 1 + r.alloc_i.setWidth 18) } }
    else if r.hm_rd_a ≠ r.gc.hm_rd_b then { body with accu := ite' r.streq_negate, state := .DONE }
    else { body with alloc_i := r.alloc_i + 1 }
  | .DONE => { body with state := .FETCH }
  | _ => gc_edge r

/-- The machine with its fetch unit: a block RAM output register and the address it came from. -/
structure Sys where
  vm : Rtl
  code_q : BitVec 32
  code_q_pc : BitVec 24

/-- One clock cycle. -/
def cycle (code : Code) (size : Nat) (y : Sys) : Sys :=
  let valid := y.code_q_pc == y.vm.pc
  let fetch_pc := if valid then y.vm.pc + 1 else y.vm.pc
  { vm := vm_edge valid (decide (y.code_q_pc.toNat ≥ size)) y.code_q y.vm, code_q := code fetch_pc, code_q_pc := fetch_pc }

def cycles (code : Code) (size : Nat) : Nat → Sys → Sys
  | 0, y => y
  | n + 1, y => cycles code size n (cycle code size y)

end Vm
