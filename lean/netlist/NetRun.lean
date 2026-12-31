import NetEval
/- netrun dir... : runs the netlist from the machine state in dir/start.txt on dir/program.hex and compares it, cycle by cycle, with the trace
that the real RTL left in dir/rtl.txt (check.sh makes both), and at the end every word of the memories. -/
open NetEval
def names : Array String := Id.run do
  let mut a := Array.replicate 128 "?"
  for (i, n) in [(0, "FETCH"), (1, "DECIDE_IMM"), (2, "FETCH_IMM"), (3, "EXEC"), (4, "DONE"), (72, "MUL_MUL"), (73, "MUL_DONE"), (71, "DIV_ITER"), (5, "STACK_READ"), (6, "HEAP_READ"), (7, "GLOBALS_READ"), (8, "PUSHACC_WRITE"), (9, "PUSHACC_READ"), (10, "ENVACC_DONE"), (11, "GETFIELD_DONE"), (44, "PUSH_RETADDR_WRITE_FRAME"), (32, "APPLY1_WRITE_FRAME"), (34, "APPLY2_WRITE_FRAME"), (36, "APPLY3_WRITE_FRAME"), (33, "APPLY1_SETPC"), (35, "APPLY2_SETPC"), (37, "APPLY3_SETPC"), (21, "APPTERM1_WRITE"), (23, "APPTERM2_READ_ARGS"), (24, "APPTERM2_WRITE_ARGS"), (26, "APPTERM3_READ_ARGS"), (27, "APPTERM3_WRITE_ARGS"), (53, "APPTERM_COPY"), (22, "APPTERM1_SETPC"), (25, "APPTERM2_SETPC"), (28, "APPTERM3_SETPC"), (38, "RETURN_READ_FRAME"), (39, "RETURN_RESTORE"), (68, "RESTART_HDR"), (69, "RESTART_ARG"), (70, "RESTART_ENV"), (49, "ALLOC_HDR"), (50, "ALLOC_FIELD"), (51, "ALLOC_DONE"), (52, "ALLOC_PUSH"), (64, "SWITCH_TAG"), (65, "SWITCH_JUMP"), (90, "CMP_TAG"), (54, "GC_START"), (55, "GC_ROOT"), (56, "GC_ROOT_WB"), (57, "GC_FWD"), (58, "GC_COPY"), (59, "GC_MARK"), (60, "GC_SCAN"), (61, "GC_SCAN_FIELD"), (62, "GC_SCAN_WB"), (63, "GC_DONE"), (112, "GC_VERIFY"), (111, "GC_CHECK"), (82, "PUSHTRAP_WRITE_FRAME"), (83, "POPTRAP"), (84, "RAISE_ENTER"), (85, "RAISE_READ"), (86, "RAISE_FRAME"), (45, "VECTLENGTH_CALC"), (98, "ARRBOUND_GET"), (99, "ARRBOUND_SET"), (47, "SETVECTITEM_WRITE"), (113, "MAKEVECT"), (78, "STRLEN_HDR"), (79, "STRLEN_LAST"), (100, "STRBOUND_HDR"), (101, "STRBOUND_LAST"), (80, "STRGET_READ"), (76, "STREQ_HDR"), (77, "STREQ_WORD"), (74, "BYTESET_RMW"), (75, "CREATE_BYTES"), (87, "ZERO_DIVIDE"), (88, "STACK_OVERFLOW"), (91, "BOUND_ERROR"), (89, "OUT_OF_MEMORY")] do a := a.set! i n
  return a
def hex (s : String) : Nat := s.foldl (fun n c => 16 * n + (if c.isDigit then c.toNat - 48 else c.toLower.toNat - 87)) 0
structure M where (r g h s : Array Nat)
def shown := #["pc_q","accu_q","env_q","sp_q","hp_q","extra_args_q","imm","nvars","offset","alloc_wosize","alloc_tag","rd_phase","gc_free_q","gc_scan_q","gc_val","gc_new","gc_infix_off","gc_i_q","gc_j_q","trapsp_q"].map ix
def iState := ix "state_q"
def iPc := ix "pc_q"
def iV := ix "code_valid"
def iO := ix "code_oob"
def iD := ix "code_rdata"
partial def loop (rtl : IO.FS.Handle) (code : Array Nat) (m : M) (q qpc n : Nat) : IO (M × Nat × String) := do
  let l ← rtl.getLine
  let l := l.trimAsciiEnd.toString
  let c := (l.toList.headD ' ')
  if l = "" || c.isLower then return (m, n, l)
  let mine := names[m.r[iState]!]! ++ shown.foldl (fun s i => s ++ " " ++ toString m.r[i]!) ""
  if mine ≠ l then throw (IO.userError s!"cycle {n}: netlist {mine}\n  RTL {l}")
  let pc := m.r[iPc]!
  let valid := qpc == pc
  let nx := if valid then (pc + 1) % 2^24 else pc
  let ⟨r, g, h, s⟩ := m
  let r := ((r.set! iV (if valid then 1 else 0)).set! iO (if qpc ≥ code.size then 1 else 0)).set! iD q
  let v := nets r g h s
  let r' := next r g h s v
  let g := write_globals_mem r v g
  let h := write_heap_mem r v h
  let s := write_stack_mem r v s
  loop rtl code ⟨r', g, h, s⟩ (code.getD nx 0xDEADBEEF) nx (n + 1)
def main (args : List String) : IO UInt32 := do
  let mut total := 0
  for dir in args do
    let code := (← IO.FS.lines (dir ++ "/program.hex")).filter (· ≠ "") |>.map hex
    let lines ← IO.FS.lines (dir ++ "/start.txt")
    let nums := ((lines[0]!.splitOn " ").map (·.toNat!)).toArray
    let mut st := Array.replicate (2 ^ 15) 0; let mut hm := Array.replicate (2 ^ 18) 0; let mut gm := Array.replicate (2 ^ 13) 0
    for l in lines[1:] do
      match l.splitOn " " with
      | [c, i, w] => let (i, w) := (i.toNat!, w.toNat!); if c = "s" then st := st.set! i w else if c = "h" then hm := hm.set! i w else gm := gm.set! i w
      | _ => pure ()
    let rtl ← IO.FS.Handle.mk (dir ++ "/rtl.txt") .read
    let mut r := Array.replicate regs.length 0
    for (n, v) in [("accu_q", 1), ("sp_q", nums[0]!), ("hp_q", nums[1]!), ("hp_limit_q", nums[2]!), ("heap_lo_q", nums[4]!), ("gc_semi_q", nums[5]!), ("from_lo_q", nums[6]!), ("trapsp_q", nums[7]!)] do r := r.set! (ix n) v
    -- has the fetch unit prefetched?  cosim.cpp knows; both are tried
    let run (qpc : Nat) := loop rtl code ⟨r, gm, hm, st⟩ (code.getD qpc 0xDEADBEEF) qpc 0
    let (m, n, l) ← try run 0 catch _ => do rtl.rewind; run 1
    let mut left := l; let mut bad := 0
    let mut (s, h, g) := (m.s, m.h, m.g)
    while left ≠ "" do
      match left.splitOn " " with
      | [c, i, w] =>
        let i := i.toNat!; let x := (if c = "s" then s else if c = "h" then h else g)[i]!
        if x ≠ w.toNat! then bad := bad + 1
        if c = "s" then s := s.set! i 0 else if c = "h" then h := h.set! i 0 else g := g.set! i 0
      | _ => bad := bad + 1
      left := (← rtl.getLine).trimAsciiEnd.toString
    for a in [s, h, g] do bad := bad + (a.filter (· ≠ 0)).size
    total := total + n
    IO.println s!"{dir}: {n} cycles identical, {bad} words of memory differ"
    (← IO.getStdout).flush
  IO.println s!"{total} cycles"
  return 0
