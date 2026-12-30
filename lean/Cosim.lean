import VmProof.Enc
/-
cosim dir skew : run the Lean model from the machine state that cosim.cpp saved in dir/start.txt (the RTL's
memories at its first S_FETCH) and print one line per clock cycle in the format of cosim.cpp, which does the
same with the real RTL.  Also runs the specification beside the model, and reports any instruction where the
two part: after each instruction the registers, now and then (and at the end) every word of every memory.
-/
open Vm

def hex (s : String) : Nat :=
  s.foldl (fun n c => 16 * n + (if c.isDigit then c.toNat - 48 else c.toLower.toNat - 87)) 0

def Vm.St.name : St → String
  | .FETCH => "FETCH" | .DECIDE_IMM => "DECIDE_IMM" | .FETCH_IMM => "FETCH_IMM" | .EXEC => "EXEC" | .DONE => "DONE"
  | .MUL_MUL => "MUL_MUL" | .MUL_DONE => "MUL_DONE" | .DIV_ITER => "DIV_ITER" | .STACK_READ => "STACK_READ" | .HEAP_READ => "HEAP_READ"
  | .GLOBALS_READ => "GLOBALS_READ" | .PUSHACC_WRITE => "PUSHACC_WRITE" | .PUSHACC_READ => "PUSHACC_READ" | .ENVACC_DONE => "ENVACC_DONE" | .GETFIELD_DONE => "GETFIELD_DONE"
  | .PUSH_RETADDR_WRITE_FRAME => "PUSH_RETADDR_WRITE_FRAME" | .APPLY1_WRITE_FRAME => "APPLY1_WRITE_FRAME" | .APPLY2_WRITE_FRAME => "APPLY2_WRITE_FRAME" | .APPLY3_WRITE_FRAME => "APPLY3_WRITE_FRAME" | .APPLY1_SETPC => "APPLY1_SETPC"
  | .APPLY2_SETPC => "APPLY2_SETPC" | .APPLY3_SETPC => "APPLY3_SETPC" | .APPTERM1_WRITE => "APPTERM1_WRITE" | .APPTERM2_READ_ARGS => "APPTERM2_READ_ARGS" | .APPTERM2_WRITE_ARGS => "APPTERM2_WRITE_ARGS"
  | .APPTERM3_READ_ARGS => "APPTERM3_READ_ARGS" | .APPTERM3_WRITE_ARGS => "APPTERM3_WRITE_ARGS" | .APPTERM_COPY => "APPTERM_COPY" | .APPTERM1_SETPC => "APPTERM1_SETPC" | .APPTERM2_SETPC => "APPTERM2_SETPC"
  | .APPTERM3_SETPC => "APPTERM3_SETPC" | .RETURN_READ_FRAME => "RETURN_READ_FRAME" | .RETURN_RESTORE => "RETURN_RESTORE" | .RESTART_HDR => "RESTART_HDR" | .RESTART_ARG => "RESTART_ARG"
  | .RESTART_ENV => "RESTART_ENV" | .ALLOC_HDR => "ALLOC_HDR" | .ALLOC_FIELD => "ALLOC_FIELD" | .ALLOC_DONE => "ALLOC_DONE" | .ALLOC_PUSH => "ALLOC_PUSH"
  | .CMP_TAG => "CMP_TAG" | .SWITCH_TAG => "SWITCH_TAG" | .SWITCH_JUMP => "SWITCH_JUMP" | .GC_START => "GC_START" | .GC_ROOT => "GC_ROOT" | .GC_ROOT_WB => "GC_ROOT_WB"
  | .GC_FWD => "GC_FWD" | .GC_COPY => "GC_COPY" | .GC_MARK => "GC_MARK" | .GC_SCAN => "GC_SCAN" | .GC_SCAN_FIELD => "GC_SCAN_FIELD"
  | .GC_SCAN_WB => "GC_SCAN_WB" | .GC_DONE => "GC_DONE" | .GC_VERIFY => "GC_VERIFY" | .GC_CHECK => "GC_CHECK" | .PUSHTRAP_WRITE_FRAME => "PUSHTRAP_WRITE_FRAME" | .POPTRAP => "POPTRAP"
  | .RAISE_ENTER => "RAISE_ENTER" | .RAISE_READ => "RAISE_READ" | .RAISE_FRAME => "RAISE_FRAME" | .UNCAUGHT => "UNCAUGHT" | .ZERO_DIVIDE => "ZERO_DIVIDE" | .STACK_OVERFLOW => "STACK_OVERFLOW" | .BOUND_ERROR => "BOUND_ERROR"
  | .VECTLENGTH_CALC => "VECTLENGTH_CALC" | .ARRBOUND_GET => "ARRBOUND_GET" | .ARRBOUND_SET => "ARRBOUND_SET" | .SETVECTITEM_WRITE => "SETVECTITEM_WRITE" | .MAKEVECT => "MAKEVECT" | .STRLEN_HDR => "STRLEN_HDR" | .STRLEN_LAST => "STRLEN_LAST" | .STRBOUND_HDR => "STRBOUND_HDR" | .STRBOUND_LAST => "STRBOUND_LAST" | .STRGET_READ => "STRGET_READ" | .STREQ_HDR => "STREQ_HDR" | .STREQ_WORD => "STREQ_WORD" | .BYTESET_RMW => "BYTESET_RMW" | .CREATE_BYTES => "CREATE_BYTES"
  | .OUT_OF_MEMORY => "OUT_OF_MEMORY" | .OUTSIDE => "OUTSIDE"

/-- The states this model does not follow. -/
def Vm.St.isEnd : St → Bool
  | .OUTSIDE | .UNCAUGHT | .STACK_OVERFLOW | .OUT_OF_MEMORY => true
  | _ => false

/-! The memories are functions.  So that long runs do not pile up closures they are turned back into tables now and
then, at the addresses that may have changed.  If this missed one, the model would lose a write, and its trace or
its final memories would no longer be the RTL's. -/

def ofTable {w : Nat} {α : Type} (d : α) (t : Array α) : BitVec w → α := fun a => t.getD a.toNat d
@[noinline] def refresh {w : Nat} {α : Type} (m : BitVec w → α) (at_ : List Nat) (t : Array α) : Array α :=
  at_.foldl (fun t i => t.setIfInBounds i (m (BitVec.ofNat w i))) t

structure Tables where
  (st hm gm : Array W)
  (ss gs : Array Value)
  hs : Array Cell

/-- Addresses that may have been written since the tables were made. -/
structure Touched where
  (lo hi : Nat)              -- of the stack
  hp : Nat                   -- the heap from here up
  fields : List Nat          -- and SETFIELD's
  globals : List Nat
  stackAt : List Nat         -- the collector's

def Touched.stack (d : Touched) : List Nat := d.stackAt ++ (List.range (min 32768 (d.hi + 300) - (d.lo - 8))).map (· + (d.lo - 8))
def Touched.heap (d : Touched) (hp : Nat) : List Nat := d.fields ++ (List.range (hp + 1 - d.hp)).map (· + d.hp)

def Tables.refresh (t : Tables) (d : Touched) (r : Rtl) (s : Spec) : Tables :=
  let (a, h, g) := (d.stack, d.heap r.hp.toNat, d.globals)
  { st := _root_.refresh r.stack_mem a t.st, hm := _root_.refresh r.heap_mem h t.hm, gm := _root_.refresh r.globals_mem g t.gm
    ss := _root_.refresh s.stack a t.ss, hs := _root_.refresh s.heap h t.hs, gs := _root_.refresh s.globals g t.gs }

def sameMem {α : Type} (t : Array W) (u : Array α) (f : α → W) : Bool :=
  t.size = u.size && (List.range t.size).all fun i => match u[i]? with
    | some x => t.getD i 0 == f x
    | none => false
def Tables.ok (t : Tables) : Bool := sameMem t.st t.ss enc && sameMem t.gm t.gs enc && sameMem t.hm t.hs encCell
def Tables.rtl (t : Tables) (r : Rtl) : Rtl :=
  { r with stack_mem := ofTable 0 t.st, heap_mem := ofTable 0 t.hm, globals_mem := ofTable 0 t.gm }
def Tables.spec (t : Tables) (s : Spec) : Spec :=
  { s with stack := ofTable (.int 0) t.ss, heap := ofTable (.raw 0) t.hs, globals := ofTable (.int 0) t.gs }

def Touched.next (d : Touched) (r : Rtl) : Touched :=
  let d := { d with lo := min d.lo r.sp.toNat, hi := max d.hi r.sp.toNat }
  if r.state = .EXEC then match r.opcode with
    | .setfield k => { d with fields := (Heap_index_of_ptr r.accu + 1 + (k.getD r.imm).setWidth 18).toNat :: d.fields }
    | .setglobal => { d with globals := (r.imm.setWidth 13).toNat :: d.globals }
    | _ => d
  else
    let heap (a : BitVec 18) := { d with fields := a.toNat :: d.fields }
    match r.state with
    | .SETVECTITEM_WRITE => heap (Heap_index_of_ptr r.temp_base_ptr + r.temp_index.setWidth 18 + 1)
    | .BYTESET_RMW => heap r.temp_heap_addr
    | .GC_FWD => heap (r.gc.free.setWidth 18)
    | .GC_COPY => heap (r.gc.new_idx.setWidth 18 + 1 + r.gc.wr.setWidth 18)
    | .GC_MARK => { d with fields := (r.gc.obj.setWidth 18).toNat :: (r.gc.obj.setWidth 18 + 1).toNat :: d.fields }
    | .GC_SCAN_WB => heap (r.gc.scan.setWidth 18 + 1 + r.gc.j.setWidth 18)
    | .GC_ROOT_WB => { d with stackAt := (r.gc.i.setWidth 15).toNat :: d.stackAt, globals := (r.gc.i.setWidth 13).toNat :: d.globals }
    | _ => d

/-! The specification's view of a memory image. -/
def toValue (w : W) : Value :=
  if w.getLsbD 0 then .int ((w >>> 1).setWidth 31)
  else if w.getLsbD 31 then .code (Codeptr_val w) else .block (Heap_index_of_ptr w)

/-- Block by block from `i`: a header, then fields, or bytes when the tag says there are no pointers inside. -/
partial def toCells (m : Array W) (stop i : Nat) (acc : Array Cell) : Array Cell :=
  if i ≥ stop then acc
  else
    let h := m.getD i 0
    let (size, tag) := (hdr_size h, hdr_tag h)
    let fields := (List.range size.toNat).map fun k =>
      let w := m.getD (i + 1 + k) 0
      if tag.toNat ≥ 251 then Cell.raw (w.setWidth 32)
      else if tag = closureTag && w = encCell (.hdr (BitVec.ofNat 16 (k + 1)) infixTag) then .hdr (BitVec.ofNat 16 (k + 1)) infixTag
      else .val (toValue w)
    toCells m stop (i + 1 + size.toNat) (acc ++ (#[Cell.hdr size tag] ++ fields.toArray))

instance : Inhabited Cell := ⟨.raw 0⟩
instance : Inhabited Value := ⟨.int 0⟩

/-! ### Collections -/

/-- What the theorem says of a collection, tested: from the roots, the state after is the state before with every block
moved, each block to one place only.  `old` and `new` are the memories, `lo` where the moving part of the heap starts. -/
partial def sameGraph (old new : Array Cell) (lo : Nat) (work : List (Value × Value)) (moved back : Array Nat) : Bool :=
  match work with
  | [] => true
  | (.int a, .int b) :: w => a = b && sameGraph old new lo w moved back
  | (.code a, .code b) :: w => a = b && sameGraph old new lo w moved back
  | (.block a, .block b) :: w =>
    if a.toNat < lo then a = b && sameGraph old new lo w moved back
    else
      let off := match old[a.toNat]! with | .hdr n t => if t = infixTag then n.toNat else 0 | _ => 0
      let (a, b) := (a.toNat - off, b.toNat - off)
      if moved[a]! ≠ 0 then moved[a]! = b && sameGraph old new lo w moved back
      else if back[b]! ≠ 0 then false
      else match old[a]!, new[b]! with
        | .hdr n t, .hdr n' t' =>
          let fields := (List.range n.toNat).map fun i => (old[a + 1 + i]!, new[b + 1 + i]!)
          n = n' && t = t' && (fields.all fun (x, y) => match x, y with | .val _, .val _ => true | x, y => x = y) &&
            sameGraph old new lo ((fields.filterMap fun (x, y) => match x, y with | .val v, .val v' => some (v, v') | _, _ => none) ++ w)
              (moved.set! a b) (back.set! b a)
        | _, _ => false
  | _ => false

/-- `Sound`, the theorem's assumption about the heap, tested: `hs` from `lo` to `hp` is a run of blocks, and every root and
every field the collector looks at is a pointer to one, to an infix header in one, to a constant, or no pointer. -/
def soundHeap (hs : Array Cell) (low lo semi hp : Nat) (roots : List Value) : Bool := Id.run do
  let mut starts := Array.replicate (2 ^ 18) false
  let mut blocks : List (Nat × Nat × Nat) := []
  let mut a := lo
  while a < hp do
    match hs[a]! with
    | .hdr n t =>
      if t = infixTag then return false
      starts := starts.set! a true; blocks := (a, n.toNat, t.toNat) :: blocks; a := a + 1 + n.toNat
    | _ => return false
  let good (v : Value) : Bool := match v with
    | .block b =>
      let b := b.toNat
      if lo ≤ b && b < lo + semi then
        match hs[b]! with
        | .hdr n t => if t = infixTag then n.toNat ≠ 1 && (match hs[b - n.toNat]! with | .hdr m _ => starts[b - n.toNat]! && n.toNat ≤ m.toNat | _ => false) else starts[b]!
        | _ => false
      else b < low
    | _ => true
  return a = hp && hp ≤ lo + semi && low ≤ lo && low + 2 * semi < 2 ^ 18 && roots.all good && blocks.all fun (a, n, t) =>
    t ≥ 251 || (List.range n).all fun i => match hs[a + 1 + i]! with | .val v => good v | .hdr _ t => t = infixTag | _ => false

/-- The specification's state after a collection, read off the hardware, and whether it is as the theorem says. -/
def collected (t : Tables) (oldFrom : Nat) (r : Rtl) (s : Spec) : Tables × Bool :=
  let (lo, to_, hp) := (r.gc.heap_lo.toNat, r.gc.from_lo.toNat, r.hp.toNat)
  let hs := ((t.hs.extract 0 lo ++ (Array.range (to_ - lo)).map fun i => Cell.junk (t.hm.getD (lo + i) 0)) |> toCells t.hm hp to_)
  let hs := hs ++ (Array.range (2 ^ 18 - hs.size)).map fun i => Cell.junk (t.hm.getD (hs.size + i) 0)
  let ss := t.st.mapIdx fun i w => if s.sp.toNat ≤ i then toValue w else t.ss[i]!
  let gs := t.gm.map toValue
  let roots := [(s.accu, toValue r.accu), (s.env, toValue r.env)] ++ (List.zip t.ss.toList ss.toList).drop s.sp.toNat ++ List.zip t.gs.toList gs.toList
  let none := Array.replicate (2 ^ 18) 0
  let live (ss : Array Value) := (ss.toList.drop s.sp.toNat).take (32767 - s.sp.toNat)
  let sound := soundHeap t.hs lo oldFrom r.gc.semi.toNat s.hp.toNat (s.accu :: s.env :: live t.ss ++ t.gs.toList) &&
    soundHeap hs lo to_ r.gc.semi.toNat hp (toValue r.accu :: toValue r.env :: live ss ++ gs.toList)
  ({ t with hs := hs, ss := ss, gs := gs }, hs.size = 2 ^ 18 && sameGraph t.hs hs lo roots none none && sound)

structure Result where
  instrs : Nat
  gcs : Nat
  bad : Nat
  ended : String

/-- How often the memories are compared in full. -/
def every := 500

partial def loop (out : IO.FS.Stream) (code : Code) (size : Nat) (y : Sys) (s : Spec) (t : Tables) (d : Touched) (n g bad : Nat) : IO Result := do
  let r := y.vm
  let d := d.next r
  if r.state.isEnd then
    let t := t.refresh d r s
    for (c, m) in [("s", t.st), ("h", t.hm), ("g", t.gm)] do
      for i in [0:m.size] do if m.getD i 0 != 0 then out.putStrLn s!"{c} {i} {(m.getD i 0).toNat}"
    -- a run that ends in the collector or the exception must end there in the specification too
    let agree := match r.state, Spec.step code s with
      | .OUT_OF_MEMORY, .heapFull => true
      | .UNCAUGHT, .uncaught s' => r.pc = s'.pc && r.accu = enc s'.accu && r.sp = s'.sp
      | .OUTSIDE, .stuck => true
      | _, _ => false
    return { instrs := n, gcs := g, bad := bad + (if agree then 0 else 1) + (if r.state = .OUT_OF_MEMORY || t.ok then 0 else 1), ended := St.name r.state }
  out.putStrLn s!"{St.name r.state} {r.pc.toNat} {r.accu.toNat} {r.env.toNat} {r.sp.toNat} {r.hp.toNat} {r.extra_args.toNat} {r.imm.toNat} {r.nvars.toNat} {r.offset.toNat} {r.alloc_wosize.toNat} {r.alloc_tag.toNat} {if r.rd_phase then 1 else 0} {r.gc.free.toNat} {r.gc.scan.toNat} {r.gc.val.toNat} {r.gc.new.toNat} {r.gc.infix_off.toNat} {r.gc.i.toNat} {r.gc.j.toNat} {r.trapsp.toNat}"
  let y' := cycle code size y
  let fresh (r : Rtl) : Touched := { lo := 32768, hi := 0, hp := r.hp.toNat, fields := [], globals := [], stackAt := [] }
  let inGc := r.state matches .GC_ROOT | .GC_ROOT_WB | .GC_FWD | .GC_COPY | .GC_MARK | .GC_SCAN | .GC_SCAN_FIELD | .GC_SCAN_WB | .GC_VERIFY | .GC_CHECK
  if r.state = .GC_DONE && y'.vm.state = .EXEC then
    let r' := y'.vm
    let t := t.refresh d r s                       -- what was written before it began
    let t' := t.refresh d r' s
    let started := match Spec.step code s with | .heapFull => true | _ => false
    let (t'', ok) := collected t' r.gc.from_lo.toNat r' s
    let s' : Spec := { s with accu := toValue r'.accu, env := toValue r'.env, hp := r'.hp, limit := r'.hp_limit }
    return ← loop out code size { y' with vm := t''.rtl r' } (t''.spec s') t'' (fresh r') n (g + 1) (bad + (if ok && started && t''.ok then 0 else 1))
  if inGc && d.fields.length + d.stackAt.length > 400 then              -- the memories of the hardware only
    let r' := y'.vm
    let t' := t.refresh (d.next r') r' s
    return ← loop out code size { y' with vm := t'.rtl r' } (t'.spec s) t' (fresh r') n g bad
  if r.state = .DONE then
    let r' := y'.vm
    match Spec.step code s with
    | .next s' =>
      let ok := r'.pc = s'.pc && r'.accu = enc s'.accu && r'.env = enc s'.env && r'.extra_args = s'.extra && r'.trapsp = s'.trap && r'.sp = s'.sp
        && r'.hp = s'.hp && r'.stack_mem r'.sp = enc (s'.stack s'.sp)
      let bad := if ok then bad else bad + 1
      if n % every = every - 1 then
        let t := t.refresh (d.next r') r' s'
        return ← loop out code size { y' with vm := t.rtl r' } (t.spec s') t (fresh r') (n + 1) g (if t.ok then bad else bad + 1)
      loop out code size y' s' t d (n + 1) g bad
    | _ => IO.eprintln s!"the specification has nothing for pc {s.pc.toNat}"; return { instrs := n, gcs := g, bad := bad + 1, ended := "STUCK" }
  else loop out code size y' s t d n g bad

def start (sp trap : BitVec 15) (hp : BitVec 18) (limit : BitVec 19) (g : Gc) (t : Tables) : Rtl where
  state := .FETCH
  pc := 0
  opcode := .neg
  imm := 0
  imm2 := 0
  nvars := 0
  offset := 0
  accu := Val_int 0
  env := 0
  extra_args := 0
  trapsp := trap
  sp := sp
  hp := hp
  hp_limit := limit
  stack_mem := ofTable 0 t.st
  heap_mem := ofTable 0 t.hm
  globals_mem := ofTable 0 t.gm
  st_rd_a := 0
  st_rd_b := 0
  hm_rd_a := 0
  gm_rd_a := 0
  rd_phase := false
  mul_a := 0
  mul_b := 0
  mul_p := 0
  div_quo := 0
  div_rem := 0
  div_dsr := 0
  div_bits_left := 0
  div_quo_negative := false
  div_rem_negative := false
  div_want_mod := false
  temp_stack_addr := 0
  temp_heap_addr := 0
  temp_globals_addr := 0
  next_state_after_mem := .DONE
  temp_heap_val := 0
  temp_arg1 := 0
  temp_arg2 := 0
  temp_arg3 := 0
  temp_return_pc := 0
  temp_return_env := 0
  temp_extra_args := 0
  temp_index := 0
  temp_base_ptr := 0
  temp_value := 0
  vec_init := 0
  bound_next := .DONE
  str_words := 0
  str_byte := 0
  byte_value := 0
  str2_addr := 0
  streq_negate := false
  cmp_negate := false
  op_cycle_count := 0
  restart_n := 0
  alloc_wosize := 0
  alloc_tag := 0
  alloc_base := 0
  alloc_i := 0
  alloc_prefix := 0
  alloc_nfuncs := 0
  alloc_table := 0
  alloc_fn_i := 0
  alloc_phase := 0
  alloc_push_i := 0
  alloc_use_accu := false
  alloc_code := 0
  alloc_push_result := false
  alloc_then_return := false
  gc := g

def main (args : List String) : IO UInt32 := do
  let dir := args.head!
  let words := (← IO.FS.lines (dir ++ "/program.hex")).filter (· ≠ "") |>.map fun l => BitVec.ofNat 32 (hex l)
  let code : Code := fun a => words.getD a.toNat 0xDEADBEEF
  -- the fetch unit has either prefetched or not
  let qpc : BitVec 24 := if args.getD 1 "0" = "1" then 1 else 0
  let lines ← IO.FS.lines (dir ++ "/start.txt")
  let nums := (lines[0]!.splitOn " ").map (·.toNat!)
  let (sp, hp, limit) := (nums[0]!, nums[1]!, nums[2]!)
  let mut st : Array W := Array.replicate (2 ^ 15) 0
  let mut hm : Array W := Array.replicate (2 ^ 18) 0
  let mut gm : Array W := Array.replicate (2 ^ 13) 0
  for l in lines[1:] do
    match l.splitOn " " with
    | [c, i, w] =>
      let (i, w) := (i.toNat!, BitVec.ofNat 36 w.toNat!)
      if c = "s" then st := st.set! i w else if c = "h" then hm := hm.set! i w else gm := gm.set! i w
    | _ => pure ()
  let first := if nums[3]! = 0 then 1 else 0              -- with no image the heap starts at word 1
  let cells := toCells hm hp first (Array.replicate first (.raw 0))
  let t : Tables := { st := st, hm := hm, gm := gm, ss := st.map toValue, gs := gm.map toValue
                      hs := cells ++ Array.replicate (2 ^ 18 - cells.size) (.raw 0) }
  unless t.ok do IO.eprintln "the memory image is not one the specification can hold"; return 1
  let g (i : Nat) := BitVec.ofNat 19 nums[i]!
  let gc : Gc := { heap_lo := g 4, semi := g 5, from_lo := g 6, to_lo := 0, free := 0, scan := 0, obj := 0, new_idx := 0, val := 0
                   new := 0, hdr := 0, size := 0, rd := 0, wr := 0, j := 0, scan_size := 0, copy_valid := false, mark_second := false
                   i := 0, need := 0, phase := 0, return_to_scan := false, infix_off := 0, hm_rd_b := 0, chk_ph := 0, chk_idx := 0, chk_f := 0, chk_size := 0, chk_i := 0 }
  let y : Sys := { vm := start (BitVec.ofNat 15 sp) (BitVec.ofNat 15 nums[7]!) (BitVec.ofNat 18 hp) (BitVec.ofNat 19 limit) gc t, code_q := code qpc, code_q_pc := qpc }
  let s : Spec := { pc := 0, accu := .int 0, env := .block 0, extra := 0, trap := BitVec.ofNat 15 nums[7]!, sp := BitVec.ofNat 15 sp, hp := BitVec.ofNat 18 hp,
                    limit := BitVec.ofNat 19 limit, stack := ofTable (.int 0) t.ss, heap := ofTable (.raw 0) t.hs,
                    globals := ofTable (.int 0) t.gs }
  let r ← loop (← IO.getStdout) code words.size y s t { lo := 32768, hi := 0, hp := hp, fields := [], globals := [], stackAt := [] } 0 0 0
  IO.eprintln s!"{r.instrs} {r.ended} {r.gcs} collections; model and specification disagree {r.bad} times"
  return if r.bad = 0 then 0 else 1
