import VmProof.Steps
/-
The stack, environment, field, global and call instructions: fixed sequences of cycles.
-/
namespace Vm
set_option linter.unusedSimpArgs false
variable {code : Code} {size : Nat}

/-- What the machine must do from S_EXEC, in at most `b` cycles where a bound is claimed (`b = none`: it finishes). -/
def Does (code : Code) (size : Nat) (b : Option Nat) (s : Spec) (r : Rtl) : Outcome → Prop
  | .next s' => ∃ n, (∀ k, b = some k → n ≤ k) ∧ Reach code size n r (At .DONE s')
  | .uncaught s' => ∃ n, (∀ k, b = some k → n ≤ k) ∧ Reach code size n r (At .UNCAUGHT s')
  | .heapFull => ∃ n, (∀ k, b = some k → n ≤ k) ∧ Reach code size n r (fun r => ∃ pc, At .GC_START { s with pc := pc } r)
  | .stuck => True

theorem Does.next {s s' : Spec} {r : Rtl} (n : Nat) (hn : n ≤ 35) (h : Reach code size n r (At .DONE s')) :
    Does code size (some 35) s r (.next s') :=
  ⟨n, fun k e => by cases e; exact hn, h⟩

/-- Compute the machine's state after a cycle from its state before. -/
syntax "norm" (Lean.Parser.Tactic.location)? : tactic
macro_rules | `(tactic| norm $[$loc]?) => `(tactic| simp only [step, vm_edge, exec_arm, exec_body, alloc_need, atExec, rep, has_imm8, has_imm16,
  set_first, set_last, Bool.not_true, Bool.not_false, Bool.and_true, Bool.true_and, Bool.false_and, Bool.and_false,
  Bool.or_false, Bool.or_true, bne_self_eq_false, Bool.false_eq_true, if_false, if_true, ne_eq, not_true_eq_false,
  not_false_eq_true, reduceCtorEq, BitVec.reduceEq, BitVec.reduceAdd, BitVec.reduceSub, BitVec.reduceSetWidth,
  BitVec.zero_add, BitVec.add_zero, BitVec.ofNat_eq_ofNat] $[$loc]?)
/-- One cycle in which the fetch unit does not matter. -/
macro "cyc" : tactic => `(tactic| (refine Reach.step rfl ?_; norm))
syntax "cycs " num : tactic
macro_rules
  | `(tactic| cycs $n) => match n.getNat with
    | 0 => `(tactic| skip)
    | k + 1 => `(tactic| (cyc; cycs $(Lean.quote k)))
/-- S_DONE: compare registers and memories; what is true by computation is closed. -/
macro "finish" : tactic =>
  `(tactic| (refine Reach.here (At.intro ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;> try exact rfl))
/-- `n` cycles, no decisions. -/
macro "fixed " n:num : tactic => `(tactic| (refine Does.next $n (by omega) ?_; norm; cycs $n; finish))

theorem target_eq (p k : BitVec 24) (o : BitVec 32) : p + (k + 1) + o.setWidth 24 - 1 = target (p + k) o := by
  rw [target]; bv_omega

theorem enc_unit : Val_int 0 = enc (.int 0) := by decide

/-- A stack with one word written, as the specification has it. -/
theorem push_eq (s : Spec) : write (fun a => enc (s.stack a)) (s.sp - 1) (enc s.accu) = fun a => enc (s.push.stack a) :=
  write_enc _ _ _

theorem Val_int_extra (x : BitVec 8) : Val_int (x.setWidth 32) = enc (.int (x.setWidth 31)) := by
  rw [Val_int_eq]; congr 2; bv_omega

theorem read_field {s : Spec} {b v : Value} {k : BitVec 32} (h : s.field b k = some v) :
    encCell (s.heap (Heap_index_of_ptr (enc b) + 1 + k.setWidth 18)) = enc v := by
  unfold Spec.field at h
  split at h
  · split at h
    · rename_i hh; cases h; rw [Heap_index_enc, hh]; rfl
    · cases h
  · cases h

/-- Consecutive writes are a frame. -/
theorem frame2 (m : BitVec 15 → Value) (b b1 : BitVec 15) (f : Nat → Value) (u0 u1 : W)
    (h0 : u0 = enc (f 0)) (h1 : u1 = enc (f 1)) (e1 : b1 = b + 1#15) :
    write (write (fun a => enc (m a)) b u0) b1 u1 = fun a => enc (lay m b 2 f a) := by
  subst h0 h1 e1
  rw [write_enc, write_enc, lay_succ _ _ 1 _ (by omega), lay_one]
theorem frame3 (m : BitVec 15 → Value) (b b1 b2 : BitVec 15) (f : Nat → Value) (u0 u1 u2 : W)
    (h0 : u0 = enc (f 0)) (h1 : u1 = enc (f 1)) (h2 : u2 = enc (f 2)) (e1 : b1 = b + 1#15) (e2 : b2 = b + 2#15) :
    write (write (write (fun a => enc (m a)) b u0) b1 u1) b2 u2 = fun a => enc (lay m b 3 f a) := by
  rw [frame2 m b b1 f u0 u1 h0 h1 e1]; subst h2 e2; rw [write_enc, lay_succ _ _ 2 _ (by omega)]
theorem frame4 (m : BitVec 15 → Value) (b b1 b2 b3 : BitVec 15) (f : Nat → Value) (u0 u1 u2 u3 : W)
    (h0 : u0 = enc (f 0)) (h1 : u1 = enc (f 1)) (h2 : u2 = enc (f 2)) (h3 : u3 = enc (f 3))
    (e1 : b1 = b + 1#15) (e2 : b2 = b + 2#15) (e3 : b3 = b + 3#15) :
    write (write (write (write (fun a => enc (m a)) b u0) b1 u1) b2 u2) b3 u3 = fun a => enc (lay m b 4 f a) := by
  rw [frame3 m b b1 b2 f u0 u1 u2 h0 h1 h2 e1 e2]; subst h3 e3; rw [write_enc, lay_succ _ _ 3 _ (by omega)]
theorem frame5 (m : BitVec 15 → Value) (b b1 b2 b3 b4 : BitVec 15) (f : Nat → Value) (u0 u1 u2 u3 u4 : W)
    (h0 : u0 = enc (f 0)) (h1 : u1 = enc (f 1)) (h2 : u2 = enc (f 2)) (h3 : u3 = enc (f 3)) (h4 : u4 = enc (f 4))
    (e1 : b1 = b + 1#15) (e2 : b2 = b + 2#15) (e3 : b3 = b + 3#15) (e4 : b4 = b + 4#15) :
    write (write (write (write (write (fun a => enc (m a)) b u0) b1 u1) b2 u2) b3 u3) b4 u4 = fun a => enc (lay m b 5 f a) := by
  rw [frame4 m b b1 b2 b3 f u0 u1 u2 u3 h0 h1 h2 h3 e1 e2 e3]; subst h4 e4; rw [write_enc, lay_succ _ _ 4 _ (by omega)]
theorem frame6 (m : BitVec 15 → Value) (b b1 b2 b3 b4 b5 : BitVec 15) (f : Nat → Value) (u0 u1 u2 u3 u4 u5 : W)
    (h0 : u0 = enc (f 0)) (h1 : u1 = enc (f 1)) (h2 : u2 = enc (f 2)) (h3 : u3 = enc (f 3)) (h4 : u4 = enc (f 4)) (h5 : u5 = enc (f 5))
    (e1 : b1 = b + 1#15) (e2 : b2 = b + 2#15) (e3 : b3 = b + 3#15) (e4 : b4 = b + 4#15) (e5 : b5 = b + 5#15) :
    write (write (write (write (write (write (fun a => enc (m a)) b u0) b1 u1) b2 u2) b3 u3) b4 u4) b5 u5
      = fun a => enc (lay m b 6 f a) := by
  rw [frame5 m b b1 b2 b3 b4 f u0 u1 u2 u3 u4 h0 h1 h2 h3 h4 e1 e2 e3 e4]; subst h5 e5; rw [write_enc, lay_succ _ _ 5 _ (by omega)]

/-! ### Stack, environment and fields -/

theorem acc_ok (s : Spec) (j : Rtl) (k : Option (BitVec 32)) :
    Does code size (some 35) s (atExec code s (.acc k) j) (exec code s (.acc k)) := by
  cases k <;> fixed 3

theorem push_ok (s : Spec) (j : Rtl) : Does code size (some 35) s (atExec code s .push j) (exec code s .push) := by
  fixed 1; exact push_eq s

theorem pushacc_ok (s : Spec) (j : Rtl) (k : Option (BitVec 32)) :
    Does code size (some 35) s (atExec code s (.pushacc k) j) (exec code s (.pushacc k)) := by
  have e : ∀ o : BitVec 32, write (fun a => enc (s.stack a)) (s.sp - 1) (enc s.accu) (s.sp + o.setWidth 15 - 1)
      = enc (s.push.stack (s.push.sp + o.setWidth 15)) := by
    intro o; rw [push_eq]; congr 2; simp only [Spec.push]; bv_omega
  cases k <;> fixed 4 <;> first | exact push_eq s | exact e _

theorem pop_ok (s : Spec) (j : Rtl) : Does code size (some 35) s (atExec code s .pop j) (exec code s .pop) := by fixed 1

theorem assign_ok (s : Spec) (j : Rtl) : Does code size (some 35) s (atExec code s .assign j) (exec code s .assign) := by
  fixed 1
  exact (write_enc _ _ _).trans (by rw [← lay_one _ _ fun _ => s.accu])

theorem envacc_ok (s : Spec) (j : Rtl) (k : Option (BitVec 32)) :
    Does code size (some 35) s (atExec code s (.envacc k) j) (exec code s (.envacc k)) := by
  cases k <;> simp only [exec, exec.operand] <;> split <;> first | trivial | (rename_i h; fixed 4; exact read_field h)

theorem pushenvacc_ok (s : Spec) (j : Rtl) (k : Option (BitVec 32)) :
    Does code size (some 35) s (atExec code s (.pushenvacc k) j) (exec code s (.pushenvacc k)) := by
  cases k <;> simp only [exec, exec.operand] <;> split <;>
    first | trivial | (rename_i h; fixed 4 <;> first | exact read_field h | exact push_eq s)

theorem getfield_ok (s : Spec) (j : Rtl) (k : Option (BitVec 32)) :
    Does code size (some 35) s (atExec code s (.getfield k) j) (exec code s (.getfield k)) := by
  cases k <;> simp only [exec, exec.operand] <;> split <;> first | trivial | (rename_i h; fixed 4; exact read_field h)

theorem setfield_ok (s : Spec) (j : Rtl) (k : Option (BitVec 32)) :
    Does code size (some 35) s (atExec code s (.setfield k) j) (exec code s (.setfield k)) := by
  have e : ∀ (a : BitVec 18) (o : BitVec 32), s.accu = .block a →
      write (fun a => encCell (s.heap a)) (Heap_index_of_ptr (enc s.accu) + 1 + o.setWidth 18) (enc (s.stack s.sp))
        = fun x => encCell (lay s.heap (a + 1 + o.setWidth 18) 1 (fun _ => .val (s.stack s.sp)) x) := by
    intro a o h; rw [h, Heap_index_enc, write_val, lay_one]
  cases k <;> simp only [exec, exec.operand] <;> split <;> first | trivial | (rename_i h _; fixed 2; exact e _ _ h)

theorem sibling_ok {env v : Value} {n : BitVec 32} (h : sibling env n = some v) : enc env + (Sext32 n <<< 2) = enc v := by
  unfold sibling at h
  split at h
  · rename_i a
    simp only at h
    split at h
    · rename_i hb; cases h
      apply BitVec.eq_of_toInt_eq
      have ha := a.isLt
      have hn1 := BitVec.toInt_lt (x := n); have hn2 := BitVec.le_toInt n
      have e1 : (enc (.block a)).toInt = 4 * a.toNat := by
        rw [BitVec.toInt_eq_toNat_of_lt (by rw [enc_block_toNat]; omega), enc_block_toNat]; rfl
      have e2 : (enc (.block (BitVec.ofInt 18 (a.toNat + n.toInt)))).toInt = 4 * (a.toNat + n.toInt) := by
        have : (BitVec.ofInt 18 (a.toNat + n.toInt)).toNat = (a.toNat + n.toInt).toNat := by
          rw [BitVec.toNat_ofInt]; omega
        rw [BitVec.toInt_eq_toNat_of_lt (by rw [enc_block_toNat, this]; omega), enc_block_toNat, this]; omega
      have e3 : (Sext32 n <<< 2).toInt = 4 * n.toInt := by
        rw [Sext32, BitVec.toInt_shiftLeft, Nat.shiftLeft_eq]
        have : ((n.signExtend 36).toNat : Int) = (n.signExtend 36).toInt % 2 ^ 36 := by
          rw [BitVec.toInt_eq_toNat_bmod, Int.bmod_def]; have := (n.signExtend 36).isLt; split <;> omega
        have e : (n.signExtend 36).toInt = n.toInt := BitVec.toInt_signExtend_of_le (by omega)
        rw [e] at this
        rw [Int.bmod_def, Int.natCast_mul, this]; omega
      rw [BitVec.toInt_add, e1, e2, e3, Int.bmod_def]; omega
    · cases h
  · cases h

theorem offsetclosure_ok (s : Spec) (j : Rtl) (k : Option (BitVec 32)) :
    Does code size (some 35) s (atExec code s (.offsetclosure k) j) (exec code s (.offsetclosure k)) := by
  cases k <;> simp only [exec, exec.operand] <;> split <;> first | trivial | (rename_i h; fixed 1; exact sibling_ok h)

theorem pushoffsetclosure_ok (s : Spec) (j : Rtl) (k : Option (BitVec 32)) :
    Does code size (some 35) s (atExec code s (.pushoffsetclosure k) j) (exec code s (.pushoffsetclosure k)) := by
  cases k <;> simp only [exec, exec.operand] <;> split <;>
    first | trivial | (rename_i h; fixed 1 <;> first | exact sibling_ok h | exact push_eq s)

/-! ### Globals -/

theorem getglobal_ok (s : Spec) (j : Rtl) : Does code size (some 35) s (atExec code s .getglobal j) (exec code s .getglobal) := by
  fixed 3
theorem pushgetglobal_ok (s : Spec) (j : Rtl) :
    Does code size (some 35) s (atExec code s .pushgetglobal j) (exec code s .pushgetglobal) := by
  fixed 2; exact push_eq s
theorem setglobal_ok (s : Spec) (j : Rtl) : Does code size (some 35) s (atExec code s .setglobal j) (exec code s .setglobal) := by
  fixed 1; exact (write_enc _ _ _).trans (by rw [← lay_one _ _ fun _ => s.accu])
theorem getglobalfield_ok (s : Spec) (j : Rtl) :
    Does code size (some 35) s (atExec code s .getglobalfield j) (exec code s .getglobalfield) := by
  simp only [exec]; split <;> first | trivial | (rename_i h; fixed 5; exact read_field h)
theorem pushgetglobalfield_ok (s : Spec) (j : Rtl) :
    Does code size (some 35) s (atExec code s .pushgetglobalfield j) (exec code s .pushgetglobalfield) := by
  simp only [exec]; split <;> first | trivial | (rename_i h; fixed 5 <;> first | exact read_field h | exact push_eq s)

theorem check_signals_ok (s : Spec) (j : Rtl) :
    Does code size (some 35) s (atExec code s .check_signals j) (exec code s .check_signals) := by fixed 1

/-! ### Calls and returns -/

/-- Entering the closure in accu: what S_HEAP_READ and S_APPLYn_SETPC do. -/
theorem enter_ok {t s' : Spec} (h : t.enter = .next s') : ∃ p, s' = { t with pc := p, env := t.accu } ∧
    Codeptr_val (encCell (t.heap (Heap_index_of_ptr (enc t.accu) + 1))) = p := by
  unfold Spec.enter at h
  split at h
  · rename_i p hf; cases h
    refine ⟨p, rfl, ?_⟩
    have := read_field hf
    rw [show (0 : BitVec 32).setWidth 18 = 0#18 from rfl, BitVec.add_zero] at this
    rw [this, Codeptr_val_enc]
  · cases h

/-- ... for goals about an outcome that may also be `stuck`. -/
theorem does_enter {b : Option Nat} {s t : Spec} {r : Rtl}
    (h : ∀ p, Codeptr_val (encCell (t.heap (Heap_index_of_ptr (enc t.accu) + 1))) = p →
      Does code size b s r (.next { t with pc := p, env := t.accu })) : Does code size b s r t.enter := by
  cases ht : t.enter with
  | next s' => obtain ⟨p, rfl, hp⟩ := enter_ok ht; exact h p hp
  | stuck => trivial
  | uncaught _ => unfold Spec.enter at ht; split at ht <;> cases ht
  | heapFull => unfold Spec.enter at ht; split at ht <;> cases ht

theorem push_retaddr_ok (s : Spec) (j : Rtl) :
    Does code size (some 35) s (atExec code s .push_retaddr j) (exec code s .push_retaddr) := by
  fixed 4
  refine frame3 s.stack (s.sp - 3) (s.sp - 2) (s.sp - 1) _ _ _ _ ?_ rfl (Val_int_extra _) (by bv_omega) (by bv_omega)
  show enc (.code _) = enc (.code _)
  congr 2; rw [target]; bv_omega

theorem apply_ok (s : Spec) (j : Rtl) : Does code size (some 35) s (atExec code s .apply j) (exec code s .apply) := by
  simp only [exec]; split
  · rename_i hn
    refine does_enter fun p hp => ?_
    fixed 4
    · exact hp
    · show (code (s.pc + 1) - 1).setWidth 8 = BitVec.ofNat 8 ((code (s.pc + 1)).toNat - 1)
      generalize code (s.pc + 1) = n at hn; bv_omega
  · trivial

theorem apply1_ok (s : Spec) (j : Rtl) : Does code size (some 35) s (atExec code s .apply1 j) (exec code s .apply1) := by
  refine does_enter fun p hp => ?_
  fixed 8
  · exact hp
  · exact frame4 s.stack (s.sp - 3) (s.sp - 2) (s.sp - 1) s.sp _ _ _ _ _ (congrArg (fun a => enc (s.stack a)) (BitVec.add_zero s.sp).symm) rfl rfl (Val_int_extra _)
      (by bv_omega) (by bv_omega) (by bv_omega)

theorem apply2_ok (s : Spec) (j : Rtl) : Does code size (some 35) s (atExec code s .apply2 j) (exec code s .apply2) := by
  refine does_enter fun p hp => ?_
  fixed 9
  · exact hp
  · exact frame5 s.stack (s.sp - 3) (s.sp - 2) (s.sp - 1) s.sp (s.sp + 1) _ _ _ _ _ _ (congrArg (fun a => enc (s.stack a)) (BitVec.add_zero s.sp).symm) rfl rfl rfl (Val_int_extra _)
      (by bv_omega) (by bv_omega) (by bv_omega) (by bv_omega)

theorem apply3_ok (s : Spec) (j : Rtl) : Does code size (some 35) s (atExec code s .apply3 j) (exec code s .apply3) := by
  refine does_enter fun p hp => ?_
  fixed 11
  · exact hp
  · refine frame6 s.stack (s.sp - 3) (s.sp - 2) (s.sp - 1) s.sp (s.sp + 1) (s.sp + 2) _ _ _ _ _ _ _ (congrArg (fun a => enc (s.stack a)) (BitVec.add_zero s.sp).symm) rfl ?_ rfl rfl
      (Val_int_extra _) (by bv_omega) (by bv_omega) (by bv_omega) (by bv_omega) (by bv_omega)
    -- the third argument is read after the first has been written, three words lower than sp
    show write (fun a => enc (s.stack a)) (s.sp - 3) _ (s.sp + 2) = enc (s.stack (s.sp + 2))
    have : s.sp + 2 ≠ s.sp - 3 := by bv_omega
    simp only [write, this, if_false]

theorem tail_sp (sp : BitVec 15) (slot n : BitVec 32) : sp + (slot - n).setWidth 15 = sp + slot.setWidth 15 - n.setWidth 15 := by bv_omega

/-- Where a tail call's outcome is not `stuck`. -/
theorem does_tailcall {b : Option Nat} {s : Spec} {r : Rtl} {n slot : BitVec 32}
    (h : 1 ≤ n.toNat → n.toNat ≤ slot.toNat → slot.toNat ≤ 2 ^ 15 → s.extra.toNat + n.toNat ≤ 256 →
      ∀ p, Codeptr_val (encCell (s.heap (Heap_index_of_ptr (enc s.accu) + 1))) = p →
      Does code size b s r (.next { s with
        pc := p, env := s.accu, sp := s.sp + (slot - n).setWidth 15, extra := BitVec.ofNat 8 (s.extra.toNat + n.toNat - 1)
        stack := lay s.stack (s.sp + (slot - n).setWidth 15) n.toNat fun i => s.stack (s.sp + BitVec.ofNat 15 i) })) :
    Does code size b s r (s.tailcall n slot) := by
  unfold Spec.tailcall
  split
  · rename_i hc; exact does_enter fun p hp => h hc.1 hc.2.1 hc.2.2.1 hc.2.2.2 p hp
  · trivial

theorem appterm1_ok (s : Spec) (j : Rtl) : Does code size (some 35) s (atExec code s .appterm1 j) (exec code s .appterm1) := by
  refine does_tailcall fun _ _ _ _ p hp => ?_
  have e : s.sp + (code (s.pc + 1) - 1).setWidth 15 = s.sp + (code (s.pc + 1)).setWidth 15 - 1 := tail_sp ..
  rw [e]
  fixed 6
  · exact hp
  · show s.extra = BitVec.ofNat 8 (s.extra.toNat + 1 - 1); simp
  · refine (write_enc _ _ _).trans ?_
    show _ = fun a => enc (lay s.stack (s.sp + (code (s.pc + 1)).setWidth 15 - 1) 1 (fun i => s.stack (s.sp + BitVec.ofNat 15 i)) a)
    rw [lay_one]; simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero]

theorem appterm2_ok (s : Spec) (j : Rtl) : Does code size (some 35) s (atExec code s .appterm2 j) (exec code s .appterm2) := by
  refine does_tailcall fun _ _ _ _ p hp => ?_
  have e : s.sp + (code (s.pc + 1) - 2).setWidth 15 = s.sp + (code (s.pc + 1)).setWidth 15 - 2 := tail_sp ..
  rw [e]
  fixed 10
  · exact hp
  · exact frame2 s.stack _ _ (fun i => s.stack (s.sp + BitVec.ofNat 15 i)) _ _ (congrArg (fun a => enc (s.stack a)) (BitVec.add_zero s.sp).symm) rfl rfl

theorem appterm3_ok (s : Spec) (j : Rtl) : Does code size (some 35) s (atExec code s .appterm3 j) (exec code s .appterm3) := by
  refine does_tailcall fun _ _ _ _ p hp => ?_
  have e : s.sp + (code (s.pc + 1) - 3).setWidth 15 = s.sp + (code (s.pc + 1)).setWidth 15 - 3 := tail_sp ..
  rw [e]
  fixed 13
  · exact hp
  · exact frame3 s.stack _ _ _ (fun i => s.stack (s.sp + BitVec.ofNat 15 i)) _ _ _ (congrArg (fun a => enc (s.stack a)) (BitVec.add_zero s.sp).symm) rfl rfl rfl rfl

/-- S_RETURN_READ_FRAME and S_RETURN_RESTORE, on the frame at sp + imm. -/
theorem return_frame {n : Nat} {b : Option Nat} (s t : Spec) (j : Rtl) (imm : BitVec 32) (hn : 7 ≤ n) (hb : ∀ k, b = some k → n ≤ k) :
    Does code size b s { rep t j with state := .RETURN_READ_FRAME, rd_phase := false, op_cycle_count := 0, imm := imm }
      (Spec.ret { t with sp := t.sp + imm.setWidth 15 }) := by
  unfold Spec.ret
  split
  · rename_i p x hp hx
    simp only at hp hx
    split
    · refine ⟨n, hb, .mono (m := 7) ?_ hn⟩
      norm; cycs 7
      finish
      · show Codeptr_val (enc (t.stack (t.sp + imm.setWidth 15))) = p
        rw [hp, Codeptr_val_enc]
      · show (Int_val (enc (t.stack (t.sp + imm.setWidth 15 + 2#15)))).setWidth 8 = x.setWidth 8
        rw [show (t.stack (t.sp + imm.setWidth 15 + 2#15)) = .int x from hx, Int_val_enc]
        rw [← BitVec.setWidth_setWidth_of_le (x.signExtend 32) (show 8 ≤ 31 by omega), trunc_sext]
    · trivial
  · trivial

/-- One more cycle in front. -/
theorem Does.step {k : Nat} {s : Spec} {r : Rtl} {o : Outcome} (hq : quiet r = true) (h : Does code size (some k) s (step r) o) :
    Does code size (some (k + 1)) s r o := by
  cases o with
  | stuck => trivial
  | _ => obtain ⟨n, b, h⟩ := h; exact ⟨n + 1, fun k' e => by cases e; have := b k rfl; omega, .step hq h⟩

theorem Does.mono {k l : Nat} {s : Spec} {r : Rtl} {o : Outcome} (h : Does code size (some k) s r o) (hl : k ≤ l) :
    Does code size (some l) s r o := by
  cases o with
  | stuck => trivial
  | _ => obtain ⟨n, b, h⟩ := h; exact ⟨n, fun k' e => by cases e; have := b k rfl; omega, h⟩

/-! ### Exceptions -/

theorem trap_enc (t : BitVec 15) : (t.setWidth 35 ++ 1#1 : BitVec 36) = enc (.int (t.setWidth 31)) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [enc_int_bit, BitVec.getLsbD_append]
  by_cases h : i = 0
  · subst h; rfl
  · rw [if_neg h, if_neg (by omega), BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth]
    by_cases h2 : i - 1 < 31
    · simp [h2, show i - 1 < 35 by omega]
    · simp [h2, show i - 1 < 35 by omega, BitVec.getLsbD_of_ge t (i - 1) (by omega)]
theorem trap_dec (t : BitVec 31) : (enc (.int t)).extractLsb' 1 15 = t.setWidth 15 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_extractLsb', enc_int_bit, BitVec.getLsbD_setWidth]
  simp [hi, show 1 + i ≠ 0 by omega]

theorem pushtrap_ok (s : Spec) (j : Rtl) : Does code size (some 35) s (atExec code s .pushtrap j) (exec code s .pushtrap) := by
  fixed 5
  refine frame4 s.stack (s.sp - 4) (s.sp - 3) (s.sp - 2) (s.sp - 1) _ _ _ _ _ ?_ (trap_enc _) rfl (Val_int_extra _) (by bv_omega) (by bv_omega) (by bv_omega)
  show enc (.code _) = enc (.code _)
  congr 2; rw [target]; bv_omega

theorem poptrap_ok (s : Spec) (j : Rtl) : Does code size (some 35) s (atExec code s .poptrap j) (exec code s .poptrap) := by
  simp only [exec]
  split
  · split
    · rename_i t h _; fixed 3
      show (enc (s.stack (s.sp + 1))).extractLsb' 1 15 = _; rw [h, trap_dec]
    · trivial
  · trivial

/-- From S_RAISE_ENTER, with the exception in accu. -/
theorem raise_from (s : Spec) (r : Rtl) (h : At .RAISE_ENTER s r) {b : Option Nat} (hb : ∀ k, b = some k → 5 ≤ k) {s0 : Spec} : Does code size b s0 r (Spec.raise s) := by
  obtain ⟨j, rfl⟩ := h
  unfold Spec.raise
  split
  · next ht =>
    refine ⟨1, fun k e => by have := hb k e; omega, Reach.step rfl ?_⟩
    norm; simp only [show (s.trap = 32767#15) = True from eq_true ht, if_true]
    finish
  · next ht =>
    split
    · split
      · next p t x h1 h2 h3 hx =>
        refine ⟨5, fun k e => hb k e, Reach.step rfl ?_⟩
        norm; simp only [show (s.trap = 32767#15) = False from eq_false ht, if_false]
        cycs 4
        finish
        · show Codeptr_val (enc (s.stack s.trap)) = p
          rw [h1, Codeptr_val_enc]
        · show (Int_val (enc (s.stack (s.trap + 3)))).setWidth 8 = x.setWidth 8
          rw [h3, Int_val_enc, ← BitVec.setWidth_setWidth_of_le (x.signExtend 32) (show 8 ≤ 31 by omega), trunc_sext]
        · show (enc (s.stack (s.trap + 1))).extractLsb' 1 15 = _
          rw [h2, trap_dec]
      · trivial
    · trivial

theorem raise_ok (s : Spec) (j : Rtl) : Does code size (some 35) s (atExec code s .raise j) (exec code s .raise) := by
  refine Does.mono (k := 6 + 1) (.step rfl ?_) (by omega)
  exact raise_from (b := some 6) { s with pc := s.pc + 1 } _ ⟨_, rfl⟩ (fun k e => by cases e; omega)

theorem return_ok (s : Spec) (j : Rtl) : Does code size (some 35) s (atExec code s .return j) (exec code s .return) := by
  simp only [exec]
  split
  · rename_i hx
    refine Does.mono (k := 7 + 1) (.step rfl ?_) (by omega)
    have h2 := return_frame (code := code) (size := size) (b := some 7) s { s with pc := s.pc + 2 }
      { j with opcode := .return, nvars := 0, offset := 0, alloc_wosize := 0, alloc_tag := 0 } (code (s.pc + 1)) (Nat.le_refl 7)
      (fun k e => by cases e; omega)
    norm; simp only [eq_true hx, not_true_eq_false, if_false]
    exact h2
  · rename_i hx
    refine does_enter fun p hp => ?_
    refine .next 4 (by omega) ?_
    norm
    refine Reach.step rfl ?_
    norm; simp only [hx, not_false_eq_true, if_true]
    cycs 3
    finish
    exact hp

end Vm
