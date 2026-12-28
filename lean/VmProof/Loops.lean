import VmProof.Ints
/-
APPTERM and RESTART: a word a time between the stack and itself, or a block and the stack.
-/
namespace Vm
set_option linter.unusedSimpArgs false
variable {code : Code} {size : Nat}

/-! A loop's invariant is `r = F i r`: the registers it fixes, with everything else as it happens to be. -/

theorem Does.loop {s s' : Spec} {r : Rtl} (n : Nat) (h : Reach code size n r (At .DONE s')) : Does code size none s r (.next s') :=
  ⟨n, (fun k e => by cases e), h⟩

/-! ### APPTERM -/

/-- The stack with words `k` .. `n-1` of the arguments copied up to `to`. -/
def copied (m : BitVec 15 → Value) (sp to : BitVec 15) (k n : Nat) : BitVec 15 → Value :=
  fun a => if k ≤ (a - to).toNat ∧ (a - to).toNat < n then m (sp + BitVec.ofNat 15 (a - to).toNat) else m a

theorem copied_none (m : BitVec 15 → Value) (sp to : BitVec 15) (n : Nat) : copied m sp to n n = m := by
  funext a; simp only [copied]; rw [if_neg (by omega)]

theorem copied_all (m : BitVec 15 → Value) (sp to : BitVec 15) (n : Nat) :
    copied m sp to 0 n = lay m to n (fun i => m (sp + BitVec.ofNat 15 i)) := by
  funext a; simp only [copied, lay, Nat.zero_le, true_and]

theorem copied_step (m : BitVec 15 → Value) (sp to : BitVec 15) (k n : Nat) (hk : k < n) (hn : n ≤ 2 ^ 15) :
    copied m sp to k n = write (copied m sp to (k + 1) n) (to + BitVec.ofNat 15 k) (m (sp + BitVec.ofNat 15 k)) := by
  funext a
  simp only [copied, write, ← sub_toNat a to k (by omega)]
  by_cases h : (a - to).toNat = k
  · simp only [h, if_true]; rw [if_pos (by omega)]
  · simp only [h, if_false]
    have : (k ≤ (a - to).toNat ∧ (a - to).toNat < n) ↔ (k + 1 ≤ (a - to).toNat ∧ (a - to).toNat < n) := by omega
    simp only [this]

/-- Going down, a word is read before anything is written over it. -/
theorem copied_read (m : BitVec 15 → Value) (sp d : BitVec 15) (k n : Nat) (hk : k < n) (hd : d.toNat + n ≤ 2 ^ 15) :
    copied m sp (sp + d) (k + 1) n (sp + BitVec.ofNat 15 k) = m (sp + BitVec.ofNat 15 k) := by
  simp only [copied]; rw [if_neg]
  have e : sp + BitVec.ofNat 15 k - (sp + d) = BitVec.ofNat 15 k - d := by bv_omega
  rw [e, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega

def copyF (s : Spec) (n slot : BitVec 32) (k : Nat) (j : Rtl) : Rtl :=
  { rep { s with pc := s.pc + 3, stack := copied s.stack s.sp (s.sp + (slot - n).setWidth 15) (k + 1) n.toNat } j with
    state := .APPTERM_COPY, rd_phase := false, imm := n, imm2 := slot, op_cycle_count := BitVec.ofNat 8 k }

theorem copy_loop (s : Spec) (n slot : BitVec 32) (p : BitVec 24) (h2 : n.toNat ≤ slot.toNat) (h3 : slot.toNat ≤ 2 ^ 15)
    (h4 : s.extra.toNat + n.toNat ≤ 256) (hp : Codeptr_val (encCell (s.heap (Heap_index_of_ptr (enc s.accu) + 1))) = p)
    (k : Nat) (hk : k < n.toNat) (r : Rtl) (hr : r = copyF s n slot k r) :
    Reach code size (2 * k + 5) r (At .DONE { s with
        pc := p, env := s.accu, sp := s.sp + (slot - n).setWidth 15, extra := BitVec.ofNat 8 (s.extra.toNat + n.toNat - 1)
        stack := lay s.stack (s.sp + (slot - n).setWidth 15) n.toNat fun i => s.stack (s.sp + BitVec.ofNat 15 i) }) := by
  have hd : ((slot - n).setWidth 15).toNat + n.toNat ≤ 2 ^ 15 := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_sub]; omega
  have hread : ∀ k, k < n.toNat → copied s.stack s.sp (s.sp + (slot - n).setWidth 15) (k + 1) n.toNat (s.sp + (BitVec.ofNat 8 k).setWidth 15)
      = s.stack (s.sp + BitVec.ofNat 15 k) := by
    intro k hk
    have e : (BitVec.ofNat 8 k).setWidth 15 = BitVec.ofNat 15 k := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
    rw [e, copied_read _ _ _ _ _ hk hd]
  have hwrite : ∀ k, k < n.toNat → write (fun a => enc (copied s.stack s.sp (s.sp + (slot - n).setWidth 15) (k + 1) n.toNat a))
      (s.sp + (slot - n).setWidth 15 + (BitVec.ofNat 8 k).setWidth 15) (enc (s.stack (s.sp + BitVec.ofNat 15 k)))
      = fun a => enc (copied s.stack s.sp (s.sp + (slot - n).setWidth 15) k n.toNat a) := by
    intro k hk
    have e : (BitVec.ofNat 8 k).setWidth 15 = BitVec.ofNat 15 k := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
    rw [write_enc, e, ← copied_step _ _ _ _ _ hk (by omega)]
  induction k generalizing r with
  | zero =>
    have hr0 := hread 0 hk; have hw0 := hwrite 0 hk
    rw [hr]; simp only [copyF, rep]
    cyc
    refine Reach.step rfl ?_
    norm at hr0 hw0 ⊢
    cycs 3
    finish
    · exact hp
    · show (s.extra.setWidth 32 + n - 1#32).setWidth 8 = BitVec.ofNat 8 (s.extra.toNat + n.toNat - 1)
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    · rw [hr0]; refine hw0.trans ?_
      rw [copied_all]
  | succ k ih =>
    have hr0 := hread (k + 1) hk; have hw0 := hwrite (k + 1) hk
    have hz : (BitVec.ofNat 8 (k + 1) = 0#8) = False := by
      refine eq_false fun e => ?_
      have := congrArg BitVec.toNat e; simp only [BitVec.toNat_ofNat] at this; omega
    have hdec : BitVec.ofNat 8 (k + 1) - 1#8 = BitVec.ofNat 8 k := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    rw [show 2 * (k + 1) + 5 = (2 * k + 5) + 1 + 1 from by omega]
    rw [hr]; simp only [copyF, rep]
    cyc
    refine Reach.step rfl ?_
    norm; simp only [hz, if_false, hr0, hw0, hdec]
    exact ih (by omega) _ rfl

theorem appterm_ok (s : Spec) (j : Rtl) : Does code size none s (atExec code s .appterm j) (exec code s .appterm) := by
  refine does_tailcall fun h1 h2 h3 h4 p hp => ?_
  generalize hn : code (s.pc + 1) = n at *
  generalize hs : code (s.pc + 2) = slot at *
  refine .loop (2 * (n.toNat - 1) + 5 + 1) ?_
  norm
  refine Reach.step rfl ?_
  norm at hn hs ⊢
  refine copy_loop s n slot p h2 h3 h4 hp (n.toNat - 1) (by omega) _ ?_
  have e : n.toNat - 1 + 1 = n.toNat := by omega
  have e2 : (n - 1#32).setWidth 8 = BitVec.ofNat 8 (n.toNat - 1) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  simp only [copyF, rep, hn, hs, e, e2, copied_none, BitVec.ofNat_eq_ofNat]

/-! ### RESTART -/

def restartF (s : Spec) (n : Nat) (f : Nat → Value) (i : Nat) (j : Rtl) : Rtl :=
  { rep { s with pc := s.pc + 1, sp := s.sp - BitVec.ofNat 15 n, stack := lay s.stack (s.sp - BitVec.ofNat 15 n) i f } j with
    state := .RESTART_ARG, rd_phase := false, restart_n := BitVec.ofNat 8 n, alloc_i := BitVec.ofNat 16 i }

theorem isVal_get {c : Cell} (h : c.isVal = true) : encCell c = enc c.get := by
  cases c <;> first | rfl | cases h

theorem restart_loop (s : Spec) (n : Nat) (a : BitVec 18) (hx : s.extra.toNat + n < 256) (he : s.env = .block a)
    (h3 : (s.heap (a + 3)).isVal = true) (hv : ∀ i, i < n → (s.heap (a + 4 + BitVec.ofNat 18 i)).isVal = true)
    (m i : Nat) (hm : i + m = n) (r : Rtl) (hr : r = restartF s n (fun i => (s.heap (a + 4 + BitVec.ofNat 18 i)).get) i r) :
    Reach code size (2 * m + 3) r (At .DONE { s with
        pc := s.pc + 1, sp := s.sp - BitVec.ofNat 15 n, env := (s.heap (a + 3)).get, extra := BitVec.ofNat 8 (s.extra.toNat + n)
        stack := lay s.stack (s.sp - BitVec.ofNat 15 n) n fun i => (s.heap (a + 4 + BitVec.ofNat 18 i)).get }) := by
  induction m generalizing i r with
  | zero =>
    obtain rfl : i = n := by omega
    have hc : (BitVec.ofNat 16 i = (BitVec.ofNat 8 i).setWidth 16) = True := by
      refine eq_true (BitVec.eq_of_toNat_eq ?_); simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
    rw [hr]; simp only [restartF, rep]
    refine Reach.step rfl ?_
    norm; simp only [hc, if_true]
    cycs 2
    finish
    · show encCell (s.heap (Heap_index_of_ptr (enc s.env) + 1#18 + 2#18)) = _
      rw [he, Heap_index_enc, show a + 1#18 + 2#18 = a + 3 from by bv_omega]; exact isVal_get h3
    · show s.extra + BitVec.ofNat 8 i = _
      bv_omega
  | succ m ih =>
    have hc : (BitVec.ofNat 16 i = (BitVec.ofNat 8 n).setWidth 16) = False := by
      refine eq_false fun e => ?_
      have := congrArg BitVec.toNat e; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this; omega
    have hrd : encCell (s.heap (Heap_index_of_ptr (enc s.env) + 1#18 + 3#18 + (BitVec.ofNat 16 i).setWidth 18))
        = enc (s.heap (a + 4 + BitVec.ofNat 18 i)).get := by
      rw [he, Heap_index_enc]
      have : a + 1#18 + 3#18 + (BitVec.ofNat 16 i).setWidth 18 = a + 4 + BitVec.ofNat 18 i := by bv_omega
      rw [this]; exact isVal_get (hv i (by omega))
    have hw : write (fun x => enc (lay s.stack (s.sp - BitVec.ofNat 15 n) i (fun i => (s.heap (a + 4 + BitVec.ofNat 18 i)).get) x))
        (s.sp - BitVec.ofNat 15 n + (BitVec.ofNat 16 i).setWidth 15) (enc (s.heap (a + 4 + BitVec.ofNat 18 i)).get)
        = fun x => enc (lay s.stack (s.sp - BitVec.ofNat 15 n) (i + 1) (fun i => (s.heap (a + 4 + BitVec.ofNat 18 i)).get) x) := by
      have e : (BitVec.ofNat 16 i).setWidth 15 = BitVec.ofNat 15 i := by bv_omega
      rw [write_enc, lay_succ _ _ _ _ (by omega), e]
    have hi : BitVec.ofNat 16 i + 1#16 = BitVec.ofNat 16 (i + 1) := by bv_omega
    rw [show 2 * (m + 1) + 3 = (2 * m + 3) + 1 + 1 from by omega]
    rw [hr]; simp only [restartF, rep]
    refine Reach.step rfl ?_
    norm; simp only [hc, if_false]
    refine Reach.step rfl ?_
    norm at hrd hw ⊢; simp only [hc, if_false, hrd, hw, hi]
    exact ih (i + 1) (by omega) _ rfl

theorem restart_ok (s : Spec) (j : Rtl) : Does code size none s (atExec code s .restart j) (exec code s .restart) := by
  simp only [exec]
  split
  · rename_i a he
    split
    · rename_i sz tag hh
      split
      · rename_i hc
        obtain ⟨c1, c2, c3, c4⟩ := hc
        have hv : ∀ i, i < sz.toNat - 3 → (s.heap (a + 4 + BitVec.ofNat 18 i)).isVal = true := by
          simpa [List.all_eq_true] using c4
        have hs : hdr_size (encCell (s.heap (Heap_index_of_ptr (enc s.env)))) = sz := by rw [he, Heap_index_enc, hh, hdr_size_enc]
        refine .loop (2 * (sz.toNat - 3) + 3 + 1 + 1 + 1) ?_
        norm; cycs 3
        refine restart_loop s (sz.toNat - 3) a c2 he c3 hv (sz.toNat - 3) 0 (by omega) _ ?_
        simp only [hs, restartF, rep, lay_zero]
        have e1 : (sz - 3#16).setWidth 15 = BitVec.ofNat 15 (sz.toNat - 3) := by bv_omega
        have e2 : (sz - 3#16).setWidth 8 = BitVec.ofNat 8 (sz.toNat - 3) := by bv_omega
        simp only [e1, e2, BitVec.ofNat_eq_ofNat]
      · trivial
    · trivial
  · trivial

end Vm
