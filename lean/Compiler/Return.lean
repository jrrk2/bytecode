import Compiler.Flow
/- Jumping into a function, and returning from one. -/
namespace Ml
open Vm St
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option autoImplicit false

variable {F : Mem} {σ τ : Spec} {W W' W0 : World} {σ0 : Spec} {μ : Store} {P : Nat → Spec → Prop} {k q : Nat}

theorem reset_wf (s : St) (h : ∀ it, it ∈ s.pending → it.pos < s.cp) (u : (s.pending.map (·.pos)).Nodup) : WF s.reset ∧ s.reset.tent = none ∧ s.reset.fz = s.cp ∧ s.reset.cp = s.cp := by
  refine ⟨⟨rfl, rfl, fun b h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h), h, u⟩, rfl, rfl, rfl⟩

/-- What RETURN n is in the end: itself after what is there, or in place of the POP j it took in. -/
theorem return_state {s : St} (w : WF s) (n : Nat) :
    ((s.emit 40).emit n = s.op2 40 n ∧ (∀ q, s.tent = some q → s.op = 9)) ∨
    ∃ q j : Nat, s.tent = some q ∧ s.fz = q ∧ s.op = 19 ∧ s.code (q + 1) = j ∧ ((s.emit 40).emit n).cp = q + 2 ∧ ((s.emit 40).emit n).code q = (40 : Nat) ∧
      ((s.emit 40).emit n).code (q + 1) = ((n + j : Nat) : Int) ∧ ∀ w, w < q → ((s.emit 40).emit n).code w = s.code w := by
  have e : ¬ s.pend > 0 := by rw [w.pend]; omega
  have plain : s.unpop 40 = s → ((s.emit 40).emit n) = s.op2 40 n := by
    intro u
    have e1 : s.emit 40 = s.op1 40 := by rw [emit, if_neg e, u]; simp [finished, op1, nops]
    rw [e1]; simp [emit, op1, nops, finished, done, w.ret, op2]
  cases w.tent with
  | none t f =>
    refine .inl ⟨plain ?_, fun q h => by rw [t] at h; cases h⟩
    unfold unpop; split
    · next q hq =>
      rw [if_neg]; rintro ⟨_, h1, h2, h3⟩; simp [St.tent, h1, h2, hq] at t
    · rfl
  | push q t f b o l e' c =>
    refine .inl ⟨plain ?_, fun _ _ => o⟩
    unfold unpop; rw [l]; simp [o]
  | pop q j t f b o l e' c d =>
    have u : s.unpop 40 = { s with retAdd := j, cp := q, last := s.prev, op := s.prevOp, prev := none, prevOp := 0 } := by
      unfold unpop; rw [l]; simp [o, b, e', d]
    have e1 : s.emit 40 = { s with code := upd s.code q 40, retAdd := j, cp := q + 1, last := some q, op := 40, prev := s.prev, prevOp := s.prevOp, pend := 1, nth := 0 } := by
      rw [emit, if_neg e, u]; simp [finished, nops]
    refine .inr ⟨q, j, t, f, o, d, ?_⟩
    rw [e1]
    by_cases hj : j = 0
    · subst hj
      refine ⟨by simp [emit, finished, done], ?_, ?_, fun w hw => ?_⟩ <;> simp only [emit, finished, done] <;> simp [upd]
      · omega
    · have h0 : 0 < j := by omega
      refine ⟨by simp [emit, finished, done, h0], ?_, ?_, fun w hw => ?_⟩ <;> simp only [emit, finished, done] <;> simp [upd, h0]
      · omega

theorem return_keeps {s : St} (w : WF s) (n : Nat) (v : Int) (hv : v = n) : s.fz ≤ ((s.emit 40).emit v).cp ∧ ∀ w, w < s.fz → ((s.emit 40).emit v).code w = s.code w := by
  subst hv
  have l := w.le
  rcases return_state w n with ⟨e, _⟩ | ⟨q, j, t, f, o, d, c, _, _, k⟩
  · rw [e]; exact ⟨by simp only [op2]; omega, fun x hx => by simp only [op2]; rw [upd_other (by omega), upd_other (by omega)]⟩
  · exact ⟨by omega, fun x hx => k x (by omega)⟩

/-- What RETURN does once its operand has been taken off the stack. -/
def _root_.Vm.Spec.back (s : Spec) : Outcome := if s.extra = 0#8 then s.ret else Spec.enter { s with extra := s.extra - 1 }

/-- RETURN n, which takes in a POP before it. -/
theorem return_ok {s : St} (w : WF s) (n : Nat) (v : Int) (hv : v = n) {x : Spec} (h : At s x σ)
    (a : ∀ w, s.fz ≤ w → w < ((s.emit 40).emit v).cp → F.get w = some (word (((s.emit 40).emit v).code w))) :
    (∃ k y, Go F k x y ∧ Full y) ∨ ∃ k y, Go F k x y ∧ Step F y (Spec.back { σ with sp := σ.sp + BitVec.ofNat 15 n }) := by
  subst hv
  have run : ∀ (y : Spec) (c j : Nat), y.pc = loc c → F.get c = some (word (40 : Nat)) → F.get (c + 1) = some (word j) →
      Step F y (Spec.back { y with sp := y.sp + BitVec.ofNat 15 j }) := by
    intro y c j h1 h2 h3
    have := step_loc (σ := y) h2 (op := .return) rfl
    rw [at_self h1] at this
    refine this.eq ?_
    simp only [exec, h1, loc_one, (F.of_get h3).1, word_nat15]; rfl
  have l := w.le
  rcases return_state w n with ⟨e, _⟩ | ⟨q, j, t, f, o, d, c, k1, k2, k⟩
  · rw [e] at a
    obtain ⟨k, g⟩ := settle (F := F) w h (fun v h1 h2 => by
      rw [a v h1 (by simp only [op2]; omega)]; simp only [op2]; rw [upd_other (by omega), upd_other (by omega)])
    refine .inr ⟨k, _, g, (run (σ.at s.cp) s.cp n rfl ?_ ?_).eq rfl⟩
    · rw [a _ l (by simp only [op2]; omega)]; simp only [op2]; rw [upd_other (by omega), upd_same]
    · rw [a _ (by omega) (by simp only [op2]; omega)]; simp only [op2, upd_same]
  · obtain ⟨rx, h⟩ := h
    simp only [t] at h
    have e2 := h.2
    simp only [St.eff, o, d, word_nat15] at e2
    refine .inr ⟨0, x, rfl, (run x q (n + j) h.1 (by rw [a q (by omega) (by omega), k1]) (by rw [a (q + 1) (by omega) (by omega), k2])).eq ?_⟩
    have hs : x.sp + BitVec.ofNat 15 (n + j) = x.sp + BitVec.ofNat 15 j + BitVec.ofNat 15 n := by rw [Nat.add_comm, BitVec.ofNat_add, BitVec.add_assoc]
    have := congrArg (fun s : Spec => Spec.back ({ s with sp := s.sp + BitVec.ofNat 15 n } : Spec)) e2
    rw [hs]; exact this.symm

/-! ### Collections -/

theorem scanned_clos : scanned closureTag ∧ closureTag ≠ infixTag := by decide

/-- An instruction that needs memory: if there is not enough, the collector runs, and the instruction is tried again. -/
theorem Must.collect (O : Ok F W μ σ) (full : Step F σ .heapFull)
    (g : ∀ W' σ', Ok F W' μ σ' → Kept 0 W σ W' σ' → Carry W σ.accu W' σ'.accu → σ'.pc = σ.pc → σ'.step F.code ≠ .heapFull → ∃ u, Step F σ' (.next u) ∧ Must F P (k + 1) u) : Must F P k σ := by
  have key : ∀ s' L, Moved σ s' (F.half σ) (F.to σ) L → s'.step F.code ≠ .heapFull → ∃ u, Step F s' (.next u) ∧ Must F P (k + 1) u := fun s' L M h => by
    obtain ⟨W', O', c1, c2, c3⟩ := moved_ok O M
    exact g W' s' O' ⟨by rw [M.sp]; rfl, M.extra, c2, c3, M.trap⟩ c1 M.pc h
  refine .gc full O.fit ⟨_, O.snd⟩ (fun s' L M h => (key s' L M h).imp fun _ h => h.1) fun s' L u M h st => ?_
  obtain ⟨u', st', m⟩ := key s' L M h
  have := st.2.symm.trans st'.2; cases this; exact m

/-! ### Into a function -/

theorem not_fn {v : Val} (h : ¬ NotFn v) : (∃ c : Fn, v = c.val) ∨ ∃ (c : Fn) (had : List Val), v = c.part had := by
  cases v with
  | clo Γ ps b ρ grp => exact .inl ⟨⟨Γ, ps, b, ρ, grp⟩, rfl⟩
  | pap Γ ps b ρ grp had => exact .inr ⟨⟨Γ, ps, b, ρ, grp⟩, had, rfl⟩
  | _ => exact absurd trivial h

/-- The jump into the function in the accumulator, with `args` on the stack. -/
theorem enter_ok (O : Ok F W μ σ) {v : Val} (r : VR W v σ.accu) {args : List Val} (ex : σ.extra.toNat + 1 = args.length) (sl : Slots W σ σ.sp.toNat args) :
    NotFn v ∨ ∃ p, σ.enter = .next { σ with pc := p, env := σ.accu } ∧ Ok F W μ { σ with pc := p, env := σ.accu } ∧ Enters W v args σ.sp.toNat { σ with pc := p, env := σ.accu } := by
  by_cases h : NotFn v
  · exact .inl h
  have fld : ∀ {a : BitVec 18} {p : BitVec 24}, σ.accu = .block a → σ.heap (cellAt a 0) = .val (.code p) → σ.enter = .next { σ with pc := p, env := σ.accu } := by
    intro a p e g
    have := field_cell (i := 0) g
    simp only [Spec.enter, e]
    rw [show (0 : BitVec 32) = word (0 : Nat) from rfl, this]
  have ok : ∀ p, Ok F W μ { σ with pc := p, env := σ.accu } := fun p => O.regs rfl rfl rfl rfl O.accu O.accu fun i h h' => O.stk h h'
  rcases not_fn h with ⟨c, rfl⟩ | ⟨c, had, rfl⟩
  · obtain ⟨a, q, caps, e, o⟩ := r
    have m := (O.mem a _ o).2.2.2.1
    exact .inr ⟨_, fld e m, ok _, .direct c [] q caps a (by simp [Fn.with]) e o rfl rfl (by simpa using ex) (.inr rfl) (by simp only [List.nil_append]; exact sl)⟩
  · obtain ⟨a, q, caps, e, o⟩ := r
    have m := (O.mem a _ o).2.2.2.1
    exact .inr ⟨_, fld e m, ok _, .waits c had q caps a rfl e o rfl rfl ex sl⟩

/-! ### Back to the caller -/

/-- With the result in the accumulator and the function's own locals gone: to the return frame; or on, with the arguments left over. -/
theorem back_ok {bs : List Val} {v : Val} (O : Ok F W μ σ) (T : Tail W0 σ0 q bs [] W σ) (r : VR W v σ.accu) :
    (bs ≠ [] ∧ NotFn v) ∨ ∃ y, Spec.back σ = .next y ∧ Post F W0 σ0 q bs (.ret v) μ y := by
  obtain ⟨p, en, x, fr⟩ := T.frame
  have hs : σ.sp.toNat = q := T.sp
  have hr := fr.room
  cases bs with
  | nil =>
    right
    have hx : σ.extra = 0#8 := BitVec.eq_of_toNat_eq T.extra
    have b := T.below
    simp only [List.length_nil, Nat.add_zero] at b fr hr
    have g1 := b q (Nat.le_refl _) (by omega)
    have g2 := b (q + 1) (by omega) (by omega)
    have g3 := b (q + 2) (by omega) (by omega)
    rw [fr.code] at g1; rw [fr.env] at g2; rw [fr.extra.1] at g3
    have e1 : σ.stack σ.sp = .code p := by rw [← slot_of σ.sp, hs]; exact g1
    have e2 : σ.sp + 1 = slot (q + 1) := by rw [← hs, slot_sp]; rfl
    have e3 : σ.sp + 2 = slot (q + 2) := by rw [← hs, slot_sp]; rfl
    have e4 : (σ.sp + 3).toNat = q + 3 := by have := add_nat (a := σ.sp) (k := 3) (by omega); rw [hs] at this; exact this
    refine ⟨{ σ with pc := p, env := σ.stack (σ.sp + 1), extra := x.setWidth 8, sp := σ.sp + 3 }, ?_, ?_⟩
    · have e3' : σ.stack (σ.sp + 2) = .int x := by rw [e3]; exact g3
      simp only [Spec.back, if_pos hx, Spec.ret, e1, e3', if_pos fr.extra.2]
    · rw [Post.ret]; rw [if_pos rfl]
      refine ⟨W, p, en, x, O.regs rfl rfl rfl rfl O.accu ?_ (fun i h h' => O.stk (by rw [show ({ σ with pc := p, env := σ.stack (σ.sp + 1), extra := x.setWidth 8, sp := σ.sp + 3 } : Spec).sp.toNat = q + 3 from e4] at h; omega) h'),
        r, fr, rfl, ?_, rfl, e4, fun i h1 h2 => b i (by omega) h2, T.trap⟩
      · show G F W σ (σ.stack (σ.sp + 1)); rw [e2]; exact O.stk (by omega) (by omega)
      · show Carry W0 en W (σ.stack (σ.sp + 1)); rw [e2]; exact g2
  | cons b0 br =>
    have hx : σ.extra.toNat = br.length + 1 := T.extra
    have hx' : σ.extra ≠ 0#8 := fun h => by rw [h] at hx; simp at hx
    have O' : Ok F W μ { σ with extra := σ.extra - 1 } := O.regs rfl rfl rfl rfl O.accu O.env fun i h h' => O.stk h h'
    have hn : (σ.extra - 1).toNat = br.length := by have := σ.extra.isLt; rw [BitVec.toNat_sub]; simp; omega
    rcases enter_ok (σ := { σ with extra := σ.extra - 1 }) O' r (args := b0 :: br) (by simp only [hn, List.length_cons]) (by show Slots W σ σ.sp.toNat _; rw [hs]; exact T.args) with h | ⟨p, e, o, en⟩
    · exact .inl ⟨by simp, h⟩
    · right
      refine ⟨_, by simp only [Spec.back, if_neg hx']; exact e, ?_⟩
      rw [Post.ret]; rw [if_neg (by simp)]
      refine .inr ⟨W, o, ?_, T.below, T.trap⟩
      rw [show ({ σ with extra := σ.extra - 1 } : Spec).sp.toNat = q from hs] at en; exact en

/-- RETURN at the end of a function's body. -/
theorem Must.return {t : St} (w : WF t) {n : Nat} {env : List String} (hn : env.length = n) {bs : List Val} {v : Val} {x : Spec} (h : At t x σ) (O : Ok F W μ σ)
    (T : Tail W0 σ0 q bs env W σ) (r : VR W v σ.accu) (ag : AgreeH F ((t.emit 40).emit n) t.fz ((t.emit 40).emit n).cp)
    (g : ∀ j y, k ≤ j → Post F W0 σ0 q bs (.ret v) μ y → Must F P j y) : Must F P k x := by
  have ag' := ag.words fun it hi => w.holes it (by simpa using hi)
  obtain ⟨p, en, x', fr⟩ := T.frame
  have hr := fr.room; have hs := T.sp
  have en : (σ.sp + BitVec.ofNat 15 n).toNat = q := by rw [add_nat (by omega)]; omega
  have O' : Ok F W μ { σ with sp := σ.sp + BitVec.ofNat 15 n } := O.up O.accu (by omega)
  have T' : Tail W0 σ0 q bs [] W { σ with sp := σ.sp + BitVec.ofNat 15 n } := ⟨en, T.extra, T.args, T.below, T.frame, T.trap⟩
  rcases return_ok w n n rfl h ag' with ⟨j, y, g1, f⟩ | ⟨j, y, g1, st⟩
  · exact g1.must (.full f)
  · refine g1.must ?_
    rcases back_ok O' T' r with h | ⟨z, e, h⟩
    · exact g _ y (by omega) (by rw [Post.ret]; rw [if_neg h.1]; exact .inl h.2)
    · exact .step (st.eq e) (g _ _ (by omega) h)

end Ml
