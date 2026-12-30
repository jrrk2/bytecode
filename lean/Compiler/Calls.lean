import Compiler.Apply
/- Calls: the arguments, and the instructions that jump into a function. -/
namespace Ml
open Vm St
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option autoImplicit false
attribute [local irreducible] St.emit

variable {F : Mem} {σ τ υ : Spec} {W W' W0 : World} {σ0 : Spec} {μ : Store} {P : Nat → Spec → Prop} {k q N : Nat} {ap : Val → List Val → Store → Res}


/-- The code generator is right about the arguments of a call. -/
def ArgsOk (F : Mem) (ap : Val → List Val → Store → Res) (N : Nat) (args : List Expr) : Prop :=
  ∀ (Γ : Ctx) (cap : List String) (env : List String) (s t : St), compArgs Γ cap env args s = some t → WF s → AgreeH F t s.fz t.fz → Items F Γ t s.fz →
  ∀ (W : World) (x σ : Spec) (ρ : Locals) (μ : Store) (k : Nat) (P : Nat → Spec → Prop) (Q : Ans → Store → Spec → Prop) (κ : List Val → Store → Res),
    At s x σ → Ok F W μ σ → EnvOk W σ env cap ρ (UsesArgs args) → Passes F W σ Q → Ends F P N Q k (evalArgs ap N Γ args ρ μ κ) →
    (∀ vs μ' W' τ y j, k ≤ j → vs.length = args.length → At t y τ → Ok F W' μ' τ → Kept args.length W σ W' τ → Slots W' τ τ.sp.toNat vs → Ends F P N Q j (κ vs μ') → Must F P j y) →
    Must F P k x

theorem Slots.push {vs : List Val} {v : Val} (h : Slots W σ σ.sp.toNat vs) (r : VR W v σ.accu) (p : 0 < σ.sp.toNat) (l : σ.sp.toNat + vs.length ≤ 2 ^ 15) :
    Slots W σ.push σ.push.sp.toNat (v :: vs) := by
  intro i u hu
  cases i with
  | zero => cases hu; rw [Nat.add_zero, push_top]; exact r
  | succ i =>
    have hu : vs[i]? = some u := hu
    have := (List.getElem?_eq_some_iff.mp hu).1
    have e : σ.push.sp.toNat = σ.sp.toNat - 1 := sub_one' p
    rw [e, show σ.sp.toNat - 1 + (i + 1) = σ.sp.toNat + i by omega, push_old p (by omega) (by omega)]; exact h i u hu

theorem args_nil : ArgsOk F ap N [] := by
  intro Γ cap env s t h w ag it W x σ ρ μ k P Q κ hx O E X D g
  simp only [compArgs] at h; cases h
  simp only [evalArgs] at D
  exact g [] μ W σ x k (Nat.le_refl _) rfl hx O (.refl _ _) (fun i v h => by simp at h) D

theorem args_cons {a : Expr} {r : List Expr} (ha : Correct F ap N a) (hr : ArgsOk F ap N r) : ArgsOk F ap N (a :: r) := by
  intro Γ cap env s t h w ag it W x σ ρ μ k P Q κ hx O E X D g
  simp only [compArgs, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨s1, h1, s2, h2, h3⟩ := h; cases h3
  have x1 := compArgs_ext r h1 w
  have x2 := comp_ext a h2 x1.wf
  have x3 := (push_ext x2.wf).1
  simp only [evalArgs] at D
  have hl := E.len
  refine hr Γ cap env s s1 h1 w (ag.left (x2.trans x3)) (it.left (x2.trans x3)) W x σ ρ μ k P Q _ hx O (E.sub fun x h => .inr h) X D fun vs μ1 W1 τ y j hj l1 hy O1 kp sl D => ?_
  refine ha Γ cap false _ s1 s2 h2 x1.wf ((ag.right x1.le).left x3) ((it.right x1.le).left x3) W1 y τ ρ μ1 j P Q hy O1 ((E.sub fun x h => .inl h).kept kp) .no
    (D.bind (fun v μ2 j2 y2 hj2 hy2 D => ?_) (X.fin kp))
  rcases hy2 with ⟨W2, υ, hy2, rv, kq, O2⟩ | ⟨h, _⟩
  case inr => cases h
  have hs1 := kp.sp; have hs2 := kq.sp
  refine Must.push x2.wf (Ext.refl x3.wf) ((ag.right x1.le).right x2.le) hy2 fun j3 y3 hj3 rm hy3 => ?_
  have p : 0 < υ.sp.toNat := by have rm : 256 ≤ υ.sp.toNat := rm; omega
  refine g (v :: vs) μ2 W2 υ.push y3 j3 (by omega) (by simp [l1]) hy3 (O2.push p) (by have := (kp.trans kq).trans (Kept.push (W := W2) p); exact this) ?_ (D.later (by omega))
  refine Slots.push ?_ rv p (by omega)
  rw [show υ.sp.toNat = τ.sp.toNat by omega]
  exact sl.kept kq (Nat.le_refl _) (by omega)

/-! ### Jumping in -/

theorem call_in (A : ApOk F ap N) (S : Strict ap) {v : Val} {vs bs : List Val} {s : Spec} (O : Ok F W μ υ) (r : VR W v υ.accu) (ne : vs ≠ []) (ex : υ.extra.toNat + 1 = vs.length + bs.length)
    (sl : Slots W υ υ.sp.toNat (vs ++ bs)) (bl : Below W0 σ0 (υ.sp.toNat + vs.length + bs.length) W υ) (fr : ∃ p en x, Frame σ0 (υ.sp.toNat + vs.length + bs.length) p en x)
    (tr : υ.trap = σ0.trap) (st : Step F s υ.enter) (D : Ends F P (N + 1) (Post F W0 σ0 (υ.sp.toNat + vs.length) bs) k (ap v vs μ)) : Must F P k s := by
  rcases enter_ok O r (args := vs ++ bs) (by simpa using ex) sl with h | ⟨p, e, O', en⟩
  · rw [S v vs μ h ne] at D; exact D.elim
  · refine .step (st.eq e) (A v vs bs _ υ.sp.toNat W μ W0 σ0 P (k + 1) ne (.inr ⟨en, O', bl, fr, tr⟩) (D.mono (by omega) (by omega)))

/-- APPTERM n: the arguments move up over the locals. -/
theorem tailcall_ok (A : ApOk F ap N) (S : Strict ap) {v : Val} {vs bs : List Val} {env : List String} {c n m : Nat} {op : Op} (hd : ∃ i, F.get c = some (word (i : Nat)) ∧ decode ((word i).setWidth 8) = some op)
    (hop : op = .appterm ∨ op = .appterm1 ∨ op = .appterm2 ∨ op = .appterm3)
    (he : exec F.code (τ.at c) op = (τ.at c).tailcall (word n) (word m)) (hn : n = vs.length) (hm : m = n + env.length) (hn' : n < 256)
    (O : Ok F W μ τ) (r : VR W v τ.accu) (ne : vs ≠ []) (sl : Slots W τ τ.sp.toNat vs) (T : Tail W0 σ0 q bs (List.replicate n "" ++ env) W τ)
    (D : Ends F P (N + 1) (Post F W0 σ0 q bs) k (ap v vs μ)) : Must F P k (τ.at c) := by
  have hv : 0 < vs.length := List.length_pos_iff.mpr ne
  obtain ⟨p, en', x, fr⟩ := T.frame
  have hr := fr.room; have hq := T.sp; have hx := T.extra
  simp only [List.length_append, List.length_replicate] at hq
  obtain ⟨i, g1, g2⟩ := hd
  have S1 := (step_loc (σ := τ) g1 g2).eq he
  have w1 : (word n).toNat = n := word_nat (by omega)
  have w2 : (word m).toNat = m := word_nat (by omega)
  have hsub : ((word m - word n).setWidth 15) = BitVec.ofNat 15 env.length := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_sub, w1, w2, BitVec.toNat_ofNat]; omega
  by_cases cr : τ.extra.toNat + n ≤ 256
  · have hsp : (τ.sp + BitVec.ofNat 15 env.length).toNat = τ.sp.toNat + env.length := add_nat (by omega)
    have e1 : ∀ i, i < n → lay τ.stack (τ.sp + BitVec.ofNat 15 env.length) n (fun i => τ.stack (τ.sp + BitVec.ofNat 15 i)) (slot (τ.sp.toNat + env.length + i)) = τ.stack (slot (τ.sp.toNat + i)) := fun i hi => by
      have : (slot (τ.sp.toNat + env.length + i) - (τ.sp + BitVec.ofNat 15 env.length)).toNat = i := by rw [BitVec.toNat_sub, hsp, slot_nat (by omega)]; omega
      unfold lay; rw [this, if_pos hi, slot_sp]
    have e2 : ∀ i, q ≤ i → i < 2 ^ 15 → lay τ.stack (τ.sp + BitVec.ofNat 15 env.length) n (fun i => τ.stack (τ.sp + BitVec.ofNat 15 i)) (slot i) = τ.stack (slot i) := fun i h h' => by
      unfold lay; rw [if_neg]; rw [BitVec.toNat_sub, hsp, slot_nat h']; omega
    generalize hL : lay τ.stack (τ.sp + BitVec.ofNat 15 env.length) n (fun i => τ.stack (τ.sp + BitVec.ofNat 15 i)) = L at e1 e2
    have hex : (BitVec.ofNat 8 (τ.extra.toNat + n - 1)).toNat = τ.extra.toNat + n - 1 := by rw [BitVec.toNat_ofNat]; omega
    have hq2 : τ.sp.toNat + env.length + vs.length = q := by omega
    refine call_in (υ := { τ with pc := loc c, sp := τ.sp + BitVec.ofNat 15 env.length, extra := BitVec.ofNat 8 (τ.extra.toNat + n - 1), stack := L }) A S (W := W) (W0 := W0) (σ0 := σ0) (v := v) (vs := vs) (bs := bs)
      (O.regs rfl rfl rfl rfl O.accu O.env fun i h h' => ?_) r ne (by show (BitVec.ofNat 8 (τ.extra.toNat + n - 1)).toNat + 1 = _; omega) (fun i u hu => ?_) ?_ ?_ T.trap (S1.eq ?_) ?_
    · have h : (τ.sp + BitVec.ofNat 15 env.length).toNat ≤ i := h
      show G F W τ (L (slot i))
      by_cases c1 : i < q
      · have := e1 (i - (τ.sp.toNat + env.length)) (by omega)
        rw [show τ.sp.toNat + env.length + (i - (τ.sp.toNat + env.length)) = i by omega] at this
        rw [this]; exact O.stk (by omega) (by omega)
      · rw [e2 i (by omega) (by omega)]; exact O.stk (by omega) h'
    · show VR W u (L (slot ((τ.sp + BitVec.ofNat 15 env.length).toNat + i)))
      rw [hsp]
      by_cases c1 : i < vs.length
      · rw [List.getElem?_append_left c1] at hu
        rw [e1 i (by omega)]; exact sl i u hu
      · rw [List.getElem?_append_right (by omega)] at hu
        have := (List.getElem?_eq_some_iff.mp hu).1
        rw [e2 _ (by omega) (by omega), show τ.sp.toNat + env.length + i = q + (i - vs.length) by omega]; exact T.args _ u hu
    · show Below W0 σ0 ((τ.sp + BitVec.ofNat 15 env.length).toNat + vs.length + bs.length) W _
      rw [hsp, hq2]; intro i h1 h2
      show Carry _ _ _ (L (slot i)); rw [e2 i (by omega) (by omega)]; exact T.below i h1 h2
    · show ∃ p en x, Frame σ0 ((τ.sp + BitVec.ofNat 15 env.length).toNat + vs.length + bs.length) p en x
      rw [hsp, hq2]; exact ⟨p, en', x, fr⟩
    · unfold Spec.tailcall
      rw [if_pos ⟨by omega, by omega, by omega, by rw [w1]; exact cr⟩]
      simp only [hsub, w1]
      rw [← hL]; rfl
    · show Ends F P (N + 1) (Post F W0 σ0 ((τ.sp + BitVec.ofNat 15 env.length).toNat + vs.length) bs) k _
      rw [hsp, hq2]; exact D
  · refine .crowded ⟨by show 0 < τ.extra.toNat; omega, S1.eq ?_, op, ?_, by rcases hop with h | h | h | h <;> simp [h]⟩
    · unfold Spec.tailcall; rw [if_neg]; rw [w1]; exact fun h => cr h.2.2.2
    · rw [at_pc, (F.of_get g1).1]; exact g2

/-! ### Calls that come back -/

theorem Ends.or_full {Q Q' : Ans → Store → Spec → Prop} {r : Res} (h : Ends F P N Q k r) (g : ∀ v μ y, Q' v μ y → Q v μ y ∨ Full y) : Ends F P N Q' k r := by
  cases r with
  | val v μ => exact fun j y hj hq => (g _ μ y hq).elim (h j y hj) .full
  | raised v μ => exact fun j y hj hq => (g _ μ y hq).elim (h j y hj) .full
  | timeout => exact h
  | wrong => exact h

/-- The function has returned to the frame that the call made. -/
theorem came_back {t : St} {c' : Nat} {W1 : World} {σ : Spec} {en : Value} {x : BitVec 31} {a : Ans} {y : Spec} (hn : t.tent = none) (hc : t.cp = c') (fr : Frame υ q (loc c') en x)
    (h : Post F W υ q [] a μ y) (hs : q + 3 = σ.sp.toNat) (hx : x.setWidth 8 = σ.extra) (he : Carry W1 σ.env W en)
    (hb : ∀ i, σ.sp.toNat ≤ i → i < 2 ^ 15 - 1 → Carry W1 (σ.stack (slot i)) W (υ.stack (slot i))) (ht : υ.trap = σ.trap) : Norm F 0 t W1 σ a μ y ∨ Full y := by
  cases a with
  | exn v => exact .inl (Raised.base h ht (by simp; omega) hb)
  | ret v =>
  rw [Post.ret, if_pos rfl] at h
  obtain ⟨W', p, en', x', O, r, fr', pc, ce, ex, sp, bl, tr⟩ := h
  have h1 := fr'.code; rw [fr.code] at h1; cases h1
  have h2 := fr'.env; rw [fr.env] at h2; subst h2
  have h3 := fr'.extra.1; rw [fr.extra.1] at h3; cases h3
  rcases room_or y with rm | f
  · refine .inl ⟨W', y, (at_none hn).2 ⟨by rw [hc, at_self pc], rm⟩, r, ⟨by omega, ex.trans hx, he.trans ce, fun i h1 h2 => (hb i h1 h2).trans (bl i (by omega) h2), tr.trans ht⟩, O⟩
  · exact .inr f

/-- APPLY1, APPLY2, APPLY3, which make the return frame. -/
theorem call_small (A : ApOk F ap N) (S : Strict ap) {v : Val} {vs : List Val} {c n : Nat} {t : St} {W1 : World} {σ : Spec} (h1 : 1 ≤ n) (h3 : n ≤ 3) (hc : F.get c = some (word (32 + n : Nat)))
    (hn : n = vs.length) (tn : t.tent = none) (tc : t.cp = c + 1) (rm : Room τ) (O : Ok F W μ τ) (r : VR W v τ.accu) (sl : Slots W τ τ.sp.toNat vs) (kp : Kept n W1 σ W τ)
    (hl : σ.sp.toNat < 2 ^ 15) (D : Ends F P (N + 1) (Norm F 0 t W1 σ) k (ap v vs μ)) : Must F P k (τ.at c) := by
  have rm : 256 ≤ τ.sp.toNat := rm
  have hs := kp.sp
  have S1 : Step F (τ.at c) ((τ.at c).call (loc (c + 1)) n) := by
    have : n = 1 ∨ n = 2 ∨ n = 3 := by omega
    rcases this with rfl | rfl | rfl <;> exact (step_loc hc rfl).eq (by simp only [exec, at_pc, loc_one])
  have hsp : (τ.sp - 3).toNat = τ.sp.toNat - 3 := by rw [BitVec.toNat_sub]; have := τ.sp.isLt; show (2 ^ 15 - 3 + _) % _ = _; omega
  have ly : ∀ j, j < n + 3 → ∀ f : Nat → Value, lay τ.stack (τ.sp - 3) (n + 3) f (slot (τ.sp.toNat - 3 + j)) = f j := fun j hj f => by
    have : (slot (τ.sp.toNat - 3 + j) - (τ.sp - 3)).toNat = j := by rw [BitVec.toNat_sub, hsp, slot_nat (by omega)]; omega
    unfold lay; rw [this, if_pos hj]
  have lo : ∀ i, τ.sp.toNat + n ≤ i → i < 2 ^ 15 → ∀ f : Nat → Value, lay τ.stack (τ.sp - 3) (n + 3) f (slot i) = τ.stack (slot i) := fun i h h' f => by
    unfold lay; rw [if_neg]; rw [BitVec.toNat_sub, hsp, slot_nat h']; omega
  have al : ((List.range n).map fun i => τ.stack (τ.sp + BitVec.ofNat 15 i)).length = n := by simp
  have f1 : ∀ i, i < n → ofList (((List.range n).map fun i => τ.stack (τ.sp + BitVec.ofNat 15 i)) ++ [.code (loc (c + 1)), τ.env, .int (τ.extra.setWidth 31)]) i = τ.stack (slot (τ.sp.toNat + i)) := fun i hi => by
    unfold ofList; rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]; simp [hi, slot_sp]
  have f2 : ∀ i, ofList (((List.range n).map fun i => τ.stack (τ.sp + BitVec.ofNat 15 i)) ++ [.code (loc (c + 1)), τ.env, .int (τ.extra.setWidth 31)]) (n + i) =
      ofList [.code (loc (c + 1)), τ.env, .int (τ.extra.setWidth 31)] i := fun i => by
    unfold ofList; rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), al, Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD]
  generalize hf : ofList (((List.range n).map fun i => τ.stack (τ.sp + BitVec.ofNat 15 i)) ++ [.code (loc (c + 1)), τ.env, .int (τ.extra.setWidth 31)]) = f at f1 f2
  have ly := fun j hj => ly j hj f
  have lo := fun i h h' => lo i h h' f
  generalize hL : lay τ.stack (τ.sp - 3) (n + 3) f = L at ly lo
  have hx : (BitVec.ofNat 8 (n - 1)).toNat = n - 1 := by rw [BitVec.toNat_ofNat]; omega
  have fr : Frame { τ with pc := loc c, sp := τ.sp - 3, extra := BitVec.ofNat 8 (n - 1), stack := L } (τ.sp.toNat - 3 + n) (loc (c + 1)) τ.env (τ.extra.setWidth 31) := by
    refine ⟨?_, ?_, ⟨?_, ?_⟩, by omega⟩
    · show L _ = _; rw [ly n (by omega)]; exact f2 0
    · show L _ = _; rw [Nat.add_assoc, ly (n + 1) (by omega)]; exact f2 1
    · show L _ = _; rw [Nat.add_assoc, ly (n + 2) (by omega)]; exact f2 2
    · have := τ.extra.isLt; rw [BitVec.toNat_setWidth]; omega
  refine call_in (υ := { τ with pc := loc c, sp := τ.sp - 3, extra := BitVec.ofNat 8 (n - 1), stack := L }) A S (W := W) (W0 := W)
    (σ0 := { τ with pc := loc c, sp := τ.sp - 3, extra := BitVec.ofNat 8 (n - 1), stack := L }) (v := v) (vs := vs) (bs := [])
    (O.regs rfl rfl rfl rfl O.accu O.env fun i h h' => ?_) r (by rintro rfl; simp at hn; omega) (by show (BitVec.ofNat 8 (n - 1)).toNat + 1 = _; simp; omega) (fun i u hu => ?_)
    (fun i _ _ => .refl _ _) ⟨loc (c + 1), τ.env, τ.extra.setWidth 31, ?_⟩ rfl (S1.eq ?_) ?_
  · have h : (τ.sp - 3).toNat ≤ i := h
    show G F W τ (L (slot i))
    by_cases c1 : i < τ.sp.toNat + n
    · have e := ly (i - (τ.sp.toNat - 3)) (by omega)
      rw [show τ.sp.toNat - 3 + (i - (τ.sp.toNat - 3)) = i by omega] at e
      rw [e]
      by_cases c2 : i - (τ.sp.toNat - 3) < n
      · rw [f1 _ c2]; exact O.stk (by omega) (by omega)
      · have : i - (τ.sp.toNat - 3) = n + 0 ∨ i - (τ.sp.toNat - 3) = n + 1 ∨ i - (τ.sp.toNat - 3) = n + 2 := by omega
        rcases this with e | e | e <;> rw [e, f2]
        · exact G.code _
        · exact O.env
        · exact G.int _
    · rw [lo i (by omega) (by omega)]; exact O.stk (by omega) h'
  · rw [List.append_nil] at hu
    have := (List.getElem?_eq_some_iff.mp hu).1
    show VR W u (L (slot ((τ.sp - 3).toNat + i)))
    rw [hsp, ly i (by omega), f1 i (by omega)]; exact sl i u hu
  · show Frame _ ((τ.sp - 3).toNat + vs.length + 0) _ _ _; rw [hsp, ← hn]; exact fr
  · simp only [Spec.call, Spec.frame]
    rw [show (τ.at c).stack = τ.stack from rfl, show (τ.at c).sp = τ.sp from rfl, show (τ.at c).env = τ.env from rfl, show (τ.at c).extra = τ.extra from rfl, hf, hL]; rfl
  · show Ends F P (N + 1) (Post F W _ ((τ.sp - 3).toNat + vs.length) []) k _
    rw [hsp, ← hn]
    refine D.or_full fun v' μ' y h => came_back tn tc fr h (by omega) ?_ kp.env (fun i h1 h2 => ?_) kp.trap
    · rw [← kp.extra]; apply BitVec.eq_of_toNat_eq; have := τ.extra.isLt; simp only [BitVec.toNat_setWidth]; omega
    · show Carry _ _ _ (L (slot i)); rw [lo i (by omega) (by omega)]; exact kp.stack i h1 h2

/-- APPLY n, with the return frame there already, under the arguments. -/
theorem call_big (A : ApOk F ap N) (S : Strict ap) {v : Val} {vs : List Val} {c n c' : Nat} {t : St} {W1 : World} {σ : Spec} {en : Value} {x : BitVec 31} (h1 : 1 ≤ n) (h2 : n < 256)
    (hc : F.get c = some (word (32 : Nat))) (hc' : F.get (c + 1) = some (word n)) (hn : n = vs.length) (tn : t.tent = none) (tc : t.cp = c') (O : Ok F W μ τ) (r : VR W v τ.accu)
    (sl : Slots W τ τ.sp.toNat vs) (fr : Frame τ (τ.sp.toNat + n) (loc c') en x) (hs : τ.sp.toNat + n + 3 = σ.sp.toNat) (hx : x.setWidth 8 = σ.extra) (he : Carry W1 σ.env W en)
    (hb : ∀ i, σ.sp.toNat ≤ i → i < 2 ^ 15 - 1 → Carry W1 (σ.stack (slot i)) W (τ.stack (slot i)))
    (ht : τ.trap = σ.trap) (D : Ends F P (N + 1) (Norm F 0 t W1 σ) k (ap v vs μ)) : Must F P k (τ.at c) := by
  have wn : (word n).toNat = n := word_nat (by omega)
  have hx' : (BitVec.ofNat 8 (n - 1)).toNat = n - 1 := by rw [BitVec.toNat_ofNat]; omega
  have fr' : Frame { τ with pc := loc c, extra := BitVec.ofNat 8 (n - 1) } (τ.sp.toNat + n) (loc c') en x := ⟨fr.code, fr.env, fr.extra, fr.room⟩
  refine call_in (υ := { τ with pc := loc c, extra := BitVec.ofNat 8 (n - 1) }) A S (W := W) (W0 := W) (σ0 := { τ with pc := loc c, extra := BitVec.ofNat 8 (n - 1) }) (v := v) (vs := vs) (bs := [])
    (O.regs rfl rfl rfl rfl O.accu O.env fun i h h' => O.stk h h') r (by rintro rfl; simp at hn; omega) (by show (BitVec.ofNat 8 (n - 1)).toNat + 1 = _; simp; omega) (by rw [List.append_nil]; exact sl)
    (fun i _ _ => .refl _ _) ⟨_, _, _, by show Frame _ (τ.sp.toNat + vs.length + 0) _ _ _; rw [← hn]; exact fr'⟩ rfl ((step_loc hc (op := .apply) rfl).eq ?_) ?_
  · simp only [exec, at_pc, loc_one, (F.of_get hc').1, wn]; rw [if_pos ⟨h1, by omega⟩]; rfl
  · show Ends F P (N + 1) (Post F W _ (τ.sp.toNat + vs.length) []) k _
    rw [← hn]
    exact D.or_full fun v' μ' y h => came_back tn tc fr' h hs hx he hb ht

end Ml
