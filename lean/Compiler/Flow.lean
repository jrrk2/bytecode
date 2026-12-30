import Compiler.Code
/- Operators, `if`, `let`, loops and fields: right, if their parts are. -/
namespace Ml
open Vm St
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option autoImplicit false
attribute [local irreducible] St.emit

variable {F : Mem} {ap : Val → List Val → Store → Res} {N : Nat} {P : Nat → Spec → Prop}

theorem uses_sub {S S' : String → Prop} (h : ∀ x, S x → S' x) : ∀ x, S x → S' x := h

/-- The value on the stack after PUSH and more code. -/
theorem top_after {W1 W2 : World} {τ υ : Spec} (p : 0 < τ.sp.toNat) (kq : Kept 0 W1 τ.push W2 υ) (l : τ.sp.toNat ≤ 2 ^ 15 - 1) :
    Carry W1 τ.accu W2 (υ.stack υ.sp) := by
  have h1 : τ.push.sp.toNat = τ.sp.toNat - 1 := sub_one' p
  have h2 := kq.sp
  have := kq.stack τ.push.sp.toNat (Nat.le_refl _) (by omega)
  rw [push_top] at this
  rw [show υ.sp = slot τ.push.sp.toNat by rw [← slot_of υ.sp]; congr 1]
  exact this

/-- Two operands and an operator, whichever is first. -/
theorem two_ok {e1 e2 : Expr} (h1 : Correct F ap N e1) (h2 : Correct F ap N e2) (o : Op2) {Γ : Ctx} {cap env : List String} {s t : St}
    (h : ((comp Γ cap false env e1 s).bind fun s => (comp Γ cap false ("" :: env) e2 (s.emit 9)).bind fun s => some (s.emit (opcode o))) = some t)
    (w : WF s) (ag : AgreeH F t s.fz t.fz) (it : Items F Γ t s.fz) {W : World} {x σ : Spec} {ρ : Locals} {μ : Store} {k : Nat} {tl : Bool} {K : Ans → Store → Spec → Prop}
    (hx : At s x σ) (O : Ok F W μ σ) (E1 : EnvOk W σ env cap ρ (Uses e1)) (E2 : EnvOk W σ env cap ρ (Uses e2))
    (D : Ends F P N (Fin F tl K t W σ) k ((evalE ap N Γ e1 ρ μ).bind fun v μ => (evalE ap N Γ e2 ρ μ).bind fun u μ => binop o u v μ)) : Must F P k x := by
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨s1, c1, s2, c2, h⟩ := h; cases h
  have x1 := comp_ext e1 c1 w
  have X := (push_ext x1.wf).1
  have x2 := comp_ext e2 c2 X.wf
  have A := adds0 x2.wf (op_plain o).1 (op_plain o).2
  have e2' := x2.trans A.1.ext
  have e1' := X.trans e2'
  refine h1 Γ cap false env s s1 c1 w (ag.left e1') (it.left e1') W x σ ρ μ k P K hx O E1 .no (D.bind fun v μ j y hj hy D => ?_)
  rcases hy with ⟨W1, τ, hy, r1, k1, O1⟩ | ⟨hh, _⟩
  case inr => cases hh
  have a1 := ag.right x1.le
  have i1 := it.right x1.le
  refine Must.push x1.wf e2' a1 hy fun j2 y2 hj2 rm hy2 => ?_
  have p : 0 < τ.sp.toNat := by unfold Room at rm; omega
  have kp := Kept.push (W := W1) p
  have hl := E2.len
  refine h2 Γ cap false ("" :: env) (s1.emit 9) s2 c2 X.wf ((a1.right X.le).left A.1.ext) ((i1.right X.le).left A.1.ext) W1 y2 τ.push ρ μ j2 P K hy2 (O1.push p)
    ((E2.kept k1).kept kp) .no ((D.later hj2).bind (fun u μ j3 y3 hj3 hy3 D => ?_) (Fin.up (k1.trans kp)))
  rcases hy3 with ⟨W2, υ, hy3, r2, k2, O2⟩ | ⟨hh, _⟩
  case inr => cases hh
  refine Must.adds A.1 x2.wf (by simp) ((a1.right X.le).right x2.le) hy3 fun j4 hj4 rm4 ax => ?_
  have B := binop_step (F := F) (c := s2.cp) (μ := μ) o u v r2 (r1.carry (top_after p k2 (by have := k1.sp; omega))) (by rw [ax _ (Nat.le_refl _) (by omega), A.2])
  have hs2 := k2.sp; have hp1 : τ.push.sp.toNat = τ.sp.toNat - 1 := sub_one' p
  cases hb : binop o u v μ with
  | val r μ' =>
    rw [hb] at B D; obtain ⟨rfl, z, rz, st⟩ := B
    refine .step st (D _ _ (by omega) (.inl ⟨W2, { υ with accu := .int z, sp := υ.sp + 1 }, A.1.at.mpr ⟨by rw [A.1.cp], ?_⟩, rz, ?_, O2.up (G.int _) ?_⟩))
    · unfold Room at *; show 256 ≤ (υ.sp + 1).toNat; rw [add_one (by have := k1.sp; omega)]; omega
    · exact (k1.trans (kp.trans k2)).pop (m := 0) (n := 1) (add_one (by have := k1.sp; omega)) rfl rfl rfl
    · rw [add_one (by have := k1.sp; omega)]; omega
  | raised v μ' =>
    rw [hb] at B D; obtain ⟨rfl, rfl, st⟩ := B
    refine D _ _ hj4 (.inl (Raised.now (k1.trans (kp.trans k2)) st rm4 (O2.exns 5 (by omega)) (O2.regs rfl rfl rfl rfl (O2.glob (i := 5) (by omega)) O2.env fun i h1 h2 => O2.stk (Nat.le_trans ?_ h1) h2) rfl ?_ rfl)) <;>
    · show _ ≤ _
      have := add_one (a := υ.sp) (by have := k1.sp; omega)
      have e : ({ υ.at s2.cp with pc := (υ.at s2.cp).pc + 1, sp := (υ.at s2.cp).sp + 1, accu := (υ.at s2.cp).globals 5 } : Spec).sp = υ.sp + 1 := rfl
      first | (rw [e]; have := k1.sp; omega) | omega
  | timeout => rw [hb] at B; exact B.elim
  | wrong => rw [hb] at D; exact D.elim

/-! ### Loops -/

/-- `while`: from its top, `j` turns. -/
theorem while_loop {fc fb : Store → Res} {s2 s4 : St} {top exit_ : Nat} {W : World} {base : Spec} {Q : Ans → Store → Spec → Prop} (w2 : WF s2) (w4 : WF s4)
    (hc : ∀ W' σ μ k P, Room σ → Kept 0 W base W' σ → Ok F W' μ σ → Ends F P N (Norm F 0 s2 W' σ) k (fc μ) → Must F P k (σ.at top))
    (hb : ∀ W' σ μ k P, Room σ → Kept 0 W base W' σ → Ok F W' μ σ → Ends F P N (Norm F 0 s4 W' σ) k (fb μ) → Must F P k (σ.at (s2.cp + 2)))
    (a2 : Agree F s2 s2.fz s2.cp) (a4 : Agree F s4 s4.fz s4.cp)
    (b1 : F.get s2.cp = some (word (86 : Nat))) (o1 : F.get (s2.cp + 1) = some (word ((exit_ : Int) - (s2.cp + 1 : Nat))))
    (b2 : F.get s4.cp = some (word (84 : Nat))) (o2 : F.get (s4.cp + 1) = some (word ((top : Int) - (s4.cp + 1 : Nat))))
    (ex : ∀ n W' τ, Kept n W base W' τ → ∀ v μ y, Raised F W' τ τ.sp.toNat v μ y → Q (.exn v) μ y)
    (fin : ∀ W' σ μ k P, Room σ → Kept 0 W base W' σ → Ok F W' μ σ → Ends F P 0 Q k (.val (.int 0) μ) → Must F P k (σ.at exit_)) :
    ∀ j, j ≤ N → ∀ W' σ μ k P, Room σ → Kept 0 W base W' σ → Ok F W' μ σ → Ends F P j Q k (loop fc fb j μ) → Must F P k (σ.at top) := by
  intro j
  induction j with
  | zero => intro _ W' σ μ k P _ _ _ D; exact D k _ (Nat.le_refl _)
  | succ j ih =>
    intro hj W' σ μ k P rm kp O D
    refine hc W' σ μ k P rm kp O (((D.bind (Q' := Norm F 0 s2 W' σ) (fun v μ i y hi hy D => ?_) (ex _ _ _ kp))).mono (Nat.le_refl _) (by omega))
    obtain ⟨W1, τ, hy, rv, kq, O1⟩ := hy
    refine Must.settle w2 hy a2 fun i2 hi2 rm2 => ?_
    have kq' := kp.trans kq
    cases v with
    | int _ => exact D.elim
    | ref _ => exact D.elim
    | clo _ _ _ _ _ => exact D.elim
    | pap _ _ _ _ _ _ => exact D.elim
    | block _ _ => exact D.elim
    | exn _ => exact D.elim
    | str _ => exact D.elim
    | arr _ _ => exact D.elim
    | bytes _ _ => exact D.elim
    | bool b =>
      refine .step (ifnot_step b1 o1 b rv) ?_
      cases b with
      | false => exact fin W1 τ μ _ P rm2 kq' O1 (fun j y hj hq => D j y (by omega) hq)
      | true =>
        have D' : Ends F P j Q (i2 + 1) ((fb μ).bind fun _ μ => loop fc fb j μ) := D.mono (by omega) (by omega)
        refine hb W1 τ μ _ P rm2 kq' O1 ((D'.bind (Q' := Norm F 0 s4 W1 τ) (fun _ μ i3 y3 hi3 hy3 D => ?_) (ex _ _ _ kq')).mono (Nat.le_refl _) (by omega))
        obtain ⟨W2, υ, hy3, _, kr, O2⟩ := hy3
        refine Must.settle w4 hy3 a4 fun i4 hi4 rm4 => .step (branch_step b2 o2) ?_
        exact ih (by omega) W2 υ μ _ P rm4 (kq'.trans kr) O2 (D.later (by omega))

/-- Inside a `for`: the limit is on top of the stack, the variable next. -/
structure Inv (W : World) (base : Spec) (W' : World) (σ : Spec) (i h : BitVec 31) : Prop where
  kept : Kept 2 W base W' σ
  lim : σ.stack (slot σ.sp.toNat) = .int h
  var : σ.stack (slot (σ.sp.toNat + 1)) = .int i

theorem Inv.on {W W1 W2 : World} {base σ τ : Spec} {i h : BitVec 31} (v : Inv W base W1 σ i h) (k : Kept 0 W1 σ W2 τ) (l : base.sp.toNat ≤ 2 ^ 15 - 1) : Inv W base W2 τ i h := by
  have h1 := v.kept.sp; have h2 := k.sp
  refine ⟨v.kept.trans k, ?_, ?_⟩
  · have := k.stack σ.sp.toNat (Nat.le_refl _) (by omega); rw [v.lim] at this
    rw [show τ.sp.toNat = σ.sp.toNat by omega]; exact this
  · have := k.stack (σ.sp.toNat + 1) (by omega) (by omega); rw [v.var] at this
    rw [show τ.sp.toNat = σ.sp.toNat by omega]; exact this

/-- ACC 0; PUSH; ACC 2; comparison: the variable with the limit. -/
theorem test_ok {s t : St} (w : WF s) (c : Cmp) {o : Nat} (ho : o = opcode (.cmp c)) (e : Ext (s.test o) t) (tn : (s.test o).tent = none) (ag : AgreeH F t s.fz t.fz)
    {W W1 : World} {μ : Store} {base σ x : Spec} {i h : BitVec 31} {k : Nat} (hx : At s x σ) (v : Inv W base W1 σ i h) (O : Ok F W1 μ σ) (l : base.sp.toNat ≤ 2 ^ 15 - 1)
    (g : ∀ j τ, k ≤ j → τ.accu = Vm.bool (c.eval i h) → Kept 0 W1 σ W1 τ → Ok F W1 μ τ → Must F P (j + 1) (τ.at (s.test o).cp)) : Must F P k x := by
  subst ho
  have l1 : Ext s ((s.emit 8).emit 0) := acc_ext w 0
  have X := (push_ext l1.wf).1
  have l2 : Ext (((s.emit 8).emit 0).emit 9) ((((s.emit 8).emit 0).emit 9).emit 8 |>.emit 2) := acc_ext X.wf 2
  have A := adds0 l2.wf (op_plain (.cmp c)).1 (op_plain (.cmp c)).2
  have e2 := l2.trans (A.1.ext.trans e)
  have e1 := X.trans e2
  have a1 := ag.right l1.le
  have a2 := a1.right X.le
  have a3 := a2.right l2.le
  have hb := v.kept.sp
  refine Must.acc w 0 _ rfl (ag.left e1) hx fun j y hj hy => ?_
  refine Must.push l1.wf e2 a1 hy fun j2 y2 hj2 rm hy2 => ?_
  rw [Nat.add_zero, v.lim] at hy2
  have p : 0 < σ.sp.toNat := by have rm : 256 ≤ σ.sp.toNat := rm; omega
  have Oa : Ok F W1 μ { σ with accu := .int h } := O.set_accu (G.int h)
  have Op := Oa.push p
  have hsp : ({ σ with accu := .int h } : Spec).push.sp.toNat = σ.sp.toNat - 1 := sub_one' p
  refine Must.acc X.wf 2 _ rfl (a2.left (A.1.ext.trans e)) hy2 fun j3 y3 hj3 hy3 => ?_
  rw [hsp, show σ.sp.toNat - 1 + 2 = σ.sp.toNat + 1 by omega, push_old (σ := { σ with accu := .int h }) p (by show σ.sp.toNat ≤ _; omega) (by omega)] at hy3
  rw [show ({ σ with accu := .int h } : Spec).stack (slot (σ.sp.toNat + 1)) = .int i from v.var] at hy3
  refine Must.adds A.1 l2.wf (by simp) (a3.left e) hy3 fun j4 hj4 rm4 ax => ?_
  have B := binop_step (F := F) (W := W1) (c := (((((s.emit 8).emit 0).emit 9).emit 8).emit 2).cp) (μ := μ)
    (σ := { ({ σ with accu := .int h } : Spec).push with accu := .int i }) (.cmp c) (.int i) (.int h) rfl
    (by have := push_top (σ := { σ with accu := .int h }); rw [slot_of] at this; exact this)
    (by rw [ax _ (Nat.le_refl _) (by omega), A.2])
  simp only [binop] at B
  obtain ⟨_, z, rz, st⟩ := B
  have back : (σ.sp - 1 + 1).toNat = σ.sp.toNat := by rw [BitVec.sub_add_cancel]
  refine .step st ?_
  have := g j4 { ({ σ with accu := .int h } : Spec).push with accu := .int z, sp := σ.sp - 1 + 1 } (by omega) rz
    ⟨by show (σ.sp - 1 + 1).toNat + 0 = _; rw [back]; rfl, rfl, .refl _ _, fun i h1 h2 => by
      have := push_old (σ := { σ with accu := .int h }) p h1 (by omega)
      show Carry _ _ _ (({ σ with accu := .int h } : Spec).push.stack (slot i)); rw [this]; exact .refl _ _, rfl⟩
    (Op.up (G.int z) (by rw [hsp]; show _ ≤ (σ.sp - 1 + 1).toNat; rw [back]; omega))
  rw [show (s.test (opcode (.cmp c))).cp = _ from A.1.cp] at this; exact this

/-- ACC 1; OFFSETINT d; ASSIGN 1: the variable is stepped. -/
theorem bump_ok {s t : St} (w : WF s) (d : Int) (e : Ext (s.bump d) t) (ag : AgreeH F t s.fz t.fz)
    {W W1 : World} {μ : Store} {base σ x : Spec} {i h : BitVec 31} {k : Nat} (hx : At s x σ) (v : Inv W base W1 σ i h) (O : Ok F W1 μ σ) (l : base.sp.toNat ≤ 2 ^ 15 - 1)
    (g : ∀ j τ, k ≤ j → Room τ → Inv W base W1 τ (i + (word d).setWidth 31) h → Ok F W1 μ τ → Must F P (j + 1) (τ.at (s.bump d).cp)) : Must F P k x := by
  have l1 : Ext s ((s.emit 8).emit 1) := acc_ext w 1
  have A : Adds ((s.emit 8).emit 1) ((((s.emit 8).emit 1).emit 127).emit d) 2 ∧ ((((s.emit 8).emit 1).emit 127).emit d).code ((s.emit 8).emit 1).cp = (127 : Nat) ∧
      ((((s.emit 8).emit 1).emit 127).emit d).code (((s.emit 8).emit 1).cp + 1) = d := adds1 l1.wf plain_br.2.2.2.2.2.2.1 rfl d
  have B : Adds ((((s.emit 8).emit 1).emit 127).emit d) (s.bump d) 2 ∧ (s.bump d).code ((((s.emit 8).emit 1).emit 127).emit d).cp = (20 : Nat) ∧
      (s.bump d).code (((((s.emit 8).emit 1).emit 127).emit d).cp + 1) = 1 := adds1 A.1.ext.wf plain_br.2.2.2.2.2.2.2.1 rfl 1
  have hb := v.kept.sp
  have a1 := ag.right l1.le
  have a2 := a1.right A.1.ext.le
  refine Must.acc w 1 _ rfl (ag.left (A.1.ext.trans (B.1.ext.trans e))) hx fun j y hj hy => ?_
  rw [v.var] at hy
  refine Must.adds A.1 l1.wf (by simp) (a1.left (B.1.ext.trans e)) hy fun j2 hj2 rm ax => ?_
  have rm : Room σ := rm
  have st : Step F (({ σ with accu := .int i } : Spec).at ((s.emit 8).emit 1).cp)
      (.next (({ σ with accu := .int (i + (word d).setWidth 31) } : Spec).at ((((s.emit 8).emit 1).emit 127).emit d).cp)) := by
    refine (step_loc (m := 127) (op := .offsetint) (by rw [ax _ (Nat.le_refl _) (by omega), A.2.1]) rfl).eq ?_
    have q : (({ σ with accu := .int i } : Spec).at ((s.emit 8).emit 1).cp).accu = .int i := rfl
    simp only [exec, q, at_pc, loc_one, loc_two]
    rw [(F.of_get (ax _ (by omega) (by omega))).1, A.2.2, show ((((s.emit 8).emit 1).emit 127).emit d).cp = _ from A.1.cp]; rfl
  refine .step st ?_
  refine Must.adds (σ := { σ with accu := .int (i + (word d).setWidth 31) }) B.1 A.1.ext.wf (by simp [bump]) (a2.left e) (A.1.at.mpr ⟨rfl, rm⟩) fun j3 hj3 _ ay => ?_
  have hsl : σ.sp + 1 = slot (σ.sp.toNat + 1) := by rw [slot_sp]; rfl
  have st2 : Step F (({ σ with accu := .int (i + (word d).setWidth 31) } : Spec).at ((((s.emit 8).emit 1).emit 127).emit d).cp)
      (.next (({ σ with accu := .int 0, stack := fun a => if a = slot (σ.sp.toNat + 1) then .int (i + (word d).setWidth 31) else σ.stack a } : Spec).at (s.bump d).cp)) := by
    refine (step_loc (m := 20) (op := .assign) (by rw [ay _ (Nat.le_refl _) (by omega), B.2.1]) rfl).eq ?_
    simp only [exec, at_pc, loc_one, loc_two]
    rw [(F.of_get (ay _ (by omega) (by omega))).1, B.2.2, show (s.bump d).cp = _ from B.1.cp]
    have : lay σ.stack (σ.sp + 1) 1 (fun _ => Value.int (i + (word d).setWidth 31)) = fun a => if a = slot (σ.sp.toNat + 1) then .int (i + (word d).setWidth 31) else σ.stack a := by
      funext a; rw [← hsl]; unfold lay
      by_cases q : a = σ.sp + 1
      · subst q; simp
      · rw [if_neg q, if_neg]; intro hh
        have h0 : (a - (σ.sp + 1)).toNat = 0 := by omega
        have : a - (σ.sp + 1) = 0 := BitVec.eq_of_toNat_eq (by simpa using h0)
        exact q (by have := congrArg (· + (σ.sp + 1)) this; simpa [BitVec.sub_add_cancel] using this)
    rw [← this]; rfl
  refine .step st2 (g j3 _ (by omega) rm ⟨⟨hb, v.kept.extra, v.kept.env, fun a h1 h2 => ?_, v.kept.trap⟩, ?_, ?_⟩ ?_)
  · show Carry _ _ _ (if slot a = slot (σ.sp.toNat + 1) then _ else _)
    rw [if_neg (fun e => by have := congrArg BitVec.toNat e; rw [slot_nat (by omega), slot_nat (by omega)] at this; omega)]
    exact v.kept.stack a h1 h2
  · show (if slot σ.sp.toNat = slot (σ.sp.toNat + 1) then _ else _) = _
    rw [if_neg (fun e => by have := congrArg BitVec.toNat e; rw [slot_nat (by omega), slot_nat (by omega)] at this; omega)]; exact v.lim
  · show (if slot (σ.sp.toNat + 1) = slot (σ.sp.toNat + 1) then _ else _) = _; rw [if_pos rfl]
  · refine O.regs rfl rfl rfl rfl (G.int 0) O.env fun a h1 h2 => ?_
    show G F W1 σ (if BitVec.ofNat 15 a = _ then _ else _)
    split
    · exact G.int _
    · exact O.stk h1 h2

theorem toInt_inj {a b : BitVec 31} : a.toInt = b.toInt ↔ a = b := BitVec.toInt_inj
theorem step_up {i h : BitVec 31} {k : Nat} (e : h.toInt - i.toInt = (k + 1 : Nat)) : (i + 1).toInt = i.toInt + 1 := by
  have h1 := BitVec.toInt_lt (x := h); have h2 := BitVec.le_toInt (x := i)
  rw [BitVec.toInt_add, show (1 : BitVec 31).toInt = 1 from rfl]
  exact Int.bmod_eq_of_le (by omega) (by omega)
theorem step_down {i h : BitVec 31} {k : Nat} (e : i.toInt - h.toInt = (k + 1 : Nat)) : (i - 1).toInt = i.toInt - 1 := by
  have h1 := BitVec.toInt_lt (x := i); have h2 := BitVec.le_toInt (x := h)
  rw [BitVec.toInt_sub, show (1 : BitVec 31).toInt = 1 from rfl]
  exact Int.bmod_eq_of_le (by omega) (by omega)

/-- `for`: from the start of the body, with `k` more values to come. -/
theorem for_loop {fb : BitVec 31 → Store → Res} {s4 t : St} {top exit_ : Nat} {up : Bool} {W : World} {base : Spec} {h : BitVec 31} {Q : Ans → Store → Spec → Prop}
    (l : base.sp.toNat ≤ 2 ^ 15 - 1) (w4 : WF s4)
    (hb : ∀ i W' σ μ k P, Room σ → Inv W base W' σ i h → Ok F W' μ σ → Ends F P N (Norm F 0 s4 W' σ) k (fb i μ) → Must F P k (σ.at top))
    (test : ∀ i W' σ μ k P x, At s4 x σ → Inv W base W' σ i h → Ok F W' μ σ →
      (∀ j τ, k ≤ j → Inv W base W' τ i h → Ok F W' μ τ → Room τ → Must F P j (τ.at (if (Cmp.neq).eval i h then (s4.test 122).cp + 2 else exit_))) → Must F P k x)
    (bump : ∀ i W' σ μ k P, Room σ → Inv W base W' σ i h → Ok F W' μ σ →
      (∀ j τ, k ≤ j → Inv W base W' τ (i + (word (if up then 1 else -1)).setWidth 31) h → Ok F W' μ τ → Room τ → Must F P j (τ.at top)) → Must F P k (σ.at ((s4.test 122).cp + 2)))
    (ex : ∀ n W' τ, Kept n W base W' τ → ∀ v μ y, Raised F W' τ τ.sp.toNat v μ y → Q (.exn v) μ y)
    (fin : ∀ i W' σ μ k P, Room σ → Inv W base W' σ i h → Ok F W' μ σ → Ends F P N Q k (.val (.int 0) μ) → Must F P k (σ.at exit_)) :
    ∀ n i W' σ μ k P, (if up then h.toInt - i.toInt else i.toInt - h.toInt) = (n : Nat) → Room σ → Inv W base W' σ i h → Ok F W' μ σ →
      Ends F P N Q k (turns fb up n i μ) → Must F P k (σ.at top) := by
  intro n
  induction n with
  | zero =>
    intro i W' σ μ k P hk rm v O D
    refine hb i W' σ μ k P rm v O (D.bind (fun _ μ j y hj hy D => ?_) (ex _ _ _ v.kept))
    obtain ⟨W1, τ, hy, _, kq, O1⟩ := hy
    refine test i W1 τ μ _ P y hy (v.on kq l) O1 fun j2 υ hj2 v2 O2 rm2 => ?_
    have ih : i = h := by apply toInt_inj.mp; cases up <;> simp at hk <;> omega
    rw [show (Cmp.neq).eval i h = false by simp [Cmp.eval, ih]]
    exact fin i W1 υ μ _ P rm2 v2 O2 (D.later (by omega))
  | succ n ih =>
    intro i W' σ μ k P hk rm v O D
    refine hb i W' σ μ k P rm v O (D.bind (fun _ μ j y hj hy D => ?_) (ex _ _ _ v.kept))
    obtain ⟨W1, τ, hy, _, kq, O1⟩ := hy
    refine test i W1 τ μ _ P y hy (v.on kq l) O1 fun j2 υ hj2 v2 O2 rm2 => ?_
    have ne : i ≠ h := by rintro rfl; cases up <;> simp at hk <;> omega
    rw [show (Cmp.neq).eval i h = true by simp [Cmp.eval, ne]]
    refine bump i W1 υ μ _ P rm2 v2 O2 fun j3 w hj3 v3 O3 rm3 => ?_
    refine ih _ W1 w μ _ P ?_ rm3 ?_ O3 (D.later (by omega))
    · cases up
      · simp only [Bool.false_eq_true, if_false] at hk ⊢; rw [step_down hk]; omega
      · simp only [if_true] at hk ⊢; rw [step_up hk]; omega
    · cases up
      · have : i + (word (-1)).setWidth 31 = i - 1 := by rw [BitVec.sub_eq_add_neg]; rfl
        simp only [Bool.false_eq_true, if_false] at v3 ⊢; rw [← this]; exact v3
      · exact v3

end Ml
