import Compiler.Match
/- `match`: its arms, one after another or behind one SWITCH, and Match_failure. -/
namespace Ml
open Vm St
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option autoImplicit false
attribute [local irreducible] St.emit

variable {F : Mem} {σ τ : Spec} {W W' W0 : World} {σ0 : Spec} {μ : Store} {P : Nat → Spec → Prop} {k N : Nat} {ap : Val → List Val → Store → Res} {Γ : Ctx}

/-! ### Match_failure -/

/-- MAKEBLOCK2 0, with the exception in the accumulator and 0 on the stack: then the machine is at the RAISE. -/
theorem raise_run {c : Nat} (h1 : F.get c = some (word (64 : Nat))) (h2 : F.get (c + 1) = some (word (0 : Nat))) (h3 : F.get (c + 2) = some (word (91 : Nat))) (fit : F.Fit σ) (rm : Room σ) (hs : σ.sp.toNat < 2 ^ 15 - 1)
    (pc : σ.pc = loc c) (ha : σ.accu = σ.globals 7) (ht : σ.stack σ.sp = .int 0) (room : ¬ σ.hp.toNat + 2 + 1 > σ.limit.toNat) : ∃ u, Step F σ (.next u) ∧ Failed F u := by
  have run := block_run (σ := σ) (n := 2) (tag := 0) (c := c) (by omega) (by omega) (by omega) (.inl ⟨by omega, rfl, h1, h2⟩) pc
  rw [if_neg room] at run
  have hlim : σ.limit.toNat < 2 ^ 18 := by have := F.fits; obtain ⟨_, h⟩ := fit; omega
  refine ⟨_, run, c + 2, σ.hp, rfl, h3, rfl, ?_, ?_, ?_, ?_⟩
  · have := lay_nat σ.heap σ.hp (2 + 1) (fun i => if i = 0 then Cell.hdr (BitVec.ofNat 16 2) (BitVec.ofNat 8 0) else .val (σ.item (i - 1))) (i := 0) (by omega) (by omega)
    rw [show A (σ.hp.toNat + 0) = σ.hp from A_of _] at this; exact this
  · have := new_cell (σ := σ) (n := 2) (tag := BitVec.ofNat 8 0) (v := σ.item) (i := 0) (by omega) (by omega)
    exact this.trans (congrArg Cell.val ha)
  · have := new_cell (σ := σ) (n := 2) (tag := BitVec.ofNat 8 0) (v := σ.item) (i := 1) (by omega) (by omega)
    refine this.trans (congrArg Cell.val ?_)
    show σ.stack (σ.sp + BitVec.ofNat 15 0) = _
    rw [show σ.sp + BitVec.ofNat 15 0 = σ.sp from by simp]; exact ht
  · have rm : 256 ≤ σ.sp.toNat := rm
    show 256 ≤ (σ.sp + BitVec.ofNat 15 1).toNat
    rw [add_nat (by omega)]; omega

theorem failure_ok {s : St} (w : WF s) (ag : AgreeH F (matchFailure s) s.fz (matchFailure s).fz) {x : Spec} (hx : At s x σ) (O : Ok F W μ σ) (hs : σ.sp.toNat < 2 ^ 15 - 1)
    (D : ∀ j y, k ≤ j → Failed F y → Must F P j y) : Must F P k x := by
  have x1 : Ext s (((s.emit 103).emit 0)) := const_ext w 0
  have x2 : Ext (((s.emit 103).emit 0)) (((s.emit 103).emit 0).emit 9) := (push_ext x1.wf).1
  have x3 : Ext (((s.emit 103).emit 0).emit 9) (((((s.emit 103).emit 0).emit 9).emit 53).emit 7) := global_ext x2.wf 7
  have A : Adds (((((s.emit 103).emit 0).emit 9).emit 53).emit 7) (((((((s.emit 103).emit 0).emit 9).emit 53).emit 7).emit 64).emit 0) 2 ∧ (((((((s.emit 103).emit 0).emit 9).emit 53).emit 7).emit 64).emit 0).code (((((s.emit 103).emit 0).emit 9).emit 53).emit 7).cp = (64 : Nat) ∧ (((((((s.emit 103).emit 0).emit 9).emit 53).emit 7).emit 64).emit 0).code ((((((s.emit 103).emit 0).emit 9).emit 53).emit 7).cp + 1) = 0 := adds1 (m := 64) x3.wf (by simp only [Plain]; omega) rfl 0
  have B : Adds (((((((s.emit 103).emit 0).emit 9).emit 53).emit 7).emit 64).emit 0) (matchFailure s) 1 ∧ (matchFailure s).code (((((((s.emit 103).emit 0).emit 9).emit 53).emit 7).emit 64).emit 0).cp = (91 : Nat) := adds0 (m := 91) A.1.ext.wf (by simp only [Plain]; omega) rfl
  have e3 := A.1.ext.trans B.1.ext
  have a1 := ag.right x1.le
  have a2 := a1.right x2.le
  have a3 := a2.right x3.le
  have ca := A.1.cp; have fb := B.1.fz; have cb := B.1.cp; have fa := A.1.fz; have hw := x3.wf.le
  refine Must.const w 0 0 rfl (ag.left (x2.trans (x3.trans e3))) hx fun j y hj hy => ?_
  refine Must.push x1.wf (x3.trans e3) a1 hy fun j2 y2 hj2 rm hy2 => ?_
  have p : 0 < σ.sp.toNat := by have rm : 256 ≤ σ.sp.toNat := rm; omega
  have p1 : ({ σ with accu := .int 0 } : Spec).push.sp.toNat = σ.sp.toNat - 1 := sub_one' p
  refine Must.global x2.wf 7 (a2.left e3) hy2 fun j3 y3 hj3 hy3 => ?_
  have O2 := ((O.set_accu (G.int 0)).push (by exact p)).set_accu ((O.set_accu (x := .int 0) (G.int 0)).push (by exact p) |>.glob (i := 7) (by omega))
  have top : ({ σ with accu := .int 0 } : Spec).push.stack ({ σ with accu := .int 0 } : Spec).push.sp = .int 0 := by
    rw [← slot_of ({ σ with accu := .int 0 } : Spec).push.sp, push_top]
  generalize hυ : ({ ({ σ with accu := .int 0 } : Spec).push with accu := ({ σ with accu := .int 0 } : Spec).push.globals (BitVec.ofNat 13 7) } : Spec) = υ at hy3 O2
  have q1 : υ.accu = υ.globals 7 := by rw [← hυ]; rfl
  have q2 : υ.stack υ.sp = .int 0 := by rw [← hυ]; exact top
  have q3 : υ.sp.toNat = σ.sp.toNat - 1 := by rw [← hυ]; exact p1
  clear hυ
  have pe : (matchFailure s).pending = ((((s.emit 103).emit 0).emit 9).emit 53 |>.emit 7).pending := by simp [matchFailure]
  have ax := a3.line x3.wf pe
  refine Must.settle x3.wf hy3 (fun w h1 h2 => ?_) fun j4 hj4 rm4 => ?_
  · rw [ax w h1 (by omega), B.1.same w (by omega), A.1.same w h2]
  have g1 : F.get ((((s.emit 103).emit 0).emit 9).emit 53 |>.emit 7).cp = some (word (64 : Nat)) := by rw [ax _ hw (by omega), B.1.same _ (by omega), A.2.1]
  have g2 : F.get (((((s.emit 103).emit 0).emit 9).emit 53 |>.emit 7).cp + 1) = some (word (0 : Nat)) := by rw [ax _ (by omega) (by omega), B.1.same _ (by omega), A.2.2]; rfl
  have g3 : F.get (((((s.emit 103).emit 0).emit 9).emit 53 |>.emit 7).cp + 2) = some (word (91 : Nat)) := by rw [ax _ (by omega) (by omega), ← ca, B.2]
  generalize ((((s.emit 103).emit 0).emit 9).emit 53 |>.emit 7).cp = c at *
  by_cases full : υ.hp.toNat + 2 + 1 > υ.limit.toNat
  · have run := block_run (σ := υ.at c) (n := 2) (tag := 0) (c := c) (by omega) (by omega) (by omega) (.inl ⟨by omega, rfl, g1, g2⟩) rfl
    rw [if_pos (by exact full)] at run
    have O3 := O2.at c
    have key : ∀ s' L, Moved (υ.at c) s' (F.half (υ.at c)) (F.to (υ.at c)) L → s'.step F.code ≠ .heapFull → ∃ u, Step F s' (.next u) ∧ Failed F u := fun s' L M nf => by
      have hsp : s'.sp = υ.sp := M.sp
      have f' := (fit_other (σ' := s') O3.fit M.limit).1
      have pc' : s'.pc = loc c := M.pc
      refine raise_run g1 g2 g3 f' (by show 256 ≤ s'.sp.toNat; rw [hsp]; exact rm4) (by rw [hsp]; omega) pc' ?_ ?_ fun h => nf ?_
      · have := M.globals 7 (by omega)
        rw [M.accu]; refine Eq.trans ?_ this.symm; exact congrArg _ q1
      · have := M.stack υ.sp.toNat (Nat.le_refl _) (by omega)
        rw [show BitVec.ofNat 15 υ.sp.toNat = υ.sp from slot_of υ.sp] at this
        rw [hsp, this, show (υ.at c).stack υ.sp = .int 0 from q2]; rfl
      · have run := block_run (σ := s') (n := 2) (tag := 0) (c := c) (by omega) (by omega) (by omega) (.inl ⟨by omega, rfl, g1, g2⟩) pc'
        rw [if_pos h] at run; exact run.2
    refine .gc run O3.fit ⟨_, O3.snd⟩ (fun s' L M h => (key s' L M h).imp fun _ h => h.1) fun s' L u M h st => ?_
    obtain ⟨u', st', m⟩ := key s' L M h
    have := st.2.symm.trans st'.2; cases this; exact D _ _ (by omega) m
  · obtain ⟨u, st, f⟩ := raise_run (σ := υ.at c) g1 g2 g3 (O2.at c).fit rm4 (by show υ.sp.toNat < _; omega) rfl q1 q2 full
    exact .step st (D _ _ (by omega) f)

/-! ### The code of an arm -/

/-- The final code is what `t` holds from `a` to `b`, but at `X` and for the operands still to be patched. -/
def Settled (F : Mem) (t : St) (a b : Nat) (X : Nat → Prop) : Prop := ∀ w, a ≤ w → w < b → (∀ it, it ∈ t.pending → it.pos ≠ w) → ¬ X w → F.get w = some (word (t.code w))

theorem Settled.pull {t u : St} {a a' : Nat} {X Y Z : Nat → Prop} (h : Settled F t a t.fz X) (x : ExtX u t Y) (l : a ≤ a') (g : ∀ w, a' ≤ w → w < u.fz → ¬ Z w → ¬ X w ∧ ¬ Y w) : Settled F u a' u.fz Z := by
  intro w h1 h2 hp hz
  obtain ⟨g1, g2⟩ := g w h1 h2 hz
  obtain ⟨l', e, r⟩ := x.new
  have := x.le
  rw [h w (by omega) (by omega) (fun it hi => ?_) g1, x.same w h2 g2]
  rw [e] at hi
  rcases List.mem_append.1 hi with hi | hi
  · have := r it hi; omega
  · exact hp it hi
theorem Settled.whole {t : St} {a b : Nat} {X : Nat → Prop} (h : Settled F t a b X) (g : ∀ w, a ≤ w → w < b → ¬ X w) : AgreeH F t a b := fun w h1 h2 hp => h w h1 h2 hp (g w h1 h2)
theorem no_item {t u : St} {Y : Nat → Prop} (x : ExtX u t Y) {a : Nat} (h : a < u.fz) (g : ∀ it, it ∈ u.pending → it.pos ≠ a) : ∀ it, it ∈ t.pending → it.pos ≠ a := fun it hi => by
  obtain ⟨l', e, r⟩ := x.new
  rw [e] at hi
  rcases List.mem_append.1 hi with hi | hi
  · have := r it hi; omega
  · exact g it hi
theorem Items.pull {t u : St} {a a' : Nat} {Y : Nat → Prop} (h : Items F Γ t a) (x : ExtX u t Y) (l : a ≤ a') : Items F Γ u a' := fun it hi hp => by
  obtain ⟨l', e, r⟩ := x.new; exact h it (by rw [e]; exact List.mem_append_right _ hi) (by omega)

/-- How the code of a `match` leaves an arm: at `fin`, with the scrutinee still on the stack; or it has returned from the function. -/
def Out (F : Mem) (fin : Nat) (tl : Bool) (K : Val → Store → Spec → Prop) (W0 : World) (σ0 : Spec) (v : Val) (μ : Store) (y : Spec) : Prop :=
  (∃ W' τ, y = τ.at fin ∧ Room τ ∧ VR W' v τ.accu ∧ Kept 0 W0 σ0 W' τ ∧ Ok F W' μ τ) ∨ (tl = true ∧ K v μ y)

theorem popAny_ok {s : St} (w : WF s) (n : Nat) (ag : AgreeH F (popAny n s) s.fz (popAny n s).cp) {x : Spec} (hx : At s x σ) (O : Ok F W μ σ) (kp : Kept n W0 σ0 W σ) (hl : σ0.sp.toNat < 2 ^ 15)
    (g : ∀ j τ, k ≤ j → Room τ → Kept 0 W0 σ0 W τ → Ok F W μ τ → τ.accu = σ.accu → Must F P j (τ.at (popAny n s).cp)) : Must F P k x := by
  have x1 := popAny_ext w n
  have hs := kp.sp
  have ax := ag.words fun it hi => w.holes it (x1.2 ▸ hi)
  have l1 := x1.1.le; have l2 := x1.1.wf.le
  unfold popAny at *
  by_cases hn : n > 0
  · simp only [if_pos hn] at *
    have hadd : (σ.sp + BitVec.ofNat 15 n).toNat = σ.sp.toNat + n := add_nat (by omega)
    refine Must.pop w n n rfl (fun z h1 h2 _ => ax z h1 (by omega)) hx fun j y hj hy => ?_
    refine Must.settle x1.1.wf hy (fun z h1 h2 => ax z (by omega) h2) fun j2 hj2 rm => ?_
    exact g j2 _ (by omega) rm (Kept.pop (m := 0) (n := n) (τ := σ) (by rw [Nat.zero_add]; exact kp) hadd rfl rfl rfl) (O.up O.accu (by omega)) rfl
  · simp only [if_neg hn] at *
    have : n = 0 := by omega
    subst this
    exact Must.settle w hx (fun z h1 h2 => ax z h1 h2) fun j hj rm => g j σ hj rm kp O rfl

/-- The code from a settled place in `B`, which ends with a branch, is right for the parts. -/
theorem body_parts {su s3 : St} {n : Nat} (w3 : WF s3) (x3 : Ext su s3) (h : Settled F ((popAny n s3).br 84) su.fz ((popAny n s3).br 84).fz (· = (popAny n s3).cp + 1)) :
    AgreeH F s3 su.fz s3.fz ∧ AgreeH F (popAny n s3) s3.fz (popAny n s3).cp ∧ F.get (popAny n s3).cp = some (word (84 : Nat)) := by
  have x1 := popAny_ext w3 n
  have a := br_adds x1.1.wf plain_br.2.1 rfl
  have l1 := x1.1.le; have l2 := x1.1.wf.le; have l3 := a.1.fz; have l0 := x3.le
  refine ⟨?_, fun z h1 h2 hp => ?_, ?_⟩
  · exact (h.pull (Z := fun _ => False) ((x1.1.trans a.1.ext).x fun _ => False) (Nat.le_refl _) fun w h1 h2 _ => ⟨by omega, id⟩).whole fun _ _ _ => id
  · rw [h z (by omega) (by omega) (by rw [br_pending]; exact hp) (by omega), a.1.same z h2]
  · rw [h _ (by omega) (by omega) (fun it hi => ?_) (by omega), a.2]
    rw [br_pending, x1.2] at hi; have := w3.holes it hi; omega

/-- The body of an arm, once its variables are bound; then they are popped, and a branch to the end. -/
theorem body_run {b : Expr} (hb : Correct F ap N b) {cap env2 : List String} {tl : Bool} {su s3 : St} {n fin : Nat} (h : comp Γ cap tl env2 b su = some s3) (w : WF su)
    (ag : Settled F ((popAny n s3).br 84) su.fz ((popAny n s3).br 84).fz (· = (popAny n s3).cp + 1)) (g2 : F.get ((popAny n s3).cp + 1) = some (word ((fin : Int) - ((popAny n s3).cp + 1 : Nat)))) (it : Items F Γ s3 su.fz)
    {x : Spec} {ρ : Locals} {K : Val → Store → Spec → Prop} (hx : At su x σ) (O : Ok F W μ σ) (E : EnvOk W σ env2 cap ρ (Uses b)) (T : TailOk F tl K env2 W σ) (kp : Kept n W0 σ0 W σ) (hl : σ0.sp.toNat < 2 ^ 15)
    (D : Ends F P N (Out F fin tl K W0 σ0) k (evalE ap N Γ b ρ μ)) : Must F P k x := by
  have x3 := comp_ext b h w
  obtain ⟨a1, a2, g1⟩ := body_parts x3.wf x3 ag
  refine hb Γ cap tl env2 su s3 h w a1 it W x σ ρ μ k P K hx O E T (D.ret.bind fun v μ' j y hj hy D => ?_)
  rcases hy with ⟨W1, τ, hy, rv, kq, O1⟩ | h
  · refine popAny_ok x3.wf n a2 hy O1 (kp.trans kq) hl fun j2 υ hj2 rm kr O2 ea => ?_
    refine .step (branch_step (t := fin) g1 g2) (D _ _ (by omega) (.inl ⟨W1, υ, rfl, rm, by rw [ea]; exact rv, kr, O2⟩))
  · exact D j y (Nat.le_refl _) (.inr h)

/-- With a `when`: if it is false, the variables are popped and the machine gets to what comes after. -/
theorem guard_run {g b : Expr} (hg : Correct F ap N g) (hb : Correct F ap N b) {cap env2 : List String} {tl : Bool} {s2 s3 s4 q : St} {n fin : Nat} (h3 : comp Γ cap false env2 g s2 = some s3) (h4 : comp Γ cap tl env2 b (s3.br 86) = some s4) (w : WF s2)
    (ag : Settled F ((popAny n s4).br 84) s2.fz ((popAny n s4).br 84).fz fun w => w = (popAny n s4).cp + 1 ∨ w = s3.cp + 1) (g2 : F.get ((popAny n s4).cp + 1) = some (word ((fin : Int) - ((popAny n s4).cp + 1 : Nat))))
    (g3 : F.get (s3.cp + 1) = some (word ((q.cp : Int) - (s3.cp + 1 : Nat)))) (wq : WF q) (tq : q.tent = none) (aq : AgreeH F (popAny n q) q.fz (popAny n q).cp) (it : Items F Γ s4 s2.fz)
    {x : Spec} {ρ : Locals} {K : Val → Store → Spec → Prop} (hx : At s2 x σ) (O : Ok F W μ σ) (E : EnvOk W σ env2 cap ρ fun x => Uses g x ∨ Uses b x) (T : TailOk F tl K env2 W σ) (kp : Kept n W0 σ0 W σ) (hl : σ0.sp.toNat < 2 ^ 15)
    {rest : Store → Res} (D : Ends F P N (Out F fin tl K W0 σ0) k ((evalE ap N Γ g ρ μ).bind fun c μ => match c with | .bool true => evalE ap N Γ b ρ μ | .bool false => rest μ | _ => .wrong))
    (next : ∀ W' τ μ' j, k ≤ j → Room τ → Kept 0 W0 σ0 W' τ → Ok F W' μ' τ → Ends F P N (Out F fin tl K W0 σ0) j (rest μ') → Must F P j (τ.at (popAny n q).cp)) : Must F P k x := by
  have x3 := comp_ext g h3 w
  have B := br_adds x3.wf plain_br.1 rfl
  have x4 := comp_ext b h4 B.1.ext.wf
  have x5 := popAny_ext x4.wf n
  have C := br_adds x5.1.wf plain_br.2.1 rfl
  have l3 := x3.le; have l33 := x3.wf.le; have l4 := x4.le; have l5 := x5.1.le; have l55 := x5.1.wf.le; have fb := B.1.fz; have fc := C.1.fz; have cb := B.1.cp
  have e34 := x4.trans (x5.1.trans C.1.ext)
  have s3a := ag.pull (Z := (· = s3.cp + 1)) (e34.x fun _ => False) (Nat.le_refl _) fun w h1 h2 h3 => ⟨by omega, id⟩
  have a3 : AgreeH F s3 s2.fz s3.fz := (s3a.pull (Z := fun _ => False) (B.1.ext.x fun _ => False) (Nat.le_refl _) fun w h1 h2 _ => ⟨by omega, id⟩).whole fun _ _ _ => id
  have hol := x3.wf.holes
  have s3w : ∀ z, s3.fz ≤ z → z < s3.cp → F.get z = some (word (s3.code z)) := fun z h1 h2 => by
    rw [s3a z (by omega) (by omega) (fun it hi => by rw [br_pending] at hi; have := hol it hi; omega) (by omega), B.1.same z h2]
  have g1 : F.get s3.cp = some (word (86 : Nat)) := by
    rw [s3a _ (by omega) (by omega) (fun it hi => by rw [br_pending] at hi; have := hol it hi; omega) (by omega), B.2]
  have s4a : Settled F ((popAny n s4).br 84) (s3.br 86).fz ((popAny n s4).br 84).fz (· = (popAny n s4).cp + 1) := fun z h1 h2 h3 h4 => ag z (by omega) h2 h3 (by omega)
  refine hg Γ cap false env2 s2 s3 h3 w a3 ((it.left x4).left B.1.ext) W x σ ρ μ k P K hx O (E.sub fun x h => .inl h) .no (D.bind fun c μ1 j y hj hy D => ?_)
  rcases hy with ⟨W1, τ, hy, rv, kq, O1⟩ | ⟨h, _⟩
  case inr => cases h
  refine Must.settle x3.wf hy s3w fun j2 hj2 rm => ?_
  cases c with
  | int _ => exact D.elim
  | ref _ => exact D.elim
  | clo _ _ _ _ _ => exact D.elim
  | pap _ _ _ _ _ _ => exact D.elim
  | block _ _ => exact D.elim
  | bool c =>
    refine .step (ifnot_step g1 g3 c rv) ?_
    cases c with
    | true =>
      simp only [if_true]
      exact body_run hb h4 B.1.ext.wf s4a g2 (it.right (by omega)) (B.1.at.2 ⟨by rw [cb], rm⟩) O1 ((E.sub fun x h => .inr h).kept kq) (T.kept kq) (kp.trans kq) hl (D.later (by omega))
    | false =>
      simp only [Bool.false_eq_true, if_false]
      exact popAny_ok wq n aq ((at_none tq).2 ⟨rfl, rm⟩) O1 (kp.trans kq) hl fun j3 υ hj3 rm3 kr O3 _ => next W1 υ μ1 j3 (by omega) rm3 kr O3 (D.later (by omega))

theorem Out.after {fin : Nat} {tl : Bool} {K : Val → Store → Spec → Prop} {r : Res} (kp : Kept 0 W0 σ0 W σ) (D : Ends F P N (Out F fin tl K W0 σ0) k r) : Ends F P N (Out F fin tl K W σ) k r :=
  D.imp fun v μ y h => h.imp_left fun ⟨W', τ, e, rm, r, kq, O⟩ => ⟨W', τ, e, rm, r, kp.trans kq, O⟩

/-! ### One arm after another -/

theorem popAny_keeps {q : St} (w : WF q) (n : Nat) {t : St} {a : Nat} (h : AgreeH F (popAny n q).here a (popAny n q).here.fz) (l : a ≤ q.fz) : AgreeH F (popAny n q) q.fz (popAny n q).cp := by
  have x := popAny_ext w n
  have y := here_ext x.1.wf
  exact fun z h1 h2 hp => h z (by omega) (by rw [y.2.2]; exact h2) hp

theorem uses_arm {p : Pat} {b : Expr} {r : List (Pat × Option Expr × Expr)} {bs : Locals} {env2 cap : List String} {ρ : Locals} (E : EnvOk W σ env2 cap (bs ++ ρ) fun x => (Uses b x ∧ x ∉ p.vars []) ∨ x ∈ p.vars []) :
    EnvOk W σ env2 cap (bs ++ ρ) (Uses b) := E.sub fun x h => (Classical.em (x ∈ p.vars [])).elim .inr fun c => .inl ⟨h, c⟩

/-- What is known of the arms of a match. -/
def ArmsOk (F : Mem) (ap : Val → List Val → Store → Res) (N : Nat) (arms : List (Pat × Option Expr × Expr)) : Prop :=
  ∀ a, a ∈ arms → (∀ g, a.2.1 = some g → Correct F ap N g) ∧ Correct F ap N a.2.2

/-- comp_match_chain. -/
theorem chain_ok {cap env : List String} {tl : Bool} {fin : Nat} {K : Val → Store → Spec → Prop} (he : 0 < env.length) : ∀ {arms : List (Pat × Option Expr × Expr)} {ends ends' : List Nat} {s t : St}, ArmsOk F ap N arms →
    compChain Γ cap tl env arms ends s = some (t, ends') → WF s → (∀ a, a ∈ ends → a < s.fz) → Settled F t s.fz t.fz (· ∈ ends') → Items F Γ t s.fz → (∀ a, a ∈ ends' → s.fz ≤ a → (∀ it, it ∈ t.pending → it.pos ≠ a) → F.get a = some (word ((fin : Int) - a))) →
    ∀ {W : World} {σ x : Spec} {μ : Store} {k : Nat} {P : Nat → Spec → Prop} {ρ : Locals} {v : Val}, At s x σ → Ok F W μ σ → VR W v (σ.stack (slot σ.sp.toNat)) → EnvOk W σ env cap ρ (UsesArms arms) → TailOk F tl K env W σ →
    Ends F P N (Out F fin tl K W σ) k (evalArms ap N Γ arms v ρ μ) → Must F P k x
  | [], ends, ends', s, t, H, h, w, old, ag, it, hf, W, σ, x, μ, k, P, ρ, v, hx, O, tp, E, T, D => by
    simp only [compChain] at h; cases h
    simp only [evalArms] at D
    have hl := E.len
    exact failure_ok w (ag.whole fun z h1 h2 hm => by have := old z hm; omega) hx O (by omega) D
  | (p, none, b) :: r, ends, ends', s, t, H, h, w, old, ag, it, hf, W, σ, x, μ, k, P, ρ, v, hx, O, tp, E, T, D => by
    simp only [compChain, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨s1, fails⟩, h1, ⟨env2, n, s2⟩, h2, s3, h3, h4⟩ := h
    simp only at h2 h3 h4
    have hl := E.len
    have hb := (H _ (List.mem_cons_self ..)).2
    have x1 := compTest_ext p h1 w
    have x2 := compBind_ext p h2 x1.ext.wf
    have x3 := comp_ext b h3 x2.1.wf
    have yp := popAny_ext x3.wf n
    have C := br_adds yp.1.wf plain_br.2.1 rfl
    obtain ⟨x5, t5, f5, c5, p5, l5⟩ := armEnd_ext x3.wf n
    have y5 := here_ext C.1.ext.wf
    obtain ⟨R, val⟩ := patches_ok x5.wf t5 fails ((popAny n s3).br 84).here.cp
    have x6 := compChain_ext r h4 R.ex.wf
    obtain ⟨u, e1, nd, hr⟩ := x6.new
    obtain ⟨lf, ef, _, hlf⟩ := x1.new
    rw [List.append_nil] at ef; subst ef
    have a1 := x1.ext.le; have a2 := x2.1.le; have a3 := x3.le; have a5 := x5.le; have a6 := x6.ext.le; have rf := R.fz; have rc := R.cp; have fc := C.1.fz; have yl := yp.1.le; have yw := yp.1.wf.le
    have away : ∀ z, s.fz ≤ z → z < ((popAny n s3).br 84).fz → z ≠ (popAny n s3).cp + 1 → z ∉ ends' := fun z g1 g2 g3 hm => by
      rw [e1] at hm
      rcases List.mem_append.1 hm with hm | hm
      · have := hr z hm; omega
      · rcases List.mem_cons.1 hm with hm | hm
        · exact g3 hm
        · have := old z hm; omega
    -- where a value goes that does not match
    have E5t : ExtX ((popAny n s3).br 84).here t (· ∈ fails) := R.ex.trans (x6.ext.x _)
    have EBt : ExtX ((popAny n s3).br 84) t (· ∈ fails) := (y5.1.x _).trans E5t
    have E2B : Ext s2 ((popAny n s3).br 84) := x3.trans (yp.1.trans C.1.ext)
    have agB : Settled F ((popAny n s3).br 84) s2.fz ((popAny n s3).br 84).fz (· = (popAny n s3).cp + 1) := ag.pull EBt (by omega) fun z g1 g2 g3 => ⟨away z (by omega) g2 g3, fun hm => by have := hlf z hm; omega⟩
    have ag2 : AgreeH F s2 s1.fz s2.fz := (ag.pull (Z := fun _ => False) ((E2B.x _).trans EBt) (by omega) fun z g1 g2 _ => ⟨away z (by omega) (by omega) (by omega), fun hm => by have := hlf z hm; omega⟩).whole fun _ _ _ => id
    have pend1 : ∀ it, it ∈ s1.pending → it.pos < s.fz := fun it hi => w.holes it (x1.pend ▸ hi)
    have tc : TestCode F s s1 fails ((popAny n s3).br 84).here.cp := by
      refine ⟨fun z g1 g2 g3 => ?_, fun a ha _ => ?_⟩
      · exact ag.pull (Z := (· ∈ fails)) ((((x2.1.trans E2B)).x _).trans EBt) (Nat.le_refl _) (fun z g1 g2 g3 => ⟨away z g1 (by omega) (by omega), g3⟩) z g1 g2 (fun it hi => by have := pend1 it hi; omega) g3
      · have hh := hlf a ha
        rw [ag a (by omega) (by omega) (fun it hi => ?_) (away a (by omega) (by omega) (by omega)), x6.ext.same a (by omega), val a ha]
        obtain ⟨l7, e7, r7⟩ := (((x2.1.trans E2B).x _).trans EBt).new
        rw [e7] at hi
        rcases List.mem_append.1 hi with hi | hi
        · have := r7 it hi; omega
        · have := pend1 it hi; omega
    have g2 : F.get ((popAny n s3).cp + 1) = some (word ((fin : Int) - ((popAny n s3).cp + 1 : Nat))) := hf _ (by rw [e1]; exact List.mem_append_right _ (List.mem_cons_self ..)) (by omega) (no_item EBt (by omega) fun it hi => by rw [br_pending, yp.2] at hi; have := x3.wf.holes it hi; omega)
    simp only [evalArms] at D
    cases hp : p.fit Γ μ v with
    | none => rw [hp] at D; exact D.elim
    | some res =>
      rw [hp] at D
      have TT : TestOk F W μ v ((popAny n s3).br 84).here.cp s s1 [] fails res := test_ok' (path := []) p h1 w rfl hp
      refine TT tc (fun a h => by cases h) σ x k P hx O tp (by omega) (fun j y τ ⟨bs, hbs⟩ hj hy kp O1 => ?_) fun j τ a hn _ _ hj rm kp O1 => ?_
      · subst hbs; simp only at D
        have hs := kp.sp
        refine bind_ok p h2 x1.ext.wf rfl hp ag2 τ y j P ρ (fun x => Uses b x ∧ x ∉ p.vars []) hy O1 (by rw [Nat.add_zero]; exact top_kept tp kp (by omega)) (by omega) ((E.sub fun x h => .inl h).kept kp) fun j2 y2 υ m hj2 en el hy2 kq O2 E2 => ?_
        rw [Nat.zero_add] at en; subst en
        have T2 : TailOk F tl K env2 W υ := ((T.kept kp).kept kq).names (by simp [el]; omega)
        exact body_run hb h3 x2.1.wf agB g2 (it.pull (((yp.1.trans C.1.ext).x _).trans EBt) (by omega)) hy2 O2 (uses_arm (r := r) E2) T2 (by have := kp.trans kq; rw [Nat.zero_add] at this; exact this) (by omega) (D.later (by omega))
      · subst hn; simp only at D
        have hs := kp.sp
        refine chain_ok he (fun a ha => H a (List.mem_cons_of_mem _ ha)) h4 R.ex.wf (fun a ha => ?_) (fun z g1 g2 g3 g4 => ag z (by omega) g2 g3 g4) (it.right (by omega)) (fun a ha g1 => hf a ha (by omega))
          ((at_none R.tent).2 ⟨by rw [rc], rm⟩) O1 (top_kept tp kp (by omega)) ((E.sub fun x h => .inr h).kept kp) (T.kept kp) (Out.after kp (D.later hj))
        rcases List.mem_cons.1 ha with ha | ha
        · omega
        · have := old a ha; omega
  | (p, some g, b) :: r, ends, ends', s, t, H, h, w, old, ag, it, hf, W, σ, x, μ, k, P, ρ, v, hx, O, tp, E, T, D => by
    simp only [compChain, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨s1, fails⟩, h1, ⟨env2, n, s2⟩, h2, s3, h3, s4, h4, h5⟩ := h
    simp only at h2 h3 h4 h5
    have hl := E.len
    have hb := (H _ (List.mem_cons_self ..)).2
    have hg := (H _ (List.mem_cons_self ..)).1 g rfl
    have x1 := compTest_ext p h1 w
    have x2 := compBind_ext p h2 x1.ext.wf
    have x3 := comp_ext g h3 x2.1.wf
    have B := br_adds x3.wf plain_br.1 rfl
    have x4 := comp_ext b h4 B.1.ext.wf
    have yp := popAny_ext x4.wf n
    have C := br_adds yp.1.wf plain_br.2.1 rfl
    obtain ⟨x5, t5, f5, c5, p5, l5⟩ := armEnd_ext x4.wf n
    have y5 := here_ext C.1.ext.wf
    obtain ⟨wq, tq, fq, cq⟩ := patch_wf x5.wf t5 (s3.cp + 1) ((popAny n s4).br 84).here.cp
    obtain ⟨x7, t7, f7, p7, l7, _⟩ := whenEnd_ext (g := s3.cp) x5 t5 x5.le n (fun x => x = s3.cp + 1) rfl
    have q7 := (here_ext (popAny_ext wq n).1.wf)
    have xq := (popAny_ext wq n).1
    generalize hq : ((popAny n s4).br 84).here.patch (s3.cp + 1) ((popAny n s4).br 84).here.cp = q at *
    obtain ⟨R, val⟩ := patches_ok x7.wf t7 fails (popAny n q).here.cp
    have x6 := compChain_ext r h5 R.ex.wf
    obtain ⟨u, e1, nd, hr⟩ := x6.new
    obtain ⟨lf, ef, _, hlf⟩ := x1.new
    rw [List.append_nil] at ef; subst ef
    have a1 := x1.ext.le; have a2 := x2.1.le; have a3 := x3.le; have a33 := x3.wf.le; have a4 := x4.le; have a5 := x5.le; have a6 := x6.ext.le; have rf := R.fz; have rc := R.cp; have fb := B.1.fz; have fc := C.1.fz; have yl := yp.1.le; have yw := yp.1.wf.le
    have aq := xq.le; have aq2 := q7.1.le
    have away : ∀ z, s.fz ≤ z → z < (popAny n q).here.fz → z ≠ (popAny n s4).cp + 1 → z ∉ ends' := fun z g1 g2 g3 hm => by
      rw [e1] at hm
      rcases List.mem_append.1 hm with hm | hm
      · have := hr z hm; omega
      · rcases List.mem_cons.1 hm with hm | hm
        · exact g3 hm
        · have := old z hm; omega
    let Y : Nat → Prop := fun x => x ∈ fails ∨ x = s3.cp + 1
    have Evt : ExtX (popAny n q).here t (· ∈ fails) := R.ex.trans (x6.ext.x _)
    have EvtY : ExtX (popAny n q).here t Y := ⟨Evt.wf, Evt.le, fun z g1 g2 => Evt.same z g1 fun h => g2 (.inl h), Evt.new⟩
    have hqX : ExtX ((popAny n s4).br 84).here q Y := by
      have R2 : Recode ((popAny n s4).br 84).here q (· = s3.cp + 1) := by
        rw [← hq]; exact .of x5.wf t5 rfl fun w hw => upd_other hw
      exact ⟨R2.ex.wf, R2.ex.le, fun z g1 g2 => R2.ex.same z g1 fun h => g2 (.inr h), R2.ex.new⟩
    have EBt : ExtX ((popAny n s4).br 84) t Y := (y5.1.x _).trans (hqX.trans (((xq.trans q7.1).x _).trans EvtY))
    have E4B : Ext s4 ((popAny n s4).br 84) := yp.1.trans C.1.ext
    have E2B : Ext s2 ((popAny n s4).br 84) := x3.trans (B.1.ext.trans (x4.trans E4B))
    have agB : Settled F ((popAny n s4).br 84) s2.fz ((popAny n s4).br 84).fz fun w => w = (popAny n s4).cp + 1 ∨ w = s3.cp + 1 := ag.pull EBt (by omega) fun z g1 g2 g3 => ⟨away z (by omega) (by omega) fun h => g3 (.inl h), fun hm => by
      rcases hm with hm | hm
      · have := hlf z hm; omega
      · exact g3 (.inr hm)⟩
    have ag2 : AgreeH F s2 s1.fz s2.fz := (ag.pull (Z := fun _ => False) ((E2B.x _).trans EBt) (by omega) fun z g1 g2 _ => ⟨away z (by omega) (by omega) (by omega), fun hm => by
      rcases hm with hm | hm
      · have := hlf z hm; omega
      · omega⟩).whole fun _ _ _ => id
    have pend1 : ∀ it, it ∈ s1.pending → it.pos < s.fz := fun it hi => w.holes it (x1.pend ▸ hi)
    have E1t : ExtX s1 t Y := ((x2.1.trans E2B).x _).trans EBt
    have tc : TestCode F s s1 fails (popAny n q).here.cp := by
      refine ⟨fun z g1 g2 g3 => ?_, fun a ha _ => ?_⟩
      · exact ag.pull (Z := (· ∈ fails)) E1t (Nat.le_refl _) (fun z g1 g2 g3 => ⟨away z g1 (by omega) (by omega), fun hm => hm.elim g3 (by omega)⟩) z g1 g2 (fun it hi => by have := pend1 it hi; omega) g3
      · have hh := hlf a ha
        rw [ag a (by omega) (by omega) (fun it hi => ?_) (away a (by omega) (by omega) (by omega)), x6.ext.same a (by omega), val a ha]
        obtain ⟨l7, e7, r7⟩ := E1t.new
        rw [e7] at hi
        rcases List.mem_append.1 hi with hi | hi
        · have := r7 it hi; omega
        · have := pend1 it hi; omega
    have g2 : F.get ((popAny n s4).cp + 1) = some (word ((fin : Int) - ((popAny n s4).cp + 1 : Nat))) := hf _ (by rw [e1]; exact List.mem_append_right _ (List.mem_cons_self ..)) (by omega) (no_item EBt (by omega) fun it hi => by rw [br_pending, yp.2] at hi; have := x4.wf.holes it hi; omega)
    have agv : AgreeH F (popAny n q).here q.fz (popAny n q).here.fz := (ag.pull (Z := fun _ => False) Evt (by omega) fun z g1 g2 _ => ⟨away z (by omega) g2 (by omega), fun hm => by have := hlf z hm; omega⟩).whole fun _ _ _ => id
    have pend3 : ∀ it, it ∈ (s3.br 86).pending → it.pos < s3.fz := fun it hi => x3.wf.holes it (by rw [br_pending] at hi; exact hi)
    have g3 : F.get (s3.cp + 1) = some (word ((q.cp : Int) - (s3.cp + 1 : Nat))) := by
      have hnf : s3.cp + 1 ∉ fails := fun h => by have := hlf _ h; omega
      rw [ag _ (by omega) (by omega) (fun it hi => ?_) (away _ (by omega) (by omega) (by omega)), Evt.same _ (by omega) hnf]
      · rw [show (popAny n q).here.code (s3.cp + 1) = (popAny n q).code (s3.cp + 1) from rfl, xq.same _ (by omega), cq, ← hq]; exact congrArg _ (congrArg _ upd_same)
      · obtain ⟨l7, e7, r7⟩ := (((x4.trans E4B).x _).trans EBt).new
        rw [e7] at hi
        rcases List.mem_append.1 hi with hi | hi
        · have := r7 it hi; omega
        · have := pend3 it hi; omega
    simp only [evalArms] at D
    have rest : ∀ {W' τ μ' j}, k ≤ j → Room τ → Kept 0 W σ W' τ → Ok F W' μ' τ → Ends F P N (Out F fin tl K W σ) j (evalArms ap N Γ r v ρ μ') → Must F P j (τ.at (popAny n q).cp) := by
      intro W' τ μ' j hj rm kp O1 D
      have hs := kp.sp
      refine chain_ok he (fun a ha => H a (List.mem_cons_of_mem _ ha)) h5 R.ex.wf (fun a ha => ?_) (fun z g1 g2 g3 g4 => ag z (by omega) g2 g3 g4) (it.right (by omega)) (fun a ha g1 => hf a ha (by omega))
        ((at_none R.tent).2 ⟨by rw [rc]; rfl, rm⟩) O1 (top_kept tp kp (by omega)) ((E.sub fun x h => .inr h).kept kp) (T.kept kp) (Out.after kp D)
      rcases List.mem_cons.1 ha with ha | ha
      · omega
      · have := old a ha; omega
    cases hp : p.fit Γ μ v with
    | none => rw [hp] at D; exact D.elim
    | some res =>
      rw [hp] at D
      have TT : TestOk F W μ v (popAny n q).here.cp s s1 [] fails res := test_ok' (path := []) p h1 w rfl hp
      refine TT tc (fun a h => by cases h) σ x k P hx O tp (by omega) (fun j y τ ⟨bs, hbs⟩ hj hy kp O1 => ?_) fun j τ a hn _ _ hj rm kp O1 => ?_
      · subst hbs; simp only at D
        have hs := kp.sp
        refine bind_ok p h2 x1.ext.wf rfl hp ag2 τ y j P ρ (fun x => (Uses g x ∨ Uses b x) ∧ x ∉ p.vars []) hy O1 (by rw [Nat.add_zero]; exact top_kept tp kp (by omega)) (by omega) ((E.sub fun x h => .inl h).kept kp) fun j2 y2 υ m hj2 en el hy2 kq O2 E2 => ?_
        rw [Nat.zero_add] at en; subst en
        have T2 : TailOk F tl K env2 W υ := ((T.kept kp).kept kq).names (by simp [el]; omega)
        have E2 : EnvOk W υ env2 cap (bs ++ ρ) fun x => Uses g x ∨ Uses b x := E2.sub fun x h => (Classical.em (x ∈ p.vars [])).elim .inr fun c => .inl ⟨h, c⟩
        exact guard_run hg hb h3 h4 x2.1.wf agB g2 g3 wq tq (popAny_keeps (t := t) wq n agv (Nat.le_refl _)) (it.pull ((E4B.x _).trans EBt) (by omega)) hy2 O2 E2 T2 (by have := kp.trans kq; rw [Nat.zero_add] at this; exact this) (by omega)
          (rest := evalArms ap N Γ r v ρ) (D.later (by omega)) fun W' τ' μ' j' hj' rm' kp' O' D' => rest (by omega) rm' kp' O' D'
      · subst hn; simp only at D
        exact rest hj rm kp O1 (D.later hj)

/-! ### All arms behind one SWITCH -/

theorem labels_keep {cap env : List String} {tl : Bool} {pats : List Pat} : ∀ {arms : List (Pat × Option Expr × Expr)} {i : Nat} {l l' : Loose} {s t : St}, compSwitch Γ cap tl env pats arms i l s = some (t, l') → ∀ m, m < i → l'.labels.lookup m = l.labels.lookup m
  | [], i, l, l', s, t, h, m, hm => by simp only [compSwitch] at h; cases h; rfl
  | (p, none, b) :: r, i, l, l', s, t, h, m, hm => by
    simp only [compSwitch, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, _, _, _, _, _, h⟩ := h
    rw [labels_keep h m (by omega)]
    have : (m == i) = false := by simp; omega
    simp [List.lookup, this]
  | (p, some g, b) :: r, i, l, l', s, t, h, m, hm => by
    simp only [compSwitch, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, _, _, _, _, _, _, _, h⟩ := h
    rw [labels_keep h m (by omega)]
    have : (m == i) = false := by simp; omega
    simp [List.lookup, this]

theorem next_go {i j : Nat} : ∀ {ps : List Pat} {k : Nat}, i < k → nextArm Γ i (.at j) k ps = firstArm Γ j k ps
  | [], k, _ => rfl
  | p :: r, k, h => by
    simp only [nextArm, firstArm, next_go (ps := r) (show i < k + 1 by omega)]
    have : (k > i ∧ (armSlot Γ p).meets (.at j) = true) ↔ (armSlot Γ p = .at j ∨ armSlot Γ p = .any) := by simp [Slot.meets, h]
    simp only [this]
/-- The next arm for the same constructor is the first one for it among those that follow. -/
theorem next_first {i j : Nat} : ∀ {ps : List Pat} {k : Nat}, k ≤ i + 1 → nextArm Γ i (.at j) k ps = firstArm Γ j (i + 1) (ps.drop (i + 1 - k))
  | ps, k, h => by
    by_cases e : k = i + 1
    · subst e; rw [Nat.sub_self]; exact next_go (by omega)
    · cases ps with
      | nil => simp [nextArm, firstArm]
      | cons p r =>
        simp only [nextArm]
        rw [if_neg (by omega), next_first (ps := r) (by omega), show i + 1 - k = (i + 1 - (k + 1)) + 1 by omega, List.drop_succ_cons]

theorem entry_one {c b i j : Nat} {v : Val} (h : entry c b v i) (g : entry c b v j) : i = j := by
  cases v <;> simp only [entry] at h g
  · omega
  · omega

/-- The arm may take the value: it goes with the value's entry, or takes anything. -/
theorem subTest_ok {c b j tgt : Nat} {p : Pat} {v : Val} {s t : St} {fails : List Nat} {r : Option Locals} (hc : ∀ q ps, p = .con q ps → ∃ k, Γ.ctors q = some k ∧ k.consts = c ∧ k.blocks = b) (e : entry c b v j)
    (ha : armSlot Γ p = .at j ∨ armSlot Γ p = .any) (h : subTest Γ p s = some (t, fails)) (w : WF s) (hf : p.fit Γ μ v = some r) : TestOk F W μ v tgt s t [] fails r := by
  cases p with
  | con q ps =>
    obtain ⟨k, hk, rfl, rfl⟩ := hc q ps rfl
    obtain ⟨j', e', h1, h2⟩ := con_fit hk hf
    have := entry_one e e'; subst this
    simp only [armSlot, hk, Slot.at.injEq, reduceCtorEq, or_false] at ha
    exact testAll_ok (path := []) ps h w rfl (h2 ha.symm).1
  | wild => simp only [subTest] at h; cases h; simp only [Pat.fit] at hf; cases hf; exact .refl
  | var x => simp only [subTest] at h; cases h; simp only [Pat.fit] at hf; cases hf; exact .refl
  | _ => simp [armSlot] at ha

/-- An arm for another constructor does not match. -/
theorem other_arm {c b j : Nat} {p : Pat} {v : Val} {r : Option Locals} (hc : ∀ q ps, p = .con q ps → ∃ k, Γ.ctors q = some k ∧ k.consts = c ∧ k.blocks = b) (hn : (∃ q ps, p = .con q ps) ∨ p = .wild ∨ ∃ x, p = .var x)
    (e : entry c b v j) (ha : ¬ (armSlot Γ p = .at j ∨ armSlot Γ p = .any)) (hf : p.fit Γ μ v = some r) : r = none := by
  rcases hn with ⟨q, ps, rfl⟩ | rfl | ⟨x, rfl⟩
  · obtain ⟨k, hk, rfl, rfl⟩ := hc q ps rfl
    obtain ⟨j', e', h1, h2⟩ := con_fit hk hf
    have := entry_one e e'; subst this
    refine h1 fun h => ha (.inl ?_)
    simp only [armSlot, hk]; rw [h]
  · simp [armSlot] at ha
  · simp [armSlot] at ha

/-- What the end of a SWITCH provides for its arms: where each pattern's branches lead, and that nothing goes to `place none` unless Match_failure is raised there. -/
structure Ends' (F : Mem) (place : Option Nat → Nat) (l' : Loose) (pd : List Item) (failed fin a : Nat) (isOpen : Prop) : Prop where
  ends : ∀ x, x ∈ l'.ends → a ≤ x → (∀ it, it ∈ pd → it.pos ≠ x) → F.get x = some (word ((fin : Int) - x))
  pend : ∀ q, q ∈ l'.pend → a ≤ q.2 → (∀ it, it ∈ pd → it.pos ≠ q.2) → F.get q.2 = some (word ((place q.1 : Int) - q.2))
  labels : ∀ m, place (some m) = (l'.labels.lookup m).getD failed
  opens : ∀ q, q ∈ l'.pend → q.1 = none → isOpen
theorem Ends'.right {place : Option Nat → Nat} {l' : Loose} {pd : List Item} {failed fin a a' : Nat} {o : Prop} (h : Ends' F place l' pd failed fin a o) (l : a ≤ a') : Ends' F place l' pd failed fin a' o :=
  ⟨fun x hx g => h.ends x hx (by omega), fun q hq g => h.pend q hq (by omega), h.labels, h.opens⟩

theorem switch_arms {cap env : List String} {tl : Bool} {fin failed c b j : Nat} {K : Val → Store → Spec → Prop} {pats : List Pat} {isOpen : Prop} {place : Option Nat → Nat} (he : 0 < env.length)
    (hno : isOpen → ∀ {W : World} {σ : Spec} {μ : Store} {k : Nat} {P : Nat → Spec → Prop}, Room σ → Ok F W μ σ → σ.sp.toNat < 2 ^ 15 - 1 → (∀ j y, k ≤ j → Failed F y → Must F P j y) → Must F P k (σ.at (place none))) :
    ∀ {arms : List (Pat × Option Expr × Expr)} {i : Nat} {l l' : Loose} {s t : St}, ArmsOk F ap N arms → (∀ a, a ∈ arms → NoWhen a) → (∀ a, a ∈ arms → ∀ q ps, a.1 = .con q ps → ∃ k, Γ.ctors q = some k ∧ k.consts = c ∧ k.blocks = b) →
    compSwitch Γ cap tl env pats arms i l s = some (t, l') → pats.drop i = arms.map (·.1) → WF s → (∀ a, a ∈ l.pend.map (·.2) ++ l.ends → a < s.fz) → Settled F t s.fz t.fz (· ∈ l'.pend.map (·.2) ++ l'.ends) → Items F Γ t s.fz →
    Ends' F place l' t.pending failed fin s.fz isOpen →
    ∀ {W : World} {σ : Spec} {μ : Store} {k : Nat} {P : Nat → Spec → Prop} {ρ : Locals} {v : Val}, Room σ → Ok F W μ σ → VR W v (σ.stack (slot σ.sp.toNat)) → EnvOk W σ env cap ρ (UsesArms arms) → TailOk F tl K env W σ → entry c b v j →
    (firstArm Γ j i (arms.map (·.1)) = none → isOpen) → Ends F P N (Out F fin tl K W σ) k (evalArms ap N Γ arms v ρ μ) → Must F P k (σ.at (place (firstArm Γ j i (arms.map (·.1)))))
  | [], i, l, l', s, t, H, nw, hc, h, dr, w, old, ag, it, en', W, σ, μ, k, P, ρ, v, rm, O, tp, E, T, e, hop, D => by
    simp only [evalArms] at D
    have hl := E.len
    exact hno (hop rfl) rm O (by omega) D
  | (p, none, b') :: r, i, l, l', s, t, H, nw, hc, h, dr, w, old, ag, it, en', W, σ, μ, k, P, ρ, v, rm, O, tp, E, T, e, hop, D => by
    simp only [compSwitch, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨s1, fails⟩, h1, ⟨env2, n, s2⟩, h2, s3, h3, h4⟩ := h
    simp only at h2 h3 h4
    have hl := E.len
    have hb := (H _ (List.mem_cons_self ..)).2
    have x0 := here_ext w
    have x1 := subTest_ext h1 x0.1.wf fun ps h => testAll_ext ps h
    have x2 := compBind_ext p h2 x1.ext.wf
    have x3 := comp_ext b' h3 x2.1.wf
    have yp := popAny_ext x3.wf n
    have C := br_adds yp.1.wf plain_br.2.1 rfl
    have x6 := compSwitch_ext r h4 C.1.ext.wf
    obtain ⟨u, m, e1, e2, nd, hr⟩ := x6.new
    obtain ⟨lf, ef, _, hlf⟩ := x1.new
    rw [List.append_nil] at ef; subst ef
    have a0 := x0.1.le; have a1 := x1.ext.le; have a2 := x2.1.le; have a3 := x3.le; have a6 := x6.ext.le; have fc := C.1.fz; have yl := yp.1.le; have yw := yp.1.wf.le; have wl := w.le; have f0 := x0.2.2
    generalize hnx : nextArm Γ i (armSlot Γ p) 0 pats = nxt at *
    have mem : ∀ z, z ∈ l'.pend.map (·.2) ++ l'.ends ↔ (z ∈ u.map (·.2) ++ m ∨ z ∈ fails ∨ z = (popAny n s3).cp + 1 ∨ z ∈ l.pend.map (·.2) ++ l.ends) := fun z => by
      rw [e1, e2]
      have : ((fails.map fun a => (nxt, a)).reverse).map (·.2) = fails.reverse := by rw [List.map_reverse, List.map_map]; simp [Function.comp_def]
      rw [List.map_append, List.map_append, this]; simp only [List.mem_append, List.mem_reverse, List.mem_cons]; grind
    have away : ∀ z, s.fz ≤ z → z < ((popAny n s3).br 84).fz → z ≠ (popAny n s3).cp + 1 → z ∉ fails → z ∉ l'.pend.map (·.2) ++ l'.ends := fun z g1 g2 g3 g4 hm => by
      rcases (mem z).1 hm with hm | hm | hm | hm
      · have := hr z hm; omega
      · exact g4 hm
      · exact g3 hm
      · have := old z hm; omega
    have E2B : Ext s2 ((popAny n s3).br 84) := x3.trans (yp.1.trans C.1.ext)
    have agB : Settled F ((popAny n s3).br 84) s2.fz ((popAny n s3).br 84).fz (· = (popAny n s3).cp + 1) := ag.pull (x6.ext.x fun _ => False) (by omega) fun z g1 g2 g3 => ⟨away z (by omega) g2 g3 fun hm => by have := hlf z hm; omega, id⟩
    have ag2 : AgreeH F s2 s1.fz s2.fz := (ag.pull (Z := fun _ => False) ((E2B.trans x6.ext).x fun _ => False) (by omega) fun z g1 g2 _ => ⟨away z (by omega) (by omega) (by omega) fun hm => by have := hlf z hm; omega, id⟩).whole fun _ _ _ => id
    have pend1 : ∀ it, it ∈ s1.pending → it.pos < s.fz := fun it hi => w.holes it (by rw [x1.pend] at hi; exact hi)
    have pin : ∀ a, a ∈ fails → (nxt, a) ∈ l'.pend := fun a ha => by rw [e1]; simp only [List.mem_append, List.mem_reverse, List.mem_map]; exact .inr (.inl ⟨a, ha, rfl⟩)
    have tc : TestCode F s.here s1 fails (place nxt) := by
      refine ⟨fun z g1 g2 g3 => ?_, fun a ha g1 => ?_⟩
      · exact ag.pull (Z := (· ∈ fails)) ((x2.1.trans (E2B.trans x6.ext)).x fun _ => False) (by omega) (fun z g1 g2 g3 => ⟨away z g1 (by omega) (by omega) g3, id⟩) z (by omega) g2 (fun it hi => by have := pend1 it hi; omega) g3
      · have := hlf a ha
        exact en'.pend _ (pin a ha) (by show s.fz ≤ a; omega) (no_item ((x2.1.trans (E2B.trans x6.ext)).x fun _ => False) (by show a < _; omega) fun it hi => by have := pend1 it hi; show it.pos ≠ a; omega)
    have g2 : F.get ((popAny n s3).cp + 1) = some (word ((fin : Int) - ((popAny n s3).cp + 1 : Nat))) := en'.ends _ (by rw [e2]; exact List.mem_append_right _ (List.mem_cons_self ..)) (by omega) (no_item (x6.ext.x fun _ => False) (by omega) fun it hi => by rw [br_pending, yp.2] at hi; have := x3.wf.holes it hi; omega)
    have dr' : pats.drop (i + 1) = r.map (·.1) := by rw [← List.drop_drop (i := 1) (j := i)]; rw [dr]; rfl
    -- the arms after this one
    have rest : ∀ {W' : World} {τ : Spec} {k' : Nat} {P' : Nat → Spec → Prop}, Room τ → Kept 0 W σ W' τ → Ok F W' μ τ → (firstArm Γ j (i + 1) (r.map (·.1)) = none → isOpen) → Ends F P' N (Out F fin tl K W σ) k' (evalArms ap N Γ r v ρ μ) →
        Must F P' k' (τ.at (place (firstArm Γ j (i + 1) (r.map (·.1))))) := fun rm kp O1 hop D =>
      switch_arms he hno (fun a ha => H a (List.mem_cons_of_mem _ ha)) (fun a ha => nw a (List.mem_cons_of_mem _ ha)) (fun a ha => hc a (List.mem_cons_of_mem _ ha)) h4 dr' C.1.ext.wf (fun a ha => by
          simp only at ha
          rcases (show a ∈ fails ∨ a = (popAny n s3).cp + 1 ∨ a ∈ l.pend.map (·.2) ++ l.ends from by
            have : ((fails.map fun a => (nxt, a)).reverse).map (·.2) = fails.reverse := by rw [List.map_reverse, List.map_map]; simp [Function.comp_def]
            rw [List.map_append, this] at ha; simp only [List.mem_append, List.mem_reverse, List.mem_cons] at ha ⊢; grind) with ha | ha | ha
          · have := hlf a ha; omega
          · omega
          · have := old a ha; omega)
        (fun z g1 => ag z (by omega)) (it.right (by omega)) (en'.right (by omega)) rm O1 (top_kept tp kp (by omega)) ((E.sub fun x h => .inr h).kept kp) (T.kept kp) e hop (Out.after kp D)
    simp only [evalArms] at D
    cases hp : p.fit Γ μ v with
    | none => rw [hp] at D; exact D.elim
    | some res =>
      rw [hp] at D
      have hc' := hc _ (List.mem_cons_self ..)
      by_cases ha : armSlot Γ p = .at j ∨ armSlot Γ p = .any
      · -- this arm
        have lab : place (firstArm Γ j i (((p, (none : Option Expr), b') :: r).map (·.1))) = s.here.cp := by
          simp only [List.map_cons, firstArm]
          rw [if_pos ha, en'.labels, labels_keep h4 i (by omega)]; simp [List.lookup]
        rw [lab]
        have TT : TestOk F W μ v (place nxt) s.here s1 [] fails res := subTest_ok hc' e ha h1 x0.1.wf hp
        refine TT tc (fun a h => by cases h) σ _ k P ((at_none x0.2.1).2 ⟨rfl, rm⟩) O tp (by omega) (fun j y τ ⟨bs, hbs⟩ hj hy kp O1 => ?_) fun j' τ a hn haf _ hj rm kp O1 => ?_
        · subst hbs; simp only at D
          have hs := kp.sp
          refine bind_ok p h2 x1.ext.wf rfl hp ag2 τ y j P ρ (fun x => Uses b' x ∧ x ∉ p.vars []) hy O1 (by rw [Nat.add_zero]; exact top_kept tp kp (by omega)) (by omega) ((E.sub fun x h => .inl h).kept kp) fun j2 y2 υ m hj2 en el hy2 kq O2 E2 => ?_
          rw [Nat.zero_add] at en; subst en
          have T2 : TailOk F tl K env2 W υ := ((T.kept kp).kept kq).names (by simp [el]; omega)
          exact body_run hb h3 x2.1.wf agB g2 (it.pull ((yp.1.trans (C.1.ext.trans x6.ext)).x fun _ => False) (by omega)) hy2 O2 (uses_arm (r := r) E2) T2 (by have := kp.trans kq; rw [Nat.zero_add] at this; exact this) (by omega) (D.later (by omega))
        · subst hn; simp only at D
          have hat : armSlot Γ p = .at j := ha.resolve_right fun h => by
            cases p <;> simp only [armSlot] at h <;> first | (simp only [Pat.fit] at hp; cases hp; done) | (cases h; done) | (split at h <;> cases h)
          have en1 : nxt = firstArm Γ j (i + 1) (r.map (·.1)) := by rw [← hnx, hat, next_first (by omega), Nat.sub_zero, dr']
          rw [en1]
          exact rest rm kp O1 (fun h => en'.opens _ (pin a haf) (en1.trans h)) (D.later hj)
      · have hn := other_arm hc' (by rcases nw _ (List.mem_cons_self ..) with ⟨q, ps, h⟩ | ⟨h, _⟩; · exact .inl ⟨q, ps, h⟩
                                     · exact .inr h) e ha hp
        subst hn; simp only at D
        have fs : firstArm Γ j i (((p, (none : Option Expr), b') :: r).map (·.1)) = firstArm Γ j (i + 1) (r.map (·.1)) := by simp only [List.map_cons, firstArm]; rw [if_neg ha]
        rw [fs] at hop ⊢
        exact rest rm (.refl _ _) O hop D
  | (p, some g, b') :: r, i, l, l', s, t, H, nw, hc, h, dr, w, old, ag, it, en', W, σ, μ, k, P, ρ, v, rm, O, tp, E, T, e, hop, D => by
    simp only [compSwitch, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨s1, fails⟩, h1, ⟨env2, n, s2⟩, h2, s3, h3, s4, h4, h5⟩ := h
    simp only at h2 h3 h4 h5
    have hl := E.len
    have hb := (H _ (List.mem_cons_self ..)).2
    have hg := (H _ (List.mem_cons_self ..)).1 g rfl
    have x0 := here_ext w
    have x1 := subTest_ext h1 x0.1.wf fun ps h => testAll_ext ps h
    have x2 := compBind_ext p h2 x1.ext.wf
    have x3 := comp_ext g h3 x2.1.wf
    have B := br_adds x3.wf plain_br.1 rfl
    have x4 := comp_ext b' h4 B.1.ext.wf
    have yp := popAny_ext x4.wf n
    have C := br_adds yp.1.wf plain_br.2.1 rfl
    obtain ⟨x5, t5, f5, c5, p5, l5⟩ := armEnd_ext x4.wf n
    have y5 := here_ext C.1.ext.wf
    obtain ⟨wq, tq, fq, cq⟩ := patch_wf x5.wf t5 (s3.cp + 1) ((popAny n s4).br 84).here.cp
    have xq := (popAny_ext wq n)
    have hqX : ExtX ((popAny n s4).br 84).here (((popAny n s4).br 84).here.patch (s3.cp + 1) ((popAny n s4).br 84).here.cp) (· = s3.cp + 1) :=
      (Recode.of x5.wf t5 rfl fun w hw => upd_other hw).ex
    have hqc : (((popAny n s4).br 84).here.patch (s3.cp + 1) ((popAny n s4).br 84).here.cp).code (s3.cp + 1) = (((popAny n s4).br 84).here.cp : Int) - (s3.cp + 1 : Nat) := upd_same
    generalize hq : ((popAny n s4).br 84).here.patch (s3.cp + 1) ((popAny n s4).br 84).here.cp = q at *
    have C2 := br_adds xq.1.wf plain_br.2.1 rfl
    have x6 := compSwitch_ext r h5 C2.1.ext.wf
    obtain ⟨u, m, e1, e2, nd, hr⟩ := x6.new
    obtain ⟨lf, ef, _, hlf⟩ := x1.new
    rw [List.append_nil] at ef; subst ef
    have a0 := x0.1.le; have a1 := x1.ext.le; have a2 := x2.1.le; have a3 := x3.le; have a33 := x3.wf.le; have a4 := x4.le; have a5 := x5.le; have a6 := x6.ext.le; have fb := B.1.fz; have fc := C.1.fz; have yl := yp.1.le; have yw := yp.1.wf.le
    have wl := w.le; have f0 := x0.2.2; have aq := xq.1.le; have aqw := xq.1.wf.le; have fc2 := C2.1.fz
    generalize hnx : nextArm Γ i (armSlot Γ p) 0 pats = nxt at *
    have revm : ((fails.map fun a => (nxt, a)).reverse).map (·.2) = fails.reverse := by rw [List.map_reverse, List.map_map]; simp [Function.comp_def]
    have mem : ∀ z, z ∈ l'.pend.map (·.2) ++ l'.ends ↔ (z ∈ u.map (·.2) ++ m ∨ z ∈ fails ∨ z = (popAny n q).cp + 1 ∨ z = (popAny n s4).cp + 1 ∨ z ∈ l.pend.map (·.2) ++ l.ends) := fun z => by
      rw [e1, e2, List.map_append, List.map_append, revm]; simp only [List.map_cons, List.mem_append, List.mem_reverse, List.mem_cons]; grind
    have away : ∀ z, s.fz ≤ z → z < ((popAny n q).br 84).fz → z ≠ (popAny n s4).cp + 1 → z ≠ (popAny n q).cp + 1 → z ∉ fails → z ∉ l'.pend.map (·.2) ++ l'.ends := fun z g1 g2 g3 g3' g4 hm => by
      rcases (mem z).1 hm with hm | hm | hm | hm | hm
      · have := hr z hm; omega
      · exact g4 hm
      · exact g3' hm
      · exact g3 hm
      · have := old z hm; omega
    have Eqt : Ext q t := xq.1.trans (C2.1.ext.trans x6.ext)
    have EBt : ExtX ((popAny n s4).br 84) t (· = s3.cp + 1) := (y5.1.x _).trans (hqX.trans (Eqt.x _))
    have E4B : Ext s4 ((popAny n s4).br 84) := yp.1.trans C.1.ext
    have E2B : Ext s2 ((popAny n s4).br 84) := x3.trans (B.1.ext.trans (x4.trans E4B))
    have agB : Settled F ((popAny n s4).br 84) s2.fz ((popAny n s4).br 84).fz fun w => w = (popAny n s4).cp + 1 ∨ w = s3.cp + 1 := ag.pull EBt (by omega) fun z g1 g2 g3 =>
      ⟨away z (by omega) (by omega) (fun h => g3 (.inl h)) (by omega) fun hm => by have := hlf z hm; omega, fun hm => g3 (.inr hm)⟩
    have ag2 : AgreeH F s2 s1.fz s2.fz := (ag.pull (Z := fun _ => False) ((E2B.x _).trans EBt) (by omega) fun z g1 g2 _ => ⟨away z (by omega) (by omega) (by omega) (by omega) fun hm => by have := hlf z hm; omega, by omega⟩).whole fun _ _ _ => id
    have pend1 : ∀ it, it ∈ s1.pending → it.pos < s.fz := fun it hi => w.holes it (by rw [x1.pend] at hi; exact hi)
    have pin : ∀ a, a ∈ fails → (nxt, a) ∈ l'.pend := fun a ha => by rw [e1]; simp only [List.mem_append, List.mem_reverse, List.mem_map]; exact .inr (.inl ⟨a, ha, rfl⟩)
    have pin2 : (nxt, (popAny n q).cp + 1) ∈ l'.pend := by rw [e1]; simp only [List.mem_append, List.mem_cons]; exact .inr (.inr (.inl trivial))
    have tc : TestCode F s.here s1 fails (place nxt) := by
      refine ⟨fun z g1 g2 g3 => ?_, fun a ha g1 => ?_⟩
      · exact ag.pull (Z := (· ∈ fails)) (((x2.1.trans E2B).x _).trans EBt) (by omega) (fun z g1 g2 g3 => ⟨away z g1 (by omega) (by omega) (by omega) g3, by omega⟩) z (by omega) g2 (fun it hi => by have := pend1 it hi; omega) g3
      · have := hlf a ha
        exact en'.pend _ (pin a ha) (by show s.fz ≤ a; omega) (no_item (((x2.1.trans E2B).x _).trans EBt) (by show a < _; omega) fun it hi => by have := pend1 it hi; show it.pos ≠ a; omega)
    have g2 : F.get ((popAny n s4).cp + 1) = some (word ((fin : Int) - ((popAny n s4).cp + 1 : Nat))) := en'.ends _ (by rw [e2]; exact List.mem_append_right _ (List.mem_cons_self ..)) (by omega) (no_item EBt (by omega) fun it hi => by rw [br_pending, yp.2] at hi; have := x4.wf.holes it hi; omega)
    have agv : Settled F ((popAny n q).br 84) q.fz ((popAny n q).br 84).fz (· = (popAny n q).cp + 1) := ag.pull (x6.ext.x fun _ => False) (by omega) fun z g1 g2 g3 => ⟨away z (by omega) g2 (by omega) g3 fun hm => by have := hlf z hm; omega, id⟩
    have pq : ∀ it, it ∈ q.pending → it.pos < q.fz := wq.holes
    have aq0 : AgreeH F (popAny n q) q.fz (popAny n q).cp := fun z g1 g2 hp => by rw [agv z g1 (by omega) (by rw [br_pending]; exact hp) (by omega), C2.1.same z g2]
    have g4 : F.get (popAny n q).cp = some (word (84 : Nat)) := by
      rw [agv _ (by omega) (by omega) (fun it hi => ?_) (by omega), C2.2]
      rw [br_pending, xq.2] at hi; have := pq it hi; omega
    have g5 := en'.pend _ pin2 (by show s.fz ≤ (popAny n q).cp + 1; omega) (no_item (x6.ext.x fun _ => False) (by show (popAny n q).cp + 1 < _; omega) fun it hi => by rw [br_pending, xq.2] at hi; have := pq it hi; show it.pos ≠ (popAny n q).cp + 1; omega)
    have pend3 : ∀ it, it ∈ (s3.br 86).pending → it.pos < s3.fz := fun it hi => x3.wf.holes it (by rw [br_pending] at hi; exact hi)
    have g3 : F.get (s3.cp + 1) = some (word ((q.cp : Int) - (s3.cp + 1 : Nat))) := by
      rw [ag _ (by omega) (by omega) (fun it hi => ?_) (away _ (by omega) (by omega) (by omega) (by omega) fun h => by have := hlf _ h; omega), Eqt.same _ (by omega), hqc, cq]
      · obtain ⟨l7, e7, r7⟩ := (((x4.trans E4B).x _).trans EBt).new
        rw [e7] at hi
        rcases List.mem_append.1 hi with hi | hi
        · have := r7 it hi; omega
        · have := pend3 it hi; omega
    have dr' : pats.drop (i + 1) = r.map (·.1) := by rw [← List.drop_drop (i := 1) (j := i)]; rw [dr]; rfl
    have rest : ∀ {W' : World} {τ : Spec} {μ' : Store} {k' : Nat} {P' : Nat → Spec → Prop}, Room τ → Kept 0 W σ W' τ → Ok F W' μ' τ → (firstArm Γ j (i + 1) (r.map (·.1)) = none → isOpen) → Ends F P' N (Out F fin tl K W σ) k' (evalArms ap N Γ r v ρ μ') →
        Must F P' k' (τ.at (place (firstArm Γ j (i + 1) (r.map (·.1))))) := fun rm kp O1 hop D =>
      switch_arms he hno (fun a ha => H a (List.mem_cons_of_mem _ ha)) (fun a ha => nw a (List.mem_cons_of_mem _ ha)) (fun a ha => hc a (List.mem_cons_of_mem _ ha)) h5 dr' C2.1.ext.wf (fun a ha => by
          simp only at ha
          rcases (show a ∈ fails ∨ a = (popAny n q).cp + 1 ∨ a = (popAny n s4).cp + 1 ∨ a ∈ l.pend.map (·.2) ++ l.ends from by
            rw [List.map_append, revm] at ha; simp only [List.map_cons, List.mem_append, List.mem_reverse, List.mem_cons] at ha ⊢; grind) with ha | ha | ha | ha
          · have := hlf a ha; omega
          · omega
          · omega
          · have := old a ha; omega)
        (fun z g1 => ag z (by omega)) (it.right (by omega)) (en'.right (by omega)) rm O1 (top_kept tp kp (by omega)) ((E.sub fun x h => .inr h).kept kp) (T.kept kp) e hop (Out.after kp D)
    simp only [evalArms] at D
    cases hp : p.fit Γ μ v with
    | none => rw [hp] at D; exact D.elim
    | some res =>
      rw [hp] at D
      have hc' := hc _ (List.mem_cons_self ..)
      obtain ⟨cq', cps, hcp⟩ : ∃ q ps, p = .con q ps := (nw _ (List.mem_cons_self ..)).elim id fun h => by cases h.2
      by_cases ha : armSlot Γ p = .at j ∨ armSlot Γ p = .any
      · have lab : place (firstArm Γ j i (((p, some g, b') :: r).map (·.1))) = s.here.cp := by
          simp only [List.map_cons, firstArm]
          rw [if_pos ha, en'.labels, labels_keep h5 i (by omega)]; simp [List.lookup]
        rw [lab]
        have hat : armSlot Γ p = .at j := ha.resolve_right fun h => by rw [hcp] at h; simp only [armSlot] at h; split at h <;> cases h
        have en1 : nxt = firstArm Γ j (i + 1) (r.map (·.1)) := by rw [← hnx, hat, next_first (by omega), Nat.sub_zero, dr']
        have TT : TestOk F W μ v (place nxt) s.here s1 [] fails res := subTest_ok hc' e ha h1 x0.1.wf hp
        refine TT tc (fun a h => by cases h) σ _ k P ((at_none x0.2.1).2 ⟨rfl, rm⟩) O tp (by omega) (fun j' y τ ⟨bs, hbs⟩ hj hy kp O1 => ?_) fun j' τ a hn haf _ hj rm kp O1 => ?_
        · subst hbs; simp only at D
          have hs := kp.sp
          refine bind_ok p h2 x1.ext.wf rfl hp ag2 τ y j' P ρ (fun x => (Uses g x ∨ Uses b' x) ∧ x ∉ p.vars []) hy O1 (by rw [Nat.add_zero]; exact top_kept tp kp (by omega)) (by omega) ((E.sub fun x h => .inl h).kept kp) fun j2 y2 υ m hj2 en el hy2 kq O2 E2 => ?_
          rw [Nat.zero_add] at en; subst en
          have T2 : TailOk F tl K env2 W υ := ((T.kept kp).kept kq).names (by simp [el]; omega)
          have E2 : EnvOk W υ env2 cap (bs ++ ρ) fun x => Uses g x ∨ Uses b' x := E2.sub fun x h => (Classical.em (x ∈ p.vars [])).elim .inr fun c => .inl ⟨h, c⟩
          exact guard_run hg hb h3 h4 x2.1.wf agB g2 g3 wq tq aq0 (it.pull ((E4B.x _).trans EBt) (by omega)) hy2 O2 E2 T2 (by have := kp.trans kq; rw [Nat.zero_add] at this; exact this) (by omega)
            (rest := evalArms ap N Γ r v ρ) (D.later (by omega)) fun W' τ' μ' j' hj' rm' kp' O' D' =>
              .step (branch_step g4 g5) (by show Must F P (j' + 1) (τ'.at (place nxt)); rw [en1]; exact rest rm' kp' O' (fun h => en'.opens _ pin2 (en1.trans h)) (D'.later (by omega)))
        · subst hn; simp only at D
          rw [en1]
          exact rest rm kp O1 (fun h => en'.opens _ (pin a haf) (en1.trans h)) (D.later hj)
      · have hn := other_arm hc' (.inl ⟨_, _, hcp⟩) e ha hp
        subst hn; simp only at D
        have fs : firstArm Γ j i (((p, some g, b') :: r).map (·.1)) = firstArm Γ j (i + 1) (r.map (·.1)) := by simp only [List.map_cons, firstArm]; rw [if_neg ha]
        rw [fs] at hop ⊢
        exact rest rm (.refl _ _) O hop D

/-! ### `match` -/

theorem shape_con : ∀ {l : List (Pat × Option Expr × Expr)} {n : Nat} {p : Nat × Nat}, dispatchShape Γ l none n = some p → ∃ a, a ∈ l ∧ ∃ q ps, a.1 = .con q ps
  | [], n, p, h => by simp only [dispatchShape] at h; split at h <;> cases h
  | (.wild, none, _) :: r, n, p, h => by simp only [dispatchShape] at h; obtain ⟨a, h1, h2⟩ := shape_con h; exact ⟨a, List.mem_cons_of_mem _ h1, h2⟩
  | (.var _, none, _) :: r, n, p, h => by simp only [dispatchShape] at h; obtain ⟨a, h1, h2⟩ := shape_con h; exact ⟨a, List.mem_cons_of_mem _ h1, h2⟩
  | (.wild, some _, _) :: r, n, p, h => by simp [dispatchShape] at h
  | (.var _, some _, _) :: r, n, p, h => by simp [dispatchShape] at h
  | (.int _, _, _) :: r, n, p, h => by simp [dispatchShape] at h
  | (.bool _, _, _) :: r, n, p, h => by simp [dispatchShape] at h
  | (.tuple _, _, _) :: r, n, p, h => by simp [dispatchShape] at h
  | (.recd _, _, _) :: r, n, p, h => by simp [dispatchShape] at h
  | (.con q ps, w, e) :: r, n, p, h => ⟨_, List.mem_cons_self .., q, ps, rfl⟩

theorem typed_entry {c b : Nat} {q : String} {ps : List Pat} {v : Val} (h : Pat.typed Γ v (.con q ps) = true) {k : Ctor} (hk : Γ.ctors q = some k) (hc : k.consts = c) (hb : k.blocks = b) : ∃ j, entry c b v j ∧ j < c + b := by
  simp only [Pat.typed, hk] at h
  subst hc; subst hb
  cases v with
  | int x => simp only [decide_eq_true_eq] at h; exact ⟨_, ⟨rfl, h⟩, by omega⟩
  | block t vs => simp only [decide_eq_true_eq] at h; exact ⟨_, ⟨rfl, h⟩, by omega⟩
  | _ => cases h

/-- comp_match_switch, once the scrutinee has been pushed. -/
theorem switch_run {cap env : List String} {tl : Bool} {K : Val → Store → Spec → Prop} (he : 0 < env.length) {arms : List (Pat × Option Expr × Expr)} (H : ArmsOk F ap N arms) {c b : Nat} (hs : dispatchShape Γ arms none 0 = some (c, b))
    {s0 s2 s4 s7 : St} {l : Loose} {isOpen : Bool} {place : Option Nat → Nat} {base : Nat} (w : WF s0) (h3 : compSwitch Γ cap tl env (arms.map (·.1)) arms 0 ⟨[], [], []⟩ (switch c b s0) = some (s2, l))
    (SE : SwitchEnd s0 s2 s4 s7 c b l (fun j => firstArm Γ j 0 (arms.map (·.1))) isOpen place base) (hop : isOpen = ((List.range (c + b)).any (fun j => (firstArm Γ j 0 (arms.map (·.1))).isNone) || l.pend.any (·.1.isNone)))
    (ag : AgreeH F s7 s0.fz s7.fz) (it : Items F Γ s7 s0.fz) {x : Spec} {ρ : Locals} {v : Val} (hx : At s0 x σ) (O : Ok F W μ σ) (ra : VR W v σ.accu) (tp : VR W v (σ.stack (slot σ.sp.toNat))) (E : EnvOk W σ env cap ρ (UsesArms arms)) (T : TailOk F tl K env W σ)
    (D : Ends F P N (Out F s4.cp tl K W σ) k (if (arms.all fun a => a.1.typed Γ v) = true then evalArms ap N Γ arms v ρ μ else .wrong)) : Must F P k x := by
  obtain ⟨⟨hc, hb⟩, _, nw, cs⟩ := shape_ok hs (fun _ _ h => by cases h)
  obtain ⟨A, k1, k2, kp0⟩ := switch_ok w c b hc
  have x3 := compSwitch_ext arms h3 A.ext.wf
  obtain ⟨n, m, e1, e2, nd, hr⟩ := x3.new
  simp only [List.append_nil] at e1 e2
  rw [← e1, ← e2] at nd hr
  obtain ⟨x7, t7, c7, f7, p7, l24, fzs, kx, kp, ke, kt, ko⟩ := SE.facts w hc nd hr
  have hbase := SE.hb
  have wl := w.le; have a3 := x3.ext.le; have w3 := x3.ext.wf.le; have ca := A.cp; have fa := A.fz
  split at D
  case isFalse => exact D.elim
  next hty =>
  obtain ⟨a0, ha0, q, ps, hq⟩ := shape_con hs
  obtain ⟨k0, hk0, hc0, hb0⟩ := cs a0 q ps ha0 hq
  obtain ⟨j, he0, hj⟩ := typed_entry (by have := List.all_eq_true.1 hty a0 ha0; rw [hq] at this; exact this) hk0 hc0 hb0
  have hin : ∀ z, z ∈ l.pend.map (·.2) ++ l.ends → base + (c + b) ≤ z ∧ z < s2.fz := fun z hz => by have := hr z hz; omega
  have sw : ∀ z, z < base → s7.code z = (switch c b s0).code z := fun z hz => by
    rw [kx z (by omega) (fun hm => by have := hin z hm; omega) (by omega), x3.ext.same z (by omega)]
  have np : ∀ z, s0.fz ≤ z → z < base + (c + b) → ∀ it, it ∈ s7.pending → it.pos ≠ z := fun z h1 h2 => by
    rw [p7]
    exact no_item (x3.ext.x fun _ => False) (by omega) fun it hi => by rw [kp0] at hi; have := w.holes it hi; omega
  have gt : ∀ z, s0.fz ≤ z → z < base + (c + b) → F.get z = some (word (s7.code z)) := fun z h1 h2 => ag z h1 (by omega) (np z h1 h2)
  refine Must.settle w hx (fun z h1 h2 => by rw [gt z h1 (by omega), sw z (by omega), A.same z h2]) fun j1 hj1 rm => ?_
  refine .step (switch_step O (c0 := s0.cp) (j := j) (t := place (firstArm Γ j 0 (arms.map (·.1)))) hc hb (by rw [gt _ (by omega) (by omega), sw _ (by omega), k1]) (by rw [gt _ (by omega) (by omega), sw _ (by omega), k2])
    (by rw [← hbase, gt _ (by omega) (by omega), kt j hj]) ra he0) ?_
  have hl := E.len
  have x2h := here_ext x3.ext.wf
  have ag2 : Settled F s2 (switch c b s0).fz s2.fz (· ∈ l.pend.map (·.2) ++ l.ends) := fun z g1 g2 g3 g4 => by
    rw [ag z (by omega) (by omega) (by rw [p7]; exact g3), kx z (by omega) g4 (by omega)]
  have en : Ends' F place l s2.pending s2.cp s4.cp (switch c b s0).fz (isOpen = true) := by
    refine ⟨fun z hz h1 h2 => ?_, fun q hq h1 h2 => ?_, fun m => SE.pl (some m), fun q hq h => ?_⟩
    · have := hin z (List.mem_append_right _ hz)
      rw [ag z (by omega) (by omega) (by rw [p7]; exact h2), ke z hz]
    · have := hin q.2 (List.mem_append_left _ (List.mem_map.2 ⟨q, hq, rfl⟩))
      rw [ag q.2 (by omega) (by omega) (by rw [p7]; exact h2), kp q hq]
    · rw [hop, Bool.or_eq_true]; exact .inr (List.any_eq_true.2 ⟨q, hq, by rw [h]; rfl⟩)
  have hno : isOpen = true → ∀ {W : World} {σ : Spec} {μ : Store} {k : Nat} {P : Nat → Spec → Prop}, Room σ → Ok F W μ σ → σ.sp.toNat < 2 ^ 15 - 1 → (∀ j y, k ≤ j → Failed F y → Must F P j y) → Must F P k (σ.at (place none)) := by
    intro ho W σ μ k P rm O hs D
    have mf := matchFailure_ext x2h.1.wf
    have hm := mf.1.wf.le
    have c4 : s4.cp = (matchFailure s2.here).cp := by have := SE.h4; rw [ho] at this; rw [this]; rfl
    refine failure_ok x2h.1.wf (fun z g1 g2 g3 => ?_) ((at_none x2h.2.1).2 ⟨by rw [SE.pl none]; rfl, rm⟩) O hs D
    have g1 : s2.cp ≤ z := by rw [← x2h.2.2]; exact g1
    rw [ag z (by omega) (by omega) (by rw [p7]; rw [mf.2.1] at g3; exact g3), ko ho z g1 (by omega)]
  exact switch_arms he hno H nw (fun a h q ps => cs a q ps h) h3 rfl A.ext.wf (fun a h => by simp at h) ag2 (fun i hi hp => it i (by rw [p7]; exact hi) (by omega)) en rm O tp E T he0 (fun h => by
    rw [hop, Bool.or_eq_true]; exact .inl (List.any_eq_true.2 ⟨j, List.mem_range.2 hj, by rw [h]; rfl⟩)) (D.later (by omega))

theorem match_ok {a : Expr} {arms : List (Pat × Option Expr × Expr)} (ha : Correct F ap N a) (H : ArmsOk F ap N arms) : Correct F ap N (.match a arms) := by
  intro Γ cap tl env s t h w ag it W x σ ρ μ k P K hx O E T D
  simp only [comp, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨s1, h1, h2⟩ := h
  have x1 := comp_ext a h1 w
  have x2 := (push_ext x1.wf).1
  have hlen := E.len
  simp only [evalE] at D
  -- first the scrutinee; then `rest` from there
  have main : ∀ {t' : St}, Ext (s1.emit 9) t' → t'.tent = none → t = (t'.emit 19).emit 1 → (∀ {W1 : World} {υ y : Spec} {μ1 : Store} {j : Nat} {P' : Nat → Spec → Prop} {v : Val}, At (s1.emit 9) y υ → Ok F W1 μ1 υ → VR W1 v υ.accu → VR W1 v (υ.stack (slot υ.sp.toNat)) →
      EnvOk W1 υ ("" :: env) cap ρ (UsesArms arms) → TailOk F tl K ("" :: env) W1 υ → Ends F P' N (Out F t'.cp tl K W1 υ) j (if (arms.all fun a => a.1.typed Γ v) = true then evalArms ap N Γ arms v ρ μ1 else .wrong) → Must F P' j y) → Must F P k x := by
    intro t' e tn ht rest
    subst ht
    have xp := pop_ext e.wf 1
    have ep := e.trans xp
    refine ha Γ cap false env s s1 h1 w (ag.left (x2.trans ep)) (it.left (x2.trans ep)) W x σ ρ μ k P K hx O (E.sub fun x h => .inl h) .no (D.bind fun v μ1 j y hj hy D => ?_)
    rcases hy with ⟨W1, τ, hy, rv, kp, O1⟩ | ⟨h, _⟩
    case inr => cases h
    refine Must.push x1.wf ep (ag.right x1.le) hy fun j2 y2 hj2 rm hy2 => ?_
    have p : 0 < τ.sp.toNat := by have rm : 256 ≤ τ.sp.toNat := rm; omega
    have kq := Kept.push (W := W1) p
    have hsp := kp.sp; have hsq := kq.sp
    refine rest hy2 (O1.push p) rv (by rw [push_top]; exact rv) (((E.sub fun x h => .inr h).kept kp).kept kq) (((T.kept kp).kept kq).names (by simp)) ((D.later hj2).ret.bind fun u μ2 j3 y3 hj3 hy3 D => ?_)
    rcases hy3 with ⟨W2, υ, rfl, rm3, ru, kr, O2⟩ | h
    · have hsr := kr.sp
      have hadd : (υ.sp + BitVec.ofNat 15 1).toNat = υ.sp.toNat + 1 := add_nat (by omega)
      refine Must.pop e.wf 1 1 rfl ((ag.right x1.le).right (by have := x2.le; have := e.le; omega)) ((at_none tn).2 ⟨rfl, rm3⟩) fun j4 y4 hj4 hy4 => D j4 y4 hj4 (.inl ⟨W2, _, hy4, ru, ?_, O2.up O2.accu (by omega)⟩)
      exact Kept.pop (m := 0) (n := 1) (kp.trans (kq.trans kr)) hadd rfl rfl rfl
    · exact D j3 y3 (Nat.le_refl _) (.inr h)
  split at h2
  · -- one arm after another
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h2
    obtain ⟨⟨s3, ends⟩, h3, h4⟩ := h2; cases h4
    have x3 := compChain_ext arms h3 x2.wf
    obtain ⟨l, e, _, hr⟩ := x3.new
    rw [List.append_nil] at e; subst e
    obtain ⟨u1, u2, u3, u4, u5, u6, u7⟩ := chainEnd_facts x3.ext hr
    refine main u1 u2 rfl fun {W1 υ y μ1 j P' v} hy O1 _ tp E1 T1 D => ?_
    split at D
    case isFalse => exact D.elim
    have xp := pop_ext u1.wf 1
    have ag3 := (ag.right (x1.trans x2).le).left xp
    have hw := x3.ext.wf.le
    refine chain_ok (fin := s3.cp) (by simp) H h3 x2.wf (fun a h => by cases h) (fun z g1 g2 g3 g4 => ?_) (fun it' hi hp => it it' ?_ (by have := (x1.trans x2).le; omega)) (fun a ha g1 g2 => ?_) hy O1 tp E1 T1 (by rw [← u3]; exact D)
    · rw [ag3 z g1 (by rw [u4]; omega) (by rw [u5]; exact g3), u6 z g4]
    · rw [show ((patches ends s3.here.cp s3.here).emit 19 |>.emit 1).pending = (patches ends s3.here.cp s3.here).pending from by simp, u5]; exact hi
    · have := hr a ha
      rw [ag3 a g1 (by rw [u4]; omega) (by rw [u5]; exact g2), u7 a ha]
  next c b hs =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h2
    obtain ⟨⟨s3, l⟩, h3, h4⟩ := h2; cases h4
    obtain ⟨⟨hc, hb⟩, _, nw, cs⟩ := shape_ok hs (fun _ _ h => by cases h)
    obtain ⟨A, k1, k2, _⟩ := switch_ok x2.wf c b hc
    have x3 := compSwitch_ext arms h3 A.ext.wf
    obtain ⟨n, m, e1, e2, nd, hr⟩ := x3.new
    simp only [List.append_nil] at e1 e2
    have SE : SwitchEnd (s1.emit 9) s3 _ _ c b l (fun j => firstArm Γ j 0 (arms.map (·.1))) ((List.range (c + b)).any (fun j => (firstArm Γ j 0 (arms.map (·.1))).isNone) || l.pend.any (·.1.isNone)) _ _ :=
      ⟨x3.ext, (by rw [A.cp]; omega : (switch c b (s1.emit 9)).cp - (c + b) = (s1.emit 9).cp + 2), rfl, fun _ => rfl, rfl⟩
    have facts := SE.facts x2.wf hc (by rw [e1, e2]; exact nd) (by rw [e1, e2]; exact hr)
    refine main facts.1 facts.2.1 rfl fun {W1 υ y μ1 j P' v} hy O1 ra tp E1 T1 D => ?_
    have xp := pop_ext facts.1.wf 1
    exact switch_run (by simp) H hs x2.wf h3 SE rfl ((ag.right (x1.trans x2).le).left xp) ((it.right (x1.trans x2).le).left xp) hy O1 ra tp E1 T1 (by rw [← facts.2.2.1]; exact D)

end Ml
