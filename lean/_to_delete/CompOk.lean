import Compiler.Rel
/- The code generator is right: the code `comp` emits does what `eval` says. -/
namespace Ml
open Vm St
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option autoImplicit false
attribute [local irreducible] St.emit

/-- Room an expression needs on the stack, beyond what is there. -/
def Expr.need : Expr → Nat
  | .int _ | .bool _ | .var _ => 0
  | .binop _ a b => 1 + max a.need b.need
  | .ite c a b => max c.need (max a.need b.need)
  | .letin _ a b => 1 + max a.need b.need
  | .while c b => max c.need b.need
  | .for _ lo hi _ b => 3 + max lo.need (max hi.need b.need)
  | .field a _ => a.need
  | .setfield a _ v => 1 + max a.need v.need

/-- No variable has the empty name (the parser makes none). -/
def Expr.ok : Expr → Prop
  | .int _ | .bool _ => True
  | .var x => x ≠ ""
  | .binop _ a b => a.ok ∧ b.ok
  | .ite c a b => c.ok ∧ a.ok ∧ b.ok
  | .letin _ a b => a.ok ∧ b.ok
  | .while c b => c.ok ∧ b.ok
  | .for _ lo hi _ b => lo.ok ∧ hi.ok ∧ b.ok
  | .field a _ => a.ok
  | .setfield a _ v => a.ok ∧ v.ok

variable {F : Mem} {m : Nat → BitVec 18} {Γ : Ctx} {γ : Nat → Val} {N : Nat}

/-- From `x`, the machine does what `r` says, and is then where `t` ends:
 - a value: it gets there with the value in the accumulator, the stack as it was in `σ`, and the records updated;
 - a division by zero: it gets to the instruction that raises it;
 - a loop still running: it runs for at least `N` steps.
It stays inside the program and keeps the hardware's margin on the stack all the way (that is in `Go`). -/
def Reach (F : Mem) (m : Nat → BitVec 18) (N : Nat) (t : St) (σ x : Spec) : Res → Prop
  | .val v μ => ∃ k y τ, Go F k x y ∧ At t y τ ∧ τ.accu = rep m v ∧ Kept σ τ ∧ HeapOk m μ τ
  | .divZero => ∃ k y z, Go F k x y ∧ Step F y (.zeroDivide z) ∧ Room y
  | .timeout => ∃ k y, N ≤ k ∧ Go F k x y
  | .wrong => True

theorem Reach.pre {t : St} {σ x y : Spec} {r : Res} {k : Nat} (g : Go F k x y) (h : Reach F m N t σ y r) : Reach F m (N + k) t σ x r := by
  cases r with
  | val v μ => obtain ⟨j, z, τ, g', h⟩ := h; exact ⟨_, z, τ, g.trans g', h⟩
  | divZero => obtain ⟨j, z, w, g', h⟩ := h; exact ⟨_, z, w, g.trans g', h⟩
  | timeout => obtain ⟨j, z, l, g'⟩ := h; exact ⟨_, z, by omega, g.trans g'⟩
  | wrong => trivial

theorem Reach.mono {t : St} {σ x : Spec} {r : Res} {M : Nat} (l : M ≤ N) (h : Reach F m N t σ x r) : Reach F m M t σ x r := by
  cases r with
  | timeout => obtain ⟨j, z, l', g'⟩ := h; exact ⟨j, z, by omega, g'⟩
  | val v μ => exact h
  | divZero => exact h
  | wrong => trivial

theorem Reach.go {t : St} {σ x y : Spec} {r : Res} {k : Nat} (g : Go F k x y) (h : Reach F m N t σ y r) : Reach F m N t σ x r := (h.pre g).mono (by omega)

theorem Reach.bind {s t : St} {σ σ' x : Spec} {r : Res} {f : Val → Store → Res} (h : Reach F m N s σ x r)
    (g : ∀ v μ y τ, At s y τ → τ.accu = rep m v → Kept σ τ → HeapOk m μ τ → Reach F m N t σ' y (f v μ)) : Reach F m N t σ' x (r.bind f) := by
  cases r with
  | val v μ => obtain ⟨k, y, τ, g1, a, e, kp, hp⟩ := h; exact (g v μ y τ a e kp hp).go g1
  | divZero => exact h
  | timeout => exact h
  | wrong => trivial

theorem Kept.room {σ τ : Spec} (k : Kept σ τ) (r : Room σ) : Room τ := by unfold Room at *; rw [k.sp]; exact r
theorem Kept.at (σ : Spec) (c : Nat) : Kept σ (σ.at c) := ⟨rfl, fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem push_pos {n : Nat} {σ : Spec} (h : 1 + n ≤ σ.sp.toNat) : 0 < σ.sp.toNat ∧ n ≤ σ.push.sp.toNat := by
  have p : 0 < σ.sp.toNat := by omega
  exact ⟨p, by rw [push_sp, sub_one p]; omega⟩

/-- The statement for one expression. -/
def Correct (F : Mem) (m : Nat → BitVec 18) (Γ : Ctx) (γ : Nat → Val) (N : Nat) (e : Expr) : Prop :=
  ∀ (env : List String) (s t : St), comp Γ env e s = some t → WF s → Agree F t s.fz t.fz →
  ∀ (x σ : Spec) (ρ : List (String × Val)) (μ : Store), At s x σ → Env m σ env ρ → Globals Γ γ m σ → HeapOk m μ σ → 256 + e.need ≤ σ.sp.toNat →
    Reach F m N t σ x (eval Γ γ N e ρ μ)

theorem agree_left {F : Mem} {s t u : St} (h : Ext t u) (a : Agree F u s.fz u.fz) : Agree F t s.fz t.fz :=
  fun w h1 h2 => by rw [a w h1 (Nat.lt_of_lt_of_le h2 h.le), h.same w h2]
theorem agree_right {F : Mem} {s t u : St} (h : Ext s t) (a : Agree F u s.fz u.fz) : Agree F u t.fz u.fz :=
  fun w h1 h2 => a w (Nat.le_trans h.le h1) h2

/-- Two operands and an operator, whichever is first. -/
theorem two_ok {e1 e2 : Expr} (h1 : Correct F m Γ γ N e1) (h2 : Correct F m Γ γ N e2) (o : Op2) {env : List String} {s t : St}
    (h : ((comp Γ env e1 s).bind fun s => (comp Γ ("" :: env) e2 (s.emit 9)).bind fun s => some (s.emit (opcode o))) = some t)
    (w : WF s) (a : Agree F t s.fz t.fz) {x σ : Spec} {ρ : List (String × Val)} {μ : Store} (hx : At s x σ) (E : Env m σ env ρ) (G : Globals Γ γ m σ)
    (H : HeapOk m μ σ) (n : 256 + (1 + max e1.need e2.need) ≤ σ.sp.toNat) :
    Reach F m N t σ x ((eval Γ γ N e1 ρ μ).bind fun v μ => (eval Γ γ N e2 ρ μ).bind fun u μ => binop o u v μ) := by
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨s1, c1, s2, c2, h⟩ := h; cases h
  have x1 := comp_ext _ _ _ _ c1 w
  have P := push_ext x1.wf
  have x2 := comp_ext _ _ _ _ c2 P.1.wf
  have A := adds0 x2.wf (op_plain o).1 (op_plain o).2
  have e2' := x2.trans A.1.ext
  have e1' := P.1.trans e2'
  refine (h1 _ _ _ c1 w (agree_left e1' a) x σ ρ μ hx E G H (by omega)).bind fun v μ y τ hy ev kp hp => ?_
  have pp : 1 + (256 + e2.need) ≤ τ.sp.toNat := by rw [kp.sp]; omega
  obtain ⟨p, np⟩ := push_pos pp
  obtain ⟨k, y', g, hy'⟩ := push_go (F := F) x1.wf hy (show 256 ≤ τ.sp.toNat by omega) (fun w' h1' h2' => by
    have := x1.le; have := e2'.le; have := P.2.2.1
    rw [a w' (by omega) (by omega), e2'.same w' (by omega), P.2.2.2.2.1 w' h2'])
  refine Reach.go g ?_
  have a2 : Agree F (s2.emit (opcode o)) (s1.emit 9).fz (s2.emit (opcode o)).fz := agree_right (x1.trans P.1) a
  refine (h2 _ _ _ c2 P.1.wf (agree_left A.1.ext a2) y' τ.push ρ μ hy' ((E.kept kp).temp p) (G.kept kp).push hp.push np).bind fun u μ z υ hz eu kq hq => ?_
  obtain ⟨j, gz, ax⟩ := A.1.go x2.wf hz (agree_right x2 a2)
  have rυ : Room υ := kq.room (show 256 ≤ τ.push.sp.toNat by omega)
  have B := binop_step (F := F) (c := s2.cp) (μ := μ) o u v eu (kq.top.trans ev) (by rw [ax _ (Nat.le_refl _) (by omega), A.2])
  cases hb : binop o u v μ with
  | val r μ' =>
    rw [hb] at B; obtain ⟨rfl, st⟩ := B
    refine ⟨_, _, { υ with accu := rep m r, sp := υ.sp + 1 }, gz.trans (.one st rυ), A.1.at.mpr ⟨by rw [A.1.cp], ?_⟩, rfl,
      kp.trans (kq.pop p rfl rfl rfl rfl rfl rfl rfl), hq.of rfl⟩
    exact (kq.pop (υ := { υ with accu := rep m r, sp := υ.sp + 1 }) p rfl rfl rfl rfl rfl rfl rfl).room (show 256 ≤ τ.sp.toNat by omega)
  | divZero => rw [hb] at B; obtain ⟨z', st⟩ := B; exact ⟨_, _, z', gz, st, rυ⟩
  | timeout => rw [hb] at B; exact B.elim
  | wrong => trivial

/-! ### Loops -/

/-- `while`: from its top, `j` turns. -/
theorem while_loop {fc fb : Store → Res} {s2 s4 : St} {top exit_ : Nat} {base : Spec} {t : St}
    (w2 : WF s2) (w4 : WF s4) (rb : Room base)
    (hc : ∀ σ μ, Kept base σ → HeapOk m μ σ → Reach F m N s2 σ (σ.at top) (fc μ))
    (hb : ∀ σ μ, Kept base σ → HeapOk m μ σ → Reach F m N s4 σ (σ.at (s2.cp + 2)) (fb μ))
    (a2 : Agree F s2 s2.fz s2.cp) (a4 : Agree F s4 s4.fz s4.cp)
    (b1 : F.get s2.cp = some (word (86 : Nat))) (o1 : F.get (s2.cp + 1) = some (word ((exit_ : Int) - (s2.cp + 1 : Nat))))
    (b2 : F.get s4.cp = some (word (84 : Nat))) (o2 : F.get (s4.cp + 1) = some (word ((top : Int) - (s4.cp + 1 : Nat))))
    (fin : ∀ M σ μ, Kept base σ → HeapOk m μ σ → Reach F m M t base (σ.at exit_) (.val (.int 0) μ)) :
    ∀ j, j ≤ N → ∀ σ μ, Kept base σ → HeapOk m μ σ → Reach F m j t base (σ.at top) (loop fc fb j μ) := by
  intro j
  induction j with
  | zero => intro _ σ μ _ _; exact ⟨0, _, Nat.zero_le _, rfl⟩
  | succ j ih =>
    intro hj σ μ kp hp
    refine ((hc σ μ kp hp).mono hj).bind fun v μ y τ hy ev kq hq => ?_
    obtain ⟨k, g⟩ := settle w2 hy a2
    cases v with
    | int _ => trivial
    | ref _ => trivial
    | bool b =>
      have st := ifnot_step b1 o1 b ev
      have rτ := (kp.trans kq).room rb
      cases b with
      | false => exact ((fin _ τ μ (kp.trans kq) hq).go (.one st rτ)).go g
      | true =>
        refine Reach.go (g.trans (.one st rτ)) ?_
        refine ((hb τ μ (kp.trans kq) hq).mono hj).bind fun _ μ z υ hz _ kr hr => ?_
        obtain ⟨k', g'⟩ := settle w4 hz a4
        have := (ih (by omega) υ μ ((kp.trans kq).trans kr) hr).pre (Go.one (branch_step b2 o2) (kr.room rτ))
        exact this.go g'

/-- Inside a `for`: the limit is on top of the stack, the variable next. -/
structure Inv (base σ : Spec) (i h : BitVec 31) : Prop where
  sp : σ.sp.toNat + 2 = base.sp.toNat
  stack : ∀ a : BitVec 15, base.sp.toNat ≤ a.toNat → σ.stack a = base.stack a
  lim : σ.stack σ.sp = .int h
  var : σ.stack (σ.sp + 1) = .int i
  env : σ.env = base.env
  extra : σ.extra = base.extra
  globals : σ.globals = base.globals
  hp : σ.hp = base.hp
  limit : σ.limit = base.limit

theorem add_nat {a : BitVec 15} {k : Nat} (h : a.toNat + k < 2 ^ 15) : (a + BitVec.ofNat 15 k).toNat = a.toNat + k := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

variable {base σ τ : Spec} {i h : BitVec 31} {env : List String} {ρ : List (String × Val)} {μ : Store}

theorem Inv.kept (v : Inv base σ i h) (k : Kept σ τ) : Inv base τ i h := by
  have := base.sp.isLt; have := v.sp
  refine ⟨by rw [k.sp]; exact v.sp, fun a ha => (k.stack a (by omega)).trans (v.stack a ha), ?_, ?_, k.env.trans v.env, k.extra.trans v.extra,
    k.globals.trans v.globals, k.hp.trans v.hp, k.limit.trans v.limit⟩
  · rw [k.sp, k.stack _ (Nat.le_refl _)]; exact v.lim
  · rw [k.sp, k.stack _ (by have := add_nat (a := σ.sp) (k := 1) (by omega); change _ ≤ (σ.sp + BitVec.ofNat 15 1).toNat; omega)]; exact v.var

theorem Inv.env' (v : Inv base σ i h) (E : Env m base env ρ) (x : String) : Env m σ ("" :: x :: env) ((x, .int i) :: ρ) := by
  have := base.sp.isLt; have := v.sp
  unfold Env at *
  refine .temp (by omega) (.name x (.int i) (by omega) ?_ ?_)
  · rw [slot_sp]; exact v.var
  · rw [show σ.sp.toNat + 1 + 1 = base.sp.toNat by omega]; exact E.mono v.stack
theorem Inv.globals' (v : Inv base σ i h) (G : Globals Γ γ m base) : Globals Γ γ m σ := by unfold Globals at *; rw [v.globals]; exact G

theorem two_eq (a : BitVec 15) : a + 2 = a + 1 + 1 := by rw [BitVec.add_assoc]; rfl

theorem acc_ok {s : St} (w : WF s) (i : Nat) (v : Int) (hv : v = i) : Ext s ((s.emit 8).emit v) ∧ ∀ (F : Mem) (x σ : Spec), Agree F ((s.emit 8).emit v) s.fz ((s.emit 8).emit v).fz →
    At s x σ → Room σ → ∃ k y, Go F k x y ∧ At ((s.emit 8).emit v) y { σ with accu := σ.stack (σ.sp + BitVec.ofNat 15 i) } := by
  subst hv; exact load_ok (load_acc i) (fun _ _ => rfl) w

theorem push_go' {s t : St} (w : WF s) (e : Ext (s.emit 9) t) {r : Nat} (l : r ≤ s.fz) (a : Agree F t r t.fz) {x : Spec} (h : At s x σ) (rm : Room σ) :
    ∃ k y, Go F k x y ∧ At (s.emit 9) y σ.push := by
  have P := push_ext w
  refine push_go w h rm fun w' h1 h2 => ?_
  have := e.le; have := P.2.2.1
  rw [a w' (by omega) (by omega), e.same w' (by omega), P.2.2.2.2.1 w' h2]

/-- ACC 0; PUSH; ACC 2; comparison: the variable with the limit. -/
theorem test_ok {s : St} (w : WF s) (c : Cmp) {o : Nat} (ho : o = opcode (.cmp c)) (a : Agree F (s.test o) s.fz (s.test o).fz) {x : Spec} (hx : At s x σ)
    (v : Inv base σ i h) (rm : 257 ≤ σ.sp.toNat) :
    ∃ k τ, Go F k x (τ.at (s.test o).cp) ∧ τ.accu = Vm.bool (c.eval i h) ∧ Kept σ τ ∧ τ.heap = σ.heap := by
  subst ho
  have p : 0 < σ.sp.toNat := by omega
  have r0 : 256 ≤ σ.sp.toNat := by omega
  have r1 : 256 ≤ (σ.sp - 1).toNat := by rw [sub_one p]; omega
  have l1 := acc_ok w 0 0 rfl
  have P := push_ext l1.1.wf
  have l2 := acc_ok P.1.wf 2 2 rfl
  have A := adds0 l2.1.wf (op_plain (.cmp c)).1 (op_plain (.cmp c)).2
  have e2 := l2.1.trans A.1.ext
  obtain ⟨k1, y1, g1, h1⟩ := l1.2 F x σ (agree_left (P.1.trans e2) a) hx r0
  obtain ⟨k2, y2, g2, h2⟩ := push_go' (F := F) l1.1.wf e2 l1.1.le a h1 r0
  have a2 := agree_right (l1.1.trans P.1) a
  obtain ⟨k3, y3, g3, h3⟩ := l2.2 F y2 _ (agree_left A.1.ext a2) h2 r1
  obtain ⟨k4, g4, ax⟩ := A.1.go l2.1.wf h3 (agree_right l2.1 a2)
  have hs : σ.stack (σ.sp + BitVec.ofNat 15 0) = .int h := by rw [show BitVec.ofNat 15 0 = 0#15 from rfl, BitVec.add_zero]; exact v.lim
  have hv : ({ σ with accu := .int h } : Spec).push.stack (({ σ with accu := .int h } : Spec).push.sp + BitVec.ofNat 15 2) = .int i := by
    show ({ σ with accu := .int h } : Spec).push.stack (σ.sp - 1 + 2) = .int i
    rw [two_eq, BitVec.sub_add_cancel, push_stack (σ := { σ with accu := .int h }) p _ (by
      have := base.sp.isLt; have := v.sp; have := add_nat (a := σ.sp) (k := 1) (by omega); change σ.sp.toNat ≤ (σ.sp + BitVec.ofNat 15 1).toNat; omega)]
    exact v.var
  rw [hs] at h3 g4
  rw [hv] at g4
  have B := binop_step (F := F) (m := fun _ => 0) (c := (((((s.emit 8).emit 0).emit 9).emit 8).emit 2).cp) (μ := fun _ _ => none)
    (σ := { ({ σ with accu := .int h } : Spec).push with accu := .int i }) (.cmp c) (.int i) (.int h) rfl (push_top (σ := { σ with accu := .int h }))
    (by rw [ax _ (Nat.le_refl _) (by omega), A.2])
  obtain ⟨_, st⟩ := B
  have hc : (s.test (opcode (.cmp c))).cp = (((((s.emit 8).emit 0).emit 9).emit 8).emit 2).cp + 1 := A.1.cp
  refine ⟨_, { ({ σ with accu := .int h } : Spec).push with accu := Vm.bool (c.eval i h), sp := σ.sp - 1 + 1 }, g1.trans (g2.trans (g3.trans (g4.trans (by rw [hc]; exact .one st r1)))), rfl, ?_, rfl⟩
  exact ⟨BitVec.sub_add_cancel _ _, fun b hb => push_stack (σ := { σ with accu := .int h }) p b hb, rfl, rfl, rfl, rfl, rfl⟩

/-- ACC 1; OFFSETINT d; ASSIGN 1: the variable is stepped. -/
theorem bump_ok {s : St} (w : WF s) (d : Int) (a : Agree F (s.bump d) s.fz (s.bump d).fz) {x : Spec} (hx : At s x σ) (v : Inv base σ i h) (r0 : Room σ) :
    ∃ k τ, Go F k x (τ.at (s.bump d).cp) ∧ Inv base τ (i + (word d).setWidth 31) h ∧ τ.heap = σ.heap := by
  have l1 := acc_ok w 1 1 rfl
  have A : Adds ((s.emit 8).emit 1) ((((s.emit 8).emit 1).emit 127).emit d) 2 ∧ ((((s.emit 8).emit 1).emit 127).emit d).code ((s.emit 8).emit 1).cp = (127 : Nat) ∧
      ((((s.emit 8).emit 1).emit 127).emit d).code (((s.emit 8).emit 1).cp + 1) = d := adds1 l1.1.wf plain_br.2.2.2.2.2.2.1 rfl d
  have B : Adds ((((s.emit 8).emit 1).emit 127).emit d) (s.bump d) 2 ∧ (s.bump d).code ((((s.emit 8).emit 1).emit 127).emit d).cp = (20 : Nat) ∧
      (s.bump d).code (((((s.emit 8).emit 1).emit 127).emit d).cp + 1) = 1 := adds1 A.1.ext.wf plain_br.2.2.2.2.2.2.2.1 rfl 1
  have e1 := A.1.ext.trans B.1.ext
  obtain ⟨k1, y1, g1, h1⟩ := l1.2 F x σ (agree_left e1 a) hx r0
  have a1 := agree_right l1.1 a
  obtain ⟨k2, g2, ax⟩ := A.1.go l1.1.wf h1 (agree_left B.1.ext a1)
  have a2 := agree_right A.1.ext a1
  have hs : σ.stack (σ.sp + BitVec.ofNat 15 1) = .int i := v.var
  rw [hs] at g2
  have q : (({ σ with accu := .int i } : Spec).at ((s.emit 8).emit 1).cp).accu = .int i := rfl
  have st : Step F (({ σ with accu := .int i } : Spec).at ((s.emit 8).emit 1).cp)
      (.next (({ σ with accu := .int (i + (word d).setWidth 31) } : Spec).at ((((s.emit 8).emit 1).emit 127).emit d).cp)) := by
    refine (step_loc (m := 127) (op := .offsetint) (by rw [ax _ (Nat.le_refl _) (by omega), A.2.1]) rfl).eq ?_
    simp only [exec, q, at_pc, loc_one, loc_two]
    rw [(F.of_get (ax _ (by omega) (by omega))).1, A.2.2, show ((((s.emit 8).emit 1).emit 127).emit d).cp = _ from A.1.cp]; rfl
  obtain ⟨k3, g3, ay⟩ := B.1.go (σ := { σ with accu := .int (i + (word d).setWidth 31) }) A.1.ext.wf (A.1.at.mpr ⟨rfl, r0⟩) a2
  have st2 : Step F (({ σ with accu := .int (i + (word d).setWidth 31) } : Spec).at ((((s.emit 8).emit 1).emit 127).emit d).cp)
      (.next (({ σ with accu := .int 0, stack := lay σ.stack (σ.sp + 1) 1 fun _ => .int (i + (word d).setWidth 31) } : Spec).at (s.bump d).cp)) := by
    refine (step_loc (m := 20) (op := .assign) (by rw [ay _ (Nat.le_refl _) (by omega), B.2.1]) rfl).eq ?_
    simp only [exec, at_pc, loc_one, loc_two]
    rw [(F.of_get (ay _ (by omega) (by omega))).1, B.2.2, show (s.bump d).cp = _ from B.1.cp]; rfl
  refine ⟨_, _, g1.trans (g2.trans ((Go.one st r0).trans (g3.trans (.one st2 r0)))), ?_, rfl⟩
  have b1 := base.sp.isLt; have b2 := v.sp
  have b3 : (σ.sp + 1).toNat = σ.sp.toNat + 1 := add_nat (a := σ.sp) (k := 1) (by omega)
  refine ⟨v.sp, fun a ha => ?_, ?_, ?_, v.env, v.extra, v.globals, v.hp, v.limit⟩
  · exact (lay_one _ _ _ _).trans (by rw [if_neg (fun e => by rw [e] at ha; omega)]; exact v.stack a ha)
  · exact (lay_one _ _ _ _).trans (by rw [if_neg (fun e : σ.sp = σ.sp + 1 => by have := congrArg BitVec.toNat e; omega)]; exact v.lim)
  · exact (lay_one _ _ _ _).trans (by rw [if_pos rfl])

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
theorem for_loop {fb : BitVec 31 → Store → Res} {s4 s5 s6 s7 t : St} {top : Nat} {up : Bool}
    (w4 : WF s4) (e5 : s5 = s4.test 122) (w6 : WF s6) (n6 : s6.tent = none) (c6 : s6.cp = s5.cp + 2) (e7 : s7 = s6.bump (if up then 1 else -1)) (exit_ : Nat)
    (hb : ∀ i σ μ, Inv base σ i h → HeapOk m μ σ → Reach F m N s4 σ (σ.at top) (fb i μ))
    (a5 : Agree F s5 s4.fz s5.fz) (a5' : Agree F s5 s5.fz s5.cp) (w5 : WF s5) (n5 : s5.tent = none) (a7 : Agree F s7 s6.fz s7.fz) (n7 : s7.tent = none)
    (b1 : F.get s5.cp = some (word (86 : Nat))) (o1 : F.get (s5.cp + 1) = some (word ((exit_ : Int) - (s5.cp + 1 : Nat))))
    (b2 : F.get s7.cp = some (word (84 : Nat))) (o2 : F.get (s7.cp + 1) = some (word ((top : Int) - (s7.cp + 1 : Nat))))
    (room : 259 ≤ base.sp.toNat)
    (fin : ∀ i σ μ, Inv base σ i h → HeapOk m μ σ → Reach F m N t base (σ.at exit_) (.val (.int 0) μ)) :
    ∀ k i σ μ, (if up then h.toInt - i.toInt else i.toInt - h.toInt) = (k : Nat) → Inv base σ i h → HeapOk m μ σ →
      Reach F m N t base (σ.at top) (turns fb up k i μ) := by
  intro k
  induction k with
  | zero =>
    intro i σ μ hk v hp
    refine (hb i σ μ v hp).bind fun _ μ y τ hy _ kq hq => ?_
    have vq := v.kept kq
    obtain ⟨j, υ, g, ev, kr, hr⟩ := test_ok w4 .neq rfl (by rw [← show s4.test 122 = s4.test (opcode (.cmp .neq)) from rfl, ← e5]; exact a5) hy vq (by have := vq.sp; omega)
    rw [← show s4.test 122 = s4.test (opcode (.cmp .neq)) from rfl, ← e5] at g
    have ih : i = h := by apply toInt_inj.mp; cases up <;> simp at hk <;> omega
    have : (Cmp.neq).eval i h = false := by simp [Cmp.eval, ih]
    rw [this] at ev
    exact ((fin i υ μ (vq.kept kr) (hq.of hr)).go (.one (ifnot_step b1 o1 false ev) (kr.room (show 256 ≤ τ.sp.toNat by have := vq.sp; omega)))).go g
  | succ k ih =>
    intro i σ μ hk v hp
    refine (hb i σ μ v hp).bind fun _ μ y τ hy _ kq hq => ?_
    have vq := v.kept kq
    obtain ⟨j, υ, g, ev, kr, hr⟩ := test_ok w4 .neq rfl (by rw [← show s4.test 122 = s4.test (opcode (.cmp .neq)) from rfl, ← e5]; exact a5) hy vq (by have := vq.sp; omega)
    rw [← show s4.test 122 = s4.test (opcode (.cmp .neq)) from rfl, ← e5] at g
    have rυ : Room υ := kr.room (show 256 ≤ τ.sp.toNat by have := vq.sp; omega)
    have ne : i ≠ h := by rintro rfl; cases up <;> simp at hk <;> omega
    have : (Cmp.neq).eval i h = true := by simp [Cmp.eval, ne]
    rw [this] at ev
    refine Reach.go (g.trans (.one (ifnot_step b1 o1 true ev) rυ)) ?_
    obtain ⟨j', w, g', vr, hr'⟩ := bump_ok w6 (if up then 1 else -1) (by rw [← e7]; exact a7) ((at_none n6).mpr ⟨by rw [c6], rυ⟩) (vq.kept kr) rυ
    rw [← e7] at g'
    refine Reach.go (g'.trans (.one (branch_step b2 o2) (show 256 ≤ w.sp.toNat by have := vr.sp; omega))) ?_
    refine ih _ w μ ?_ ?_ ((hq.of hr).of hr')
    · cases up
      · simp only [Bool.false_eq_true, if_false] at hk ⊢; rw [step_down hk]; omega
      · simp only [if_true] at hk ⊢; rw [step_up hk]; omega
    · cases up
      · have : i + (word (-1)).setWidth 31 = i - 1 := by rw [BitVec.sub_eq_add_neg]; rfl
        simp only [Bool.false_eq_true, if_false] at vr ⊢; rw [← this]; exact vr
      · exact vr

end Ml
