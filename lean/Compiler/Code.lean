import Compiler.CompExt
import Compiler.Rel
/- What single instructions do to a state that a world describes; and straight-line code. -/
namespace Ml
open Vm St
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option autoImplicit false
attribute [local irreducible] St.emit

variable {F : Mem} {σ τ υ : Spec} {W W' : World} {μ : Store} {c k n : Nat} {P : Nat → Spec → Prop}

def opOf : Op2 → Op
  | .arith b => .bin b
  | .cmp c => .cmp c
theorem decode_op (o : Op2) : decode ((word (opcode o)).setWidth 8) = some (opOf o) := by
  rcases o with b | c
  · cases b <;> rfl
  · cases c <;> rfl

/-- An operator, with its left operand in the accumulator and the right one on the stack. -/
theorem binop_step (o : Op2) (a b : Val) (ha : VR W a σ.accu) (hb : VR W b (σ.stack σ.sp)) (h : F.get c = some (word (opcode o))) :
    match binop o a b μ with
    | .val v μ' => μ' = μ ∧ ∃ z, VR W v (.int z) ∧ Step F (σ.at c) (.next ({ σ with accu := .int z, sp := σ.sp + 1 }.at (c + 1)))
    | .raised v μ' => v = .divZero ∧ μ' = μ ∧ Step F (σ.at c) (Spec.raise { σ.at c with pc := (σ.at c).pc + 1, sp := (σ.at c).sp + 1, accu := (σ.at c).globals 5 })
    | .timeout => False
    | .wrong => True := by
  have S := step_loc (σ := σ) h (decode_op o)
  have aint : ∀ x, a = .int x → (σ.at c).accu = .int x := fun x e => by subst e; exact ha
  have bint : ∀ x, b = .int x → (σ.at c).stack (σ.at c).sp = .int x := fun x e => by subst e; exact hb
  have abool : ∀ x, a = .bool x → (σ.at c).accu = .int (if x then 1 else 0) := fun x e => by subst e; exact ha
  have bbool : ∀ x, b = .bool x → (σ.at c).stack (σ.at c).sp = .int (if x then 1 else 0) := fun x e => by subst e; exact hb
  rcases o with o | k
  · cases a <;> cases b <;> simp only [binop] <;> try trivial
    next x y =>
    have ha' := aint x rfl; have hb' := bint y rfl
    by_cases hz : (o = .div ∨ o = .mod) ∧ y = 0
    · simp only [if_pos hz]; exact ⟨by trivial, by trivial, S.eq (by simp only [exec, opOf, ha', hb', if_pos hz])⟩
    · simp only [if_neg hz]
      cases he : o.eval x y with
      | none => trivial
      | some r => exact ⟨by trivial, r, rfl, S.eq (by simp only [exec, opOf, ha', hb', if_neg hz, he, at_pc, loc_one]; rfl)⟩
  · cases a <;> cases b <;> simp only [binop] <;> try trivial
    · next x y =>
      have ha' := aint x rfl; have hb' := bint y rfl
      exact ⟨by trivial, _, rfl, S.eq (by simp only [exec, opOf, ha', hb', at_pc, loc_one]; rfl)⟩
    · next x y =>
      have ha' := abool x rfl; have hb' := bbool y rfl
      exact ⟨by trivial, _, rfl, S.eq (by simp only [exec, opOf, ha', hb', at_pc, loc_one]; rfl)⟩

theorem binop_gt (a b : Val) : binop (.cmp .gt) a b μ = binop (.cmp .lt) b a μ := by cases a <;> cases b <;> rfl
theorem binop_ge (a b : Val) : binop (.cmp .ge) a b μ = binop (.cmp .le) b a μ := by cases a <;> cases b <;> rfl

/-- BRANCHIFNOT, its operand patched to lead to `t`. -/
theorem ifnot_step (h : F.get c = some (word (86 : Nat))) {t : Nat} (g : F.get (c + 1) = some (word ((t : Int) - (c + 1 : Nat)))) (b : Bool) (e : σ.accu = Vm.bool b) :
    Step F (σ.at c) (.next (σ.at (if b then c + 2 else t))) := by
  have e' : (σ.at c).accu = Vm.bool b := e
  refine (step_loc h (op := .branchifnot) rfl).eq ?_; simp only [exec, at_pc, loc_one, (F.of_get g).1, target_loc, loc_two]
  cases b
  · rw [if_pos e']; rfl
  · rw [if_neg (by rw [e']; decide)]; rfl
/-- BRANCH. -/
theorem branch_step (h : F.get c = some (word (84 : Nat))) {t : Nat} (g : F.get (c + 1) = some (word ((t : Int) - (c + 1 : Nat)))) : Step F (σ.at c) (.next (σ.at t)) := by
  refine (step_loc h (op := .branch) rfl).eq ?_; simp only [exec, at_pc, loc_one, (F.of_get g).1, target_loc]; rfl

theorem word18 (i : Nat) : (word i).setWidth 18 = BitVec.ofNat 18 i := word_setWidth 18 i (by omega)
theorem word13 (i : Nat) : (word i).setWidth 13 = BitVec.ofNat 13 i := word_setWidth 13 i (by omega)

theorem lit18 : BitVec.setWidth 18 (0 : BitVec 32) = BitVec.ofNat 18 0 ∧ BitVec.setWidth 18 (1 : BitVec 32) = BitVec.ofNat 18 1 ∧
    BitVec.setWidth 18 (2 : BitVec 32) = BitVec.ofNat 18 2 ∧ BitVec.setWidth 18 (3 : BitVec 32) = BitVec.ofNat 18 3 := ⟨rfl, rfl, rfl, rfl⟩

/-- GETFIELD i, in either form. -/
theorem getfield_step {a : BitVec 18} {i n : Nat} {v : Value}
    (h : (F.get c = some (word (71 : Nat)) ∧ F.get (c + 1) = some (word i) ∧ n = 2) ∨ (i ≤ 3 ∧ F.get c = some (word (67 + i : Nat)) ∧ n = 1))
    (e : σ.accu = .block a) (g : σ.heap (a + 1 + BitVec.ofNat 18 i) = .val v) : Step F (σ.at c) (.next ({ σ with accu := v }.at (c + n))) := by
  have e' : (σ.at c).accu = .block a := e
  have g' : (σ.at c).heap (a + 1 + BitVec.ofNat 18 i) = .val v := g
  rcases h with ⟨h1, h2, rfl⟩ | ⟨hi, h1, rfl⟩
  · refine (step_loc h1 (op := .getfield none) rfl).eq ?_
    simp only [exec, exec.operand, at_pc, loc_one, (F.of_get h2).1, loc_two, Spec.field, e', word18, g']; rfl
  · have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;>
    · refine (step_loc h1 rfl).eq ?_
      simp only [exec, exec.operand, at_pc, loc_one, Spec.field, e', lit18, g']; rfl

/-- SETFIELD i, in either form. -/
theorem setfield_step {a : BitVec 18} {i n : Nat} {v : Value}
    (h : (F.get c = some (word (77 : Nat)) ∧ F.get (c + 1) = some (word i) ∧ n = 2) ∨ (i ≤ 3 ∧ F.get c = some (word (73 + i : Nat)) ∧ n = 1))
    (e : σ.accu = .block a) (g : σ.heap (a + 1 + BitVec.ofNat 18 i) = .val v) :
    Step F (σ.at c) (.next ({ σ with accu := .int 0, sp := σ.sp + 1, heap := lay σ.heap (a + 1 + BitVec.ofNat 18 i) 1 fun _ => .val (σ.stack σ.sp) }.at (c + n))) := by
  have e' : (σ.at c).accu = .block a := e
  have g' : (σ.at c).heap (a + 1 + BitVec.ofNat 18 i) = .val v := g
  rcases h with ⟨h1, h2, rfl⟩ | ⟨hi, h1, rfl⟩
  · refine (step_loc h1 (op := .setfield none) rfl).eq ?_
    simp only [exec, exec.operand, at_pc, loc_one, (F.of_get h2).1, loc_two, Spec.field, e', word18, g']; rfl
  · have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;>
    · refine (step_loc h1 rfl).eq ?_
      simp only [exec, exec.operand, at_pc, loc_one, Spec.field, e', lit18, g']; rfl

/-- A field of a block. -/
theorem field_cell {a : BitVec 18} {i : Nat} {v : Value} (g : σ.heap (cellAt a i) = .val v) : σ.field (.block a) (word i) = some v := by
  simp only [Spec.field, word18]; rw [show a + 1 + BitVec.ofNat 18 i = cellAt a i from rfl, g]

/-! ### Straight-line code -/

theorem slot_accu (i : Nat) : ({ σ with accu := σ.stack (σ.sp + BitVec.ofNat 15 i) } : Spec) = { σ with accu := σ.stack (slot (σ.sp.toNat + i)) } := by rw [slot_sp]

theorem Must.acc {s : St} (w : WF s) (i : Nat) (v : Int) (hv : v = i) (ag : AgreeH F ((s.emit 8).emit v) s.fz ((s.emit 8).emit v).fz) {x : Spec} (h : At s x σ)
    (g : ∀ j y, k ≤ j → At ((s.emit 8).emit v) y { σ with accu := σ.stack (slot (σ.sp.toNat + i)) } → Must F P j y) : Must F P k x := by
  subst hv
  have := (load_ok (load_acc i) (fun _ _ => rfl) (fun _ _ => rfl) w).2 F x σ (ag.line w (by simp)) trivial h
  rw [slot_accu] at this
  exact Must.from this g
theorem Must.const {s : St} (w : WF s) (n : BitVec 31) (v : Int) (hv : v = n.toInt) (ag : AgreeH F ((s.emit 103).emit v) s.fz ((s.emit 103).emit v).fz) {x : Spec} (h : At s x σ)
    (g : ∀ j y, k ≤ j → At ((s.emit 103).emit v) y { σ with accu := .int n } → Must F P j y) : Must F P k x := by
  subst hv
  exact Must.from ((load_ok (load_const n) (fun _ _ => rfl) (fun _ _ => rfl) w).2 F x σ (ag.line w (by simp)) trivial h) g
theorem Must.global {s : St} (w : WF s) (i : Nat) (ag : AgreeH F ((s.emit 53).emit i) s.fz ((s.emit 53).emit i).fz) {x : Spec} (h : At s x σ)
    (g : ∀ j y, k ≤ j → At ((s.emit 53).emit i) y { σ with accu := σ.globals (BitVec.ofNat 13 i) } → Must F P j y) : Must F P k x :=
  Must.from ((load_ok (load_global i) (fun _ _ => rfl) (fun _ _ => rfl) w).2 F x σ (ag.line w (by simp)) trivial h) g
theorem Must.envacc {s : St} (w : WF s) (i : Nat) {z : Value} (hz : σ.field σ.env (word i) = some z) (ag : AgreeH F ((s.emit 25).emit i) s.fz ((s.emit 25).emit i).fz) {x : Spec} (h : At s x σ)
    (g : ∀ j y, k ≤ j → At ((s.emit 25).emit i) y { σ with accu := z } → Must F P j y) : Must F P k x := by
  have := (load_ok (load_env i) (fun _ _ => rfl) (fun _ _ => rfl) w).2 F x σ (ag.line w (by simp)) ⟨z, hz⟩ h
  simp only [hz, Option.getD_some] at this
  exact Must.from this g
/-- PUSH; `t` is whatever follows. -/
theorem Must.push {s t : St} (w : WF s) (e : Ext (s.emit 9) t) (ag : AgreeH F t s.fz t.fz) {x : Spec} (h : At s x σ)
    (g : ∀ j y, k ≤ j → Room σ → At (s.emit 9) y σ.push → Must F P j y) : Must F P k x := by
  have P := push_ext w
  have a := ag.left e
  have := push_go (F := F) w h (fun w' h1 h2 => by
    rw [(a.left (Ext.mk P.1.wf (Nat.le_refl _) (fun _ _ => rfl) (no_new rfl))).line w (by simp) w' h1 (by rw [P.2.2.1]; exact h2), P.2.2.2.2.1 w' h2])
  exact Must.from (Q := fun y => At (s.emit 9) y σ.push ∧ Room σ) this (fun j y hj q => g j y hj q.2 q.1)
theorem Must.pop {s : St} (w : WF s) (n : Nat) (v : Int) (hv : v = n) (ag : AgreeH F ((s.emit 19).emit v) s.fz ((s.emit 19).emit v).fz) {x : Spec} (h : At s x σ)
    (g : ∀ j y, k ≤ j → At ((s.emit 19).emit v) y { σ with sp := σ.sp + BitVec.ofNat 15 n } → Must F P j y) : Must F P k x := by
  subst hv; exact Must.from ((pop_state w n).2 F x σ (ag.line w (by simp)) h) g
/-- An instruction that is settled at once: the machine is at it, and its words are known. -/
theorem Must.adds {s t : St} (A : Adds s t n) (w : WF s) (e : t.pending = s.pending) (ag : AgreeH F t s.fz t.fz) {x : Spec} (h : At s x σ)
    (g : ∀ j, k ≤ j → Room σ → Agree F t s.cp (s.cp + n) → Must F P j (σ.at s.cp)) : Must F P k x := by
  have a := ag.line w e
  have l := w.le
  refine Must.settle w h (fun x h1 h2 => by rw [a x h1 (by rw [A.fz]; omega), A.same x h2]) fun j hj r => ?_
  exact g j hj r (fun x h1 h2 => a x (by omega) (by rw [A.fz]; exact h2))
/-- One step from a settled place to another. -/
theorem Must.next {s : Spec} {u : Spec} (st : Step F s (.next u)) (g : Must F P (k + 1) u) : Must F P k s := .step st g

theorem add_nat {a : BitVec 15} {k : Nat} (h : a.toNat + k < 2 ^ 15) : (a + BitVec.ofNat 15 k).toNat = a.toNat + k := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
theorem add_one {a : BitVec 15} (h : a.toNat + 1 < 2 ^ 15) : (a + 1).toNat = a.toNat + 1 := add_nat (k := 1) h

/-! ### Variables -/

/-- What a variable means: a local (or captured), or a global. -/
def Means (Γ : Ctx) (ρ : Locals) (μ : Store) (x : String) (v : Val) : Prop :=
  ρ.lookup x = some v ∨ (ρ.lookup x = none ∧ ∃ i, Γ.globals.lookup x = some i ∧ μ.globs i = some v)

theorem cap_get {cap : List String} {x : String} {i : Nat} (h : stackIdx cap x = some i) : cap[i]? = some x := idx_get h

theorem var_ok {Γ : Ctx} {cap env : List String} {S : String → Prop} {ρ : Locals} {z : String} {s t : St} (h : compVar Γ cap env z s = some t) (w : WF s) (ag : AgreeH F t s.fz t.fz)
    {x : Spec} (hx : At s x σ) (O : Ok F W μ σ) (E : EnvOk W σ env cap ρ S) (hS : S z) (hz : z ≠ "") {v : Val} (m : Means Γ ρ μ z v)
    (g : ∀ j y a, k ≤ j → At t y { σ with accu := a } → VR W v a → Ok F W μ { σ with accu := a } → Must F P j y) : Must F P k x := by
  unfold compVar at h
  cases hi : stackIdx env z with
  | some i =>
    rw [hi] at h; cases h
    obtain ⟨v', l, r⟩ := E.loc z i hS hz hi
    have hv : v' = v := by rcases m with m | m; · rw [l] at m; exact Option.some.inj m
                           · rw [l] at m; cases m.1
    subst hv
    have := idx_lt hi; have := E.len
    refine Must.acc w i _ rfl ag hx fun j y hj hy => g j y _ hj hy r (O.set_accu (O.stk (by omega) (by omega)))
  | none =>
    rw [hi] at h
    have hn := idx_none.1 hi
    cases hc : stackIdx cap z with
    | some c =>
      rw [hc] at h; cases h
      have hm : z ∈ cap := by have := cap_get hc; exact List.mem_of_getElem? this
      obtain ⟨c', q, a, v', e1, e2, e3, e4⟩ := E.capt z hS hz hn hm
      have hv : v' = v := by rcases m with m | m; · rw [e3] at m; exact Option.some.inj m
                             · rw [e3] at m; cases m.1
      subst hv
      obtain ⟨m1, m2, m3⟩ := O.mem a _ e2
      obtain ⟨n1, _, _, _, _, _, _, n8⟩ := m3
      obtain ⟨y, hy, r⟩ := n8 c z (cap_get hc)
      obtain ⟨v'', l, r⟩ := r (.inl rfl)
      rw [e4] at l; cases l
      have hlt := idx_lt hc
      exact Must.envacc w (2 + c) (by rw [e1]; exact field_cell hy) ag hx fun j y' hj hy' => g j y' _ hj hy' r (O.set_accu (O.fld e2 (by omega) hy))
    | none =>
      rw [hc] at h
      have l := E.out z hS hz hn (idx_none.1 hc)
      rcases m with m | ⟨_, i, m1, m2⟩
      · rw [l] at m; cases m
      · rw [m1] at h; cases h
        obtain ⟨hk, r⟩ := O.globs i v m2
        exact Must.global w i ag hx fun j y hj hy => g j y _ hj hy r (O.set_accu (O.glob hk))

end Ml
