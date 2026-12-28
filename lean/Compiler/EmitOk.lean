import Compiler.Emit
/-
The emitter is right: merging PUSH into the load after it, POP with POP, and using the one-word forms do not change
what the code does.  Its latest instruction may still be taken back (a PUSH or a POP, unless a branch can land after
it), so the machine is followed one instruction behind: `At st x σ` says that `x` is where the machine really is when
the emitted program, read naively, would be in state `σ` at `st.cp`.
-/
namespace Ml
open Vm
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option autoImplicit false

def word (v : Int) : BitVec 32 := BitVec.ofInt 32 v
def loc (w : Nat) : BitVec 24 := BitVec.ofNat 24 w

theorem loc_add (w k : Nat) : loc (w + k) = loc w + BitVec.ofNat 24 k := by simp [loc, BitVec.ofNat_add]
theorem loc_one (w : Nat) : loc w + 1 = loc (w + 1) := by rw [loc_add]; rfl
theorem loc_two (w : Nat) : loc w + 2 = loc (w + 2) := by rw [loc_add]; rfl

theorem target_loc (p t : Nat) : target (loc p) (word ((t : Int) - p)) = loc t := by
  apply BitVec.eq_of_toNat_eq
  simp only [target, loc, word, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofInt, BitVec.toNat_ofNat]
  omega

/-- The code memory, and how many words of it are program. -/
structure Mem where
  code : Code
  size : Nat
  le : size ≤ 2 ^ 24
  /-- the heap: its first word that can move, and the size of each half -/
  low : Nat
  semi : Nat
  fits : low + 2 * semi < 2 ^ 18

/-- A word of the program. -/
def Mem.get (F : Mem) (w : Nat) : Option (BitVec 32) := if w < F.size then some (F.code (loc w)) else none

theorem Mem.of_get {F : Mem} {w : Nat} {v : BitVec 32} (h : F.get w = some v) : F.code (loc w) = v ∧ (loc w).toNat < F.size := by
  unfold Mem.get at h; split at h
  · next hw =>
    refine ⟨Option.some.inj h, ?_⟩
    have := F.le
    rw [loc, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hw
  · cases h

/-- One step, taken inside the program. -/
def Step (F : Mem) (s : Spec) (o : Outcome) : Prop := s.pc.toNat < F.size ∧ s.step F.code = o
theorem Step.eq {F : Mem} {s : Spec} {o o' : Outcome} (h : Step F s o) (e : o = o') : Step F s o' := e ▸ h

/-- The margin the hardware keeps at the end of the stack. -/
def Room (s : Spec) : Prop := 256 ≤ s.sp.toNat
/-- The stack has run into that margin: this is where the hardware raises Stack_overflow. -/
def Full (s : Spec) : Prop := s.sp.toNat < 256
theorem room_or (s : Spec) : Room s ∨ Full s := by unfold Room Full; omega

/-- `k` steps of the bytecode machine, inside the program and with room on the stack. -/
def Go (F : Mem) : Nat → Spec → Spec → Prop
  | 0, s, t => s = t
  | k + 1, s, t => ∃ u, Room s ∧ Step F s (.next u) ∧ Go F k u t

theorem Go.one {F : Mem} {s t : Spec} (h : Step F s (.next t)) (r : Room s) : Go F 1 s t := ⟨t, r, h, rfl⟩
theorem Go.trans {F : Mem} : ∀ {j k : Nat} {s t u : Spec}, Go F j s t → Go F k t u → Go F (j + k) s u
  | 0, k, s, t, u, h1, h2 => by rw [Nat.zero_add]; cases h1; exact h2
  | j + 1, k, s, t, u, ⟨v, r, hv, h1⟩, h2 => by rw [Nat.succ_add]; exact ⟨v, r, hv, h1.trans h2⟩

/-- The same state, at another place in the code. -/
def _root_.Vm.Spec.at (s : Spec) (w : Nat) : Spec := { s with pc := loc w }
open St

/-- Where the latest instruction starts, if it may still be taken back. -/
def St.tent (s : St) : Option Nat :=
  if s.barrier = some s.cp then none else if s.op = 9 ∨ s.op = 19 then s.last else none
/-- The code below this will not change again (but for branches still to be patched). -/
def St.fz (s : St) : Nat := s.tent.getD s.cp

structure WF (s : St) : Prop where
  pend : s.pend = 0
  ret : s.retAdd = 0
  bar : ∀ b, s.barrier = some b → b ≤ s.cp
  push : s.barrier ≠ some s.cp → s.op = 9 → ∃ q, s.last = some q ∧ q + 1 = s.cp ∧ s.code q = 9
  pop : s.barrier ≠ some s.cp → s.op = 19 → ∃ q k : Nat, s.last = some q ∧ q + 2 = s.cp ∧ s.code q = 19 ∧ s.code (q + 1) = k
  /-- the operands still to be patched are in what is settled -/
  holes : ∀ it, it ∈ s.pending → it.pos < s.fz
  uniq : (s.pending.map (·.pos)).Nodup

inductive Tent (s : St) : Prop
  | none (h : s.tent = none) (f : s.fz = s.cp)
  | push (q : Nat) (h : s.tent = some q) (f : s.fz = q) (b : s.barrier ≠ some s.cp) (o : s.op = 9) (l : s.last = some q) (e : q + 1 = s.cp) (c : s.code q = 9)
  | pop (q k : Nat) (h : s.tent = some q) (f : s.fz = q) (b : s.barrier ≠ some s.cp) (o : s.op = 19) (l : s.last = some q) (e : q + 2 = s.cp) (c : s.code q = 19) (d : s.code (q + 1) = k)

theorem WF.tent {s : St} (w : WF s) : Tent s := by
  by_cases b : s.barrier = some s.cp
  · exact .none (by simp [St.tent, b]) (by simp [St.fz, St.tent, b])
  by_cases o : s.op = 9
  · obtain ⟨q, l, e, c⟩ := w.push b o
    exact .push q (by simp [St.tent, b, o, l]) (by simp [St.fz, St.tent, b, o, l]) b o l e c
  by_cases o' : s.op = 19
  · obtain ⟨q, k, l, e, c, d⟩ := w.pop b o'
    exact .pop q k (by simp [St.tent, b, o', l]) (by simp [St.fz, St.tent, b, o', l]) b o' l e c d
  · exact .none (by simp [St.tent, o, o']) (by simp [St.fz, St.tent, o, o'])

theorem WF.le {s : St} (w : WF s) : s.fz ≤ s.cp := by
  cases w.tent with
  | none t f => omega
  | push q t f b o l e c => omega
  | pop q k t f b o l e c d => omega

/-- What the instruction that may be taken back does. -/
def St.eff (s : St) (x : Spec) (q : Nat) : Spec :=
  if s.op = 9 then x.push else { x with sp := x.sp + (word (s.code (q + 1))).setWidth 15 }

def At (s : St) (x σ : Spec) : Prop := Room x ∧
  match s.tent with
  | none => x = σ.at s.cp
  | some q => x.pc = loc q ∧ σ.at 0 = (s.eff x q).at 0

/-- The final code `F` is what `s` holds, from `a` up to `b`. -/
def Agree (F : Mem) (s : St) (a b : Nat) : Prop := ∀ w, a ≤ w → w < b → F.get w = some (word (s.code w))

/-- `t` comes from `s` by emitting more: what was settled stays. -/
structure Ext (s t : St) : Prop where
  wf : WF t
  le : s.fz ≤ t.fz
  same : ∀ w, w < s.fz → t.code w = s.code w
  new : ∃ l, t.pending = l ++ s.pending ∧ ∀ it, it ∈ l → s.fz ≤ it.pos ∧ it.pos < t.fz

theorem Ext.trans {s t u : St} (h : Ext s t) (g : Ext t u) : Ext s u :=
  ⟨g.wf, Nat.le_trans h.le g.le, fun w hw => by rw [g.same w (Nat.lt_of_lt_of_le hw h.le), h.same w hw], by
    obtain ⟨l, e, a⟩ := h.new; obtain ⟨l', e', a'⟩ := g.new
    refine ⟨l' ++ l, by rw [e', e, List.append_assoc], fun it hi => ?_⟩
    have := h.le; have := g.le
    rcases List.mem_append.mp hi with hi | hi
    · have := a' it hi; omega
    · have := a it hi; omega⟩

theorem no_new {s t : St} (e : t.pending = s.pending) : ∃ l, t.pending = l ++ s.pending ∧ ∀ it, it ∈ l → s.fz ≤ it.pos ∧ it.pos < t.fz :=
  ⟨[], e, fun _ h => by cases h⟩
theorem WF.keep {s t : St} (w : WF s) (e : t.pending = s.pending) (l : s.fz ≤ t.fz) : ∀ it, it ∈ t.pending → it.pos < t.fz :=
  fun it h => Nat.lt_of_lt_of_le (w.holes it (e ▸ h)) l

@[simp] theorem at_at (s : Spec) (a b : Nat) : (s.at a).at b = s.at b := rfl
theorem at_of {s t : Spec} (a : Nat) (h : s.at 0 = t.at 0) : s.at a = t.at a := by
  have := congrArg (fun s => s.at a) h; simpa using this
@[simp] theorem at_pc (s : Spec) (a : Nat) : (s.at a).pc = loc a := rfl
theorem at_self {s : Spec} {q : Nat} (h : s.pc = loc q) : s.at q = s := by cases s; simp only [Vm.Spec.at] at *; subst h; rfl

/-- To run one instruction whose words are known. -/
theorem step_loc {F : Mem} {σ : Spec} {c m : Nat} {op : Op} (h : F.get c = some (word m)) (d : decode ((word m).setWidth 8) = some op) :
    Step F (σ.at c) (exec F.code (σ.at c) op) := ⟨(F.of_get h).2, by simp only [Spec.step, at_pc, (F.of_get h).1, d]⟩

theorem word_nat15 (k : Nat) : (word k).setWidth 15 = BitVec.ofNat 15 k := by
  apply BitVec.eq_of_toNat_eq; simp [word, BitVec.toNat_ofInt]

/-- The machine catches up, if the instruction that might have been taken back was not. -/
theorem settle {F : Mem} {s : St} (w : WF s) {x σ : Spec} (h : At s x σ) (a : Agree F s s.fz s.cp) :
    ∃ k, Go F k x (σ.at s.cp) := by
  obtain ⟨r, h⟩ := h
  cases w.tent with
  | none t f => rw [t] at h; exact ⟨0, h⟩
  | push q t f b o l e c =>
    simp only [t] at h
    refine ⟨1, .one ?_ r⟩
    have st := step_loc (F := F) (σ := x) (c := q) (m := 9) (op := .push) (by rw [a q (by omega) (by omega), c]; rfl) rfl
    rw [at_self h.1] at st
    refine st.eq ?_
    rw [exec, at_of _ h.2, h.1, loc_one, e]
    simp [St.eff, o, Vm.Spec.at]
  | pop q k t f b o l e c d =>
    simp only [t] at h
    refine ⟨1, .one ?_ r⟩
    have st := step_loc (F := F) (σ := x) (c := q) (m := 19) (op := .pop) (by rw [a q (by omega) (by omega), c]; rfl) rfl
    rw [at_self h.1] at st
    refine st.eq ?_
    rw [exec, at_of _ h.2, h.1, loc_one, loc_two, e, (F.of_get (a (q + 1) (by omega) (by omega))).1]
    simp [St.eff, o, Vm.Spec.at]

/-! ### Instructions that are never merged -/

/-- Opcodes that `done` leaves alone. -/
def Plain (m : Nat) : Prop := 9 < m ∧ m ≠ 40 ∧ m ≠ 19 ∧ m ≠ 25 ∧ m ≠ 103 ∧ m ≠ 53 ∧ m ≠ 71 ∧ m ≠ 77 ∧ m ≠ 87

theorem Plain.sw {m : Nat} (h : Plain m) : m ≠ 87 := h.2.2.2.2.2.2.2.2

theorem done_plain {s : St} {q : Nat} (h : s.op = 9 ∨ Plain s.op) : s.done q = s := by
  rcases h with h | ⟨h0, h1, h2, h3, h4, h5, h6, h7, _⟩
  · simp [done, h]
  · have : ¬ s.op ≤ 7 := by omega
    have : s.op ≠ 8 := by omega
    simp [done, *]

theorem unpop_id {s : St} {w : Int} (h : w ≠ 40) : s.unpop w = s := by unfold unpop; split <;> simp [h]

/-- After the opcode word. -/
def St.op1 (s : St) (m : Nat) : St :=
  { s with code := upd s.code s.cp m, prev := s.last, prevOp := s.op, last := some s.cp, op := m, cp := s.cp + 1, pend := nops m, nth := 0 }
/-- After its one operand. -/
def St.op2 (s : St) (m : Nat) (v : Int) : St :=
  { s with code := upd (upd s.code s.cp m) (s.cp + 1) v, prev := s.last, prevOp := s.op, last := some s.cp, op := m, cp := s.cp + 2, pend := 0, nth := 1 }

theorem emit_op {s : St} (w : WF s) {m : Nat} (h : m ≠ 40) : s.emit m = (s.op1 m).finished := by
  have e : ¬ s.pend > 0 := by rw [w.pend]; omega
  rw [emit, if_neg e, unpop_id (by omega)]; simp [op1]

theorem emit0 {s : St} (w : WF s) {m : Nat} (h : m = 9 ∨ Plain m) (n : nops m = 0) : s.emit m = s.op1 m := by
  have : m ≠ 40 := by rcases h with h | h; · omega
                      · exact h.2.1
  rw [emit_op w this]; simp [finished, op1, n, done_plain, h]

theorem emit1 {s : St} (w : WF s) {m : Nat} (h : m ≠ 40 ∧ m ≠ 87) (n : nops m = 1) (v : Int) : (s.emit m).emit v = (s.op2 m v).done s.cp := by
  rw [emit_op w h.1]; simp [finished, op1, n, emit, op2, h.2]

theorem upd_other {f : Nat → Int} {a w : Nat} {v : Int} (h : w ≠ a) : upd f a v w = f w := if_neg h
@[simp] theorem upd_same {f : Nat → Int} {a : Nat} {v : Int} : upd f a v a = v := if_pos rfl

/-- `t` is `s` with one more instruction, of `n` words, that is settled at once. -/
structure Adds (s t : St) (n : Nat) : Prop where
  ext : Ext s t
  tent : t.tent = none
  cp : t.cp = s.cp + n
  fz : t.fz = s.cp + n
  same : ∀ w, w < s.cp → t.code w = s.code w

theorem Adds.of {s t : St} {n : Nat} (w : WF s) (p : t.pend = 0) (r : t.retAdd = 0) (b : ∀ b, t.barrier = some b → b ≤ t.cp)
    (o : t.op ≠ 9 ∧ t.op ≠ 19) (c : t.cp = s.cp + n) (h : ∀ w, w < s.cp → t.code w = s.code w)
    (pe : t.pending = s.pending := by rfl) : Adds s t n := by
  have tn : t.tent = none := by simp [St.tent, o]
  have f : t.fz = s.cp + n := by simp [St.fz, tn, c]
  have l : s.fz ≤ t.fz := by have := w.le; omega
  exact ⟨⟨⟨p, r, b, fun _ h => absurd h o.1, fun _ h => absurd h o.2, w.keep pe l, pe ▸ w.uniq⟩, l, fun x hx => h x (by have := w.le; omega), no_new pe⟩, tn, c, f, h⟩

theorem at_none {s : St} (n : s.tent = none) {x σ : Spec} : At s x σ ↔ x = σ.at s.cp ∧ Room σ := by
  simp only [At, n]; exact ⟨fun h => ⟨h.2, by have := h.1; rw [h.2] at this; exact this⟩, fun h => ⟨by rw [h.1]; exact h.2, h.1⟩⟩
theorem Adds.at {s t : St} {n : Nat} (h : Adds s t n) {x σ : Spec} : At t x σ ↔ x = σ.at t.cp ∧ Room σ := at_none h.tent

theorem bar_lt {s : St} (w : WF s) {n : Nat} : ∀ b, s.barrier = some b → b ≤ s.cp + n := fun b h => by have := w.bar b h; omega

theorem adds0 {s : St} (w : WF s) {m : Nat} (h : Plain m) (n : nops m = 0) : Adds s (s.emit m) 1 ∧ (s.emit m).code s.cp = m := by
  rw [emit0 w (.inr h) n]
  exact ⟨.of w n w.ret (bar_lt w) ⟨by simp only [op1]; have := h.1; omega, h.2.2.1⟩ rfl (fun x hx => upd_other (by omega)), upd_same⟩

theorem adds1 {s : St} (w : WF s) {m : Nat} (h : Plain m) (n : nops m = 1) (v : Int) :
    Adds s ((s.emit m).emit v) 2 ∧ ((s.emit m).emit v).code s.cp = m ∧ ((s.emit m).emit v).code (s.cp + 1) = v := by
  rw [emit1 w ⟨h.2.1, h.sw⟩ n, done_plain (.inr h)]
  refine ⟨.of w rfl w.ret (bar_lt w) ⟨by simp only [op2]; have := h.1; omega, h.2.2.1⟩ rfl
    (fun x hx => by simp only [op2]; rw [upd_other (by omega), upd_other (by omega)]), ?_, by simp [op2]⟩
  simp only [op2]; rw [upd_other (by omega)]; exact upd_same

/-- A branch, with its operand to be patched: here () marks the operand's own place. -/
theorem adds_br {s : St} (w : WF s) {m : Nat} (h : Plain m) (n : nops m = 1) :
    Adds s ((s.emit m).here.emit 0) 2 ∧ ((s.emit m).here.emit 0).code s.cp = m ∧ (s.emit m).cp = s.cp + 1 := by
  have e : (s.emit m) = s.op1 m := by rw [emit_op w h.2.1]; simp [finished, op1, n]
  have e2 : (s.op1 m).here.emit 0 = { s.op2 m 0 with barrier := some (s.cp + 1) } := by
    simp only [here, emit, op1, n, op2, h.sw, false_and, if_false]
    simp only [finished, Nat.lt_irrefl, gt_iff_lt, Nat.zero_lt_one, if_true, Nat.sub_self]
    rw [done_plain (Or.inr h)]
  rw [e, e2]
  refine ⟨.of w rfl w.ret (fun b hb => by simp only [Option.some.injEq] at hb; simp only [op2]; omega) ⟨by simp only [op2]; have := h.1; omega, h.2.2.1⟩ rfl
    (fun x hx => by simp only [op2]; rw [upd_other (by omega), upd_other (by omega)]), ?_, rfl⟩
  simp only [op2]; rw [upd_other (by omega)]; exact upd_same

/-! ### here () and patches -/

theorem here_ext {s : St} (w : WF s) : Ext s s.here ∧ s.here.tent = none ∧ s.here.fz = s.cp := by
  have t : s.here.tent = none := by simp [St.tent, here]
  have f : s.here.fz = s.cp := by rw [St.fz, t]; rfl
  have l : s.fz ≤ s.here.fz := by rw [f]; exact w.le
  refine ⟨⟨⟨w.pend, w.ret, fun b h => ?_, fun h => absurd rfl h, fun h => absurd rfl h, w.keep rfl l, w.uniq⟩, l, fun _ _ => rfl, no_new rfl⟩, t, f⟩
  simp only [here, Option.some.injEq] at h ⊢; omega

theorem patch_wf {s : St} (w : WF s) (t : s.tent = none) (a b : Nat) :
    WF (s.patch a b) ∧ (s.patch a b).tent = none ∧ (s.patch a b).fz = s.fz ∧ (s.patch a b).cp = s.cp := by
  have t' : (s.patch a b).tent = none := t
  have f' : (s.patch a b).fz = s.fz := by rw [St.fz, St.fz, t, t']; rfl
  refine ⟨⟨w.pend, w.ret, w.bar, fun h o => ?_, fun h o => ?_, w.keep rfl (by rw [f']; exact Nat.le_refl _), w.uniq⟩, t', f', rfl⟩
  · obtain ⟨q, l, _⟩ := w.push h o
    have h' : s.barrier ≠ some s.cp := h; have o' : s.op = 9 := o
    simp [St.tent, h', o', l] at t
  · obtain ⟨q, k, l, _⟩ := w.pop h o
    have h' : s.barrier ≠ some s.cp := h; have o' : s.op = 19 := o
    simp [St.tent, h', o', l] at t

/-! ### PUSH and POP -/

theorem push_ext {s : St} (w : WF s) : Ext s (s.emit 9) ∧ (s.emit 9).tent = some s.cp ∧ (s.emit 9).fz = s.cp ∧ (s.emit 9).cp = s.cp + 1
    ∧ (∀ x, x < s.cp → (s.emit 9).code x = s.code x) ∧ (s.emit 9).op = 9 := by
  have e : s.emit 9 = s.op1 9 := emit0 w (.inl rfl) rfl
  rw [e]
  have b : (s.op1 9).barrier ≠ some (s.op1 9).cp := by
    intro h; have := w.bar _ h; simp only [op1] at this; omega
  have t : (s.op1 9).tent = some s.cp := by rw [St.tent, if_neg b]; simp [op1]
  have f : (s.op1 9).fz = s.cp := by simp [St.fz, t]
  have sm : ∀ x, x < s.cp → (s.op1 9).code x = s.code x := fun x hx => upd_other (by omega)
  refine ⟨⟨⟨rfl, w.ret, bar_lt w, fun _ _ => ⟨s.cp, rfl, rfl, upd_same⟩, fun _ h => by simp [op1] at h, w.keep rfl (by rw [f]; exact w.le), w.uniq⟩, by rw [f]; exact w.le,
    fun x hx => sm x (by have := w.le; omega), no_new rfl⟩, t, f, rfl, sm, rfl⟩

/-- PUSH: nothing is executed yet, but what came before it is. -/
theorem push_go {F : Mem} {s : St} (w : WF s) {x σ : Spec} (h : At s x σ) (a : Agree F s s.fz s.cp) :
    ∃ k y, Go F k x y ∧ (At (s.emit 9) y σ.push ∧ Room σ ∨ Full y) := by
  obtain ⟨k, g⟩ := settle w h a
  obtain ⟨_, t, _, _, _, o⟩ := push_ext w
  refine ⟨k, _, g, (room_or σ).imp (fun r => ⟨⟨r, ?_⟩, r⟩) id⟩
  simp only [t, at_pc, true_and, St.eff, o, if_pos]
  rfl

theorem pop_state {s : St} (w : WF s) (k : Nat) : Ext s ((s.emit 19).emit k) ∧
    ∀ (F : Mem) (x σ : Spec), Agree F ((s.emit 19).emit k) s.fz ((s.emit 19).emit k).fz → At s x σ →
      ∃ j y, Go F j x y ∧ (At ((s.emit 19).emit k) y { σ with sp := σ.sp + BitVec.ofNat 15 k } ∨ Full y) := by
  rw [show ((19 : Int)) = ((19 : Nat) : Int) from rfl, emit1 w (by omega) rfl]
  -- without a merge
  have plain : (s.op2 19 k).done s.cp = s.op2 19 k → Ext s (s.op2 19 k) ∧
    ∀ (F : Mem) (x σ : Spec), Agree F (s.op2 19 k) s.fz (s.op2 19 k).fz → At s x σ →
      ∃ j y, Go F j x y ∧ (At (s.op2 19 k) y { σ with sp := σ.sp + BitVec.ofNat 15 k } ∨ Full y) := by
    intro _
    have b : (s.op2 19 k).barrier ≠ some (s.op2 19 k).cp := by
      intro h; have := w.bar _ h; simp only [op2] at this; omega
    have t : (s.op2 19 k).tent = some s.cp := by rw [St.tent, if_neg b]; simp [op2]
    have f : (s.op2 19 k).fz = s.cp := by simp [St.fz, t]
    have sm : ∀ x, x < s.cp → (s.op2 19 k).code x = s.code x := fun x hx => by
      simp only [op2]; rw [upd_other (by omega), upd_other (by omega)]
    have c0 : (s.op2 19 k).code s.cp = 19 := by simp only [op2]; rw [upd_other (by omega)]; exact upd_same
    have c1 : (s.op2 19 k).code (s.cp + 1) = k := by simp [op2]
    refine ⟨⟨⟨rfl, w.ret, bar_lt w, fun _ h => by simp [op2] at h, fun _ _ => ⟨s.cp, k, rfl, rfl, c0, c1⟩, w.keep rfl (by rw [f]; exact w.le), w.uniq⟩, by rw [f]; exact w.le,
      fun x hx => sm x (by have := w.le; omega), no_new rfl⟩, fun F x σ a h => ?_⟩
    obtain ⟨j, g⟩ := settle w h (F := F) (fun v h1 h2 => by rw [a v h1 (by rw [f]; exact h2), sm v h2])
    refine ⟨j, _, g, (room_or σ).imp (fun r => ⟨r, ?_⟩) id⟩
    simp only [t, at_pc, true_and, St.eff, c1, word_nat15]
    simp [op2, Vm.Spec.at]
  cases w.tent with
  | pop q j t f b o l e c d =>
    -- POP j; POP k is POP (j + k)
    have m : (s.op2 19 k).done s.cp = { s.op2 19 k with code := upd (s.op2 19 k).code (q + 1) ((j + k : Nat) : Int), cp := s.cp, last := some q, prev := none, prevOp := 0 } := by
      have c1 : (s.op2 19 k).code (q + 1) = j := by simp only [op2]; rw [upd_other (by omega), upd_other (by omega), d]
      have c2 : (s.op2 19 k).code (s.cp + 1) = k := by simp [op2]
      have : (s.op2 19 k).op = 19 := rfl
      simp only [done, this, c1, c2]
      have c1' : upd (upd s.code s.cp 19) (s.cp + 1) k (q + 1) = j := c1
      simp only [op2]
      simp [l, o, e, b, c1']
    rw [m]
    generalize hu : ({ s.op2 19 k with code := upd (s.op2 19 k).code (q + 1) ((j + k : Nat) : Int), cp := s.cp, last := some q, prev := none, prevOp := 0 } : St) = u
    have ub : u.barrier ≠ some u.cp := by subst hu; exact b
    have uo : u.op = 19 := by subst hu; rfl
    have ul : u.last = some q := by subst hu; rfl
    have uc : u.cp = s.cp := by subst hu; rfl
    have up : u.pending = s.pending := by subst hu; rfl
    have t' : u.tent = some q := by rw [St.tent, if_neg ub]; simp [uo, ul]
    have f' : u.fz = q := by simp [St.fz, t']
    have c0 : u.code q = 19 := by subst hu; simp only [op2]; rw [upd_other (by omega), upd_other (by omega), upd_other (by omega), c]
    have c1 : u.code (q + 1) = ((j + k : Nat) : Int) := by subst hu; exact upd_same
    refine ⟨⟨⟨by subst hu; rfl, by subst hu; exact w.ret, by subst hu; exact w.bar, fun _ h => by omega, fun _ _ => ⟨q, _, ul, by omega, c0, c1⟩, w.keep up (by omega), up ▸ w.uniq⟩, by omega,
      fun x hx => by subst hu; simp only [op2]; rw [upd_other (by omega), upd_other (by omega), upd_other (by omega)], no_new up⟩, fun F x σ a h => ⟨0, x, rfl, .inl ⟨h.1, ?_⟩⟩⟩
    have h := h.2
    simp only [t] at h
    simp only [t', h.1, true_and, St.eff, uo, c1, word_nat15]
    have e2 := h.2
    simp only [St.eff, o, d, word_nat15] at e2
    have := congrArg (fun s : Spec => ({ s with sp := s.sp + BitVec.ofNat 15 k } : Spec)) e2
    simp only [Vm.Spec.at] at this ⊢
    simpa [BitVec.ofNat_add, BitVec.add_assoc] using this
  | none t f =>
    have m : (s.op2 19 k).done s.cp = s.op2 19 k := by
      have : (s.op2 19 k).op = 19 := rfl
      simp only [done, this]; simp only [op2]
      cases hl : s.last with
      | none => simp
      | some p =>
        by_cases b : s.barrier = some s.cp
        · simp [b]
        · by_cases o : s.op = 19
          · simp [St.tent, b, o, hl] at t
          · simp [o]
    rw [m]; exact plain m
  | push q t f b o l e c =>
    have m : (s.op2 19 k).done s.cp = s.op2 19 k := by
      have : (s.op2 19 k).op = 19 := rfl
      simp only [done, this]; simp [op2, l, o]
    rw [m]; exact plain m

/-- A new, settled instruction: the machine catches up with it. -/
theorem Adds.go {F : Mem} {s t : St} {n : Nat} (A : Adds s t n) (w : WF s) {x σ : Spec} (h : At s x σ) (a : Agree F t s.fz t.fz) :
    ∃ k, Go F k x (σ.at s.cp) ∧ Agree F t s.cp (s.cp + n) := by
  have := w.le
  obtain ⟨k, g⟩ := settle (F := F) w h (fun x h1 h2 => by rw [a x h1 (by rw [A.fz]; omega), A.same x h2])
  exact ⟨k, g, fun x h1 h2 => a x (by omega) (by rw [A.fz]; exact h2)⟩

/-! ### Loads: ACC, CONSTINT, GETGLOBAL -/

/-- An instruction `m v` that only loads the accumulator, with `T`: its one-word form (opcode b + v, for lo ≤ v ≤ hi),
and its forms that push first (opcodes m' and b' + v).  `Q` is what it needs. -/
structure Load (m : Nat) (v : Int) (lo hi : Int) (b m' b' : Nat) (Q : Spec → Prop) (T : Spec → Value) : Prop where
  one : nops m = 1
  ne : m ≠ 40 ∧ m ≠ 9 ∧ m ≠ 19
  sw : m ≠ 87
  op' : m' ≠ 9 ∧ m' ≠ 19
  done : ∀ (t : St) (q : Nat), t.op = m → t.done q = (t.short q lo hi b).fuse q
  form : pushedForm m = some m' ∧ (m = 8 ∨ m = 25 ∨ m = 53 ∨ m = 103)
  sform : lo ≤ v → v ≤ hi → 0 ≤ v ∧ pushedForm (b + v.toNat) = some (b' + v.toNat) ∧
    ¬ (b + v.toNat = 8 ∨ b + v.toNat = 25 ∨ b + v.toNat = 53 ∨ b + v.toNat = 103) ∧ b + v.toNat ≠ 9 ∧ b + v.toNat ≠ 19 ∧ b' + v.toNat ≠ 9 ∧ b' + v.toNat ≠ 19
  stepL : ∀ (F : Mem) (σ : Spec) (c : Nat), Q σ → F.get c = some (word m) → F.get (c + 1) = some (word v) →
    Step F (σ.at c) (Outcome.next ({ σ with accu := T σ }.at (c + 2)))
  stepS : lo ≤ v → v ≤ hi → ∀ (F : Mem) (σ : Spec) (c : Nat), Q σ → F.get c = some (word (b + v)) →
    Step F (σ.at c) (Outcome.next ({ σ with accu := T σ }.at (c + 1)))
  stepPL : ∀ (F : Mem) (x : Spec) (c : Nat), Q x.push → F.get c = some (word m') → F.get (c + 1) = some (word v) →
    Step F (x.at c) (Outcome.next ({ x.push with accu := T x.push }.at (c + 2)))
  stepPS : lo ≤ v → v ≤ hi → ∀ (F : Mem) (x : Spec) (c : Nat), Q x.push → F.get c = some (word (b' + v)) →
    Step F (x.at c) (Outcome.next ({ x.push with accu := T x.push }.at (c + 1)))

theorem fuse_id {t : St} {q : Nat} (h : t.prevOp ≠ 9 ∨ t.barrier = some q ∨ ∀ p, t.prev = some p → p + 1 ≠ q) : t.fuse q = t := by
  unfold fuse; split
  · next f p hf hp => rw [if_neg]; rintro ⟨h1, h2, h3⟩; rcases h with h | h | h
                      · exact h h1
                      · exact h3 h
                      · exact h p hp h2
  · rfl

def St.shorter (s : St) (m : Nat) (v : Int) (b : Nat) : St :=
  { s.op2 m v with code := upd (s.op2 m v).code s.cp (b + v), cp := s.cp + 1, op := b + v.toNat }

theorem load_ok {m : Nat} {v lo hi : Int} {b m' b' : Nat} {Q : Spec → Prop} {T : Spec → Value} (L : Load m v lo hi b m' b' Q T) (hT : ∀ (σ : Spec) (w : Nat), T (σ.at w) = T σ)
    (hQ : ∀ (σ : Spec) (w : Nat), Q (σ.at w) = Q σ)
    {s : St} (w : WF s) :
    Ext s ((s.emit m).emit v) ∧ ∀ (F : Mem) (x σ : Spec), Agree F ((s.emit m).emit v) s.fz ((s.emit m).emit v).fz → Q σ → At s x σ →
      ∃ k y, Go F k x y ∧ (At ((s.emit m).emit v) y { σ with accu := T σ } ∨ Full y) := by
  rw [emit1 w ⟨L.ne.1, L.sw⟩ L.one, L.done _ _ rfl]
  have cc : (s.op2 m v).code (s.cp + 1) = v := by simp [op2]
  have c0 : (s.op2 m v).code s.cp = m := by simp only [op2]; rw [upd_other (by omega)]; exact upd_same
  have cs : ∀ x, x < s.cp → (s.op2 m v).code x = s.code x := fun x hx => by simp only [op2]; rw [upd_other (by omega), upd_other (by omega)]
  -- in the end: an instruction of n words, that does T
  have fin : ∀ (t : St) (n : Nat), 0 < n → Adds s t n → (∀ (F : Mem) (σ : Spec), Q σ → Agree F t s.cp (s.cp + n) →
      Step F (σ.at s.cp) (Outcome.next ({ σ with accu := T σ }.at (s.cp + n)))) →
      Ext s t ∧ ∀ (F : Mem) (x σ : Spec), Agree F t s.fz t.fz → Q σ → At s x σ → ∃ k y, Go F k x y ∧ (At t y { σ with accu := T σ } ∨ Full y) := by
    intro t n n0 A st
    refine ⟨A.ext, fun F x σ a hq h => ?_⟩
    obtain ⟨j, g, a'⟩ := A.go w h a
    rcases room_or σ with r | r
    · refine ⟨j + 1, _, g.trans (.one (st F σ hq a') r), .inl ?_⟩
      rw [A.at, A.cp]; exact ⟨rfl, r⟩
    · exact ⟨j, _, g, .inr r⟩
  have alone : (s.op ≠ 9 ∨ s.barrier = some s.cp) → Ext s (((s.op2 m v).short s.cp lo hi b).fuse s.cp) ∧ ∀ (F : Mem) (x σ : Spec),
      Agree F (((s.op2 m v).short s.cp lo hi b).fuse s.cp) s.fz (((s.op2 m v).short s.cp lo hi b).fuse s.cp).fz → Q σ → At s x σ →
      ∃ k y, Go F k x y ∧ (At (((s.op2 m v).short s.cp lo hi b).fuse s.cp) y { σ with accu := T σ } ∨ Full y) := by
    intro hh
    have hf : ∀ t : St, t.prevOp = s.op → t.barrier = s.barrier → t.fuse s.cp = t := fun t h1 h2 =>
      fuse_id (by rw [h1, h2]; rcases hh with h | h
                  · exact .inl h
                  · exact .inr (.inl h))
    by_cases hv : lo ≤ v ∧ v ≤ hi
    · have e : (s.op2 m v).short s.cp lo hi b = s.shorter m v b := by
        simp only [short, cc, shorter]; rw [if_pos hv]
      obtain ⟨v0, _, _, p1, p2, _⟩ := L.sform hv.1 hv.2
      rw [e, hf (s.shorter m v b) rfl rfl]
      refine fin _ 1 (by omega) (.of w rfl w.ret (bar_lt w) ⟨p1, p2⟩ rfl (fun x hx => ?_)) (fun F σ hq a => ?_)
      · simp only [shorter]; rw [upd_other (by omega)]; exact cs x hx
      · exact L.stepS hv.1 hv.2 F σ s.cp hq (by rw [a _ (Nat.le_refl _) (by omega)]; simp [shorter])
    · have e : (s.op2 m v).short s.cp lo hi b = s.op2 m v := by simp only [short, cc]; rw [if_neg hv]
      rw [e, hf (s.op2 m v) rfl rfl]
      refine fin _ 2 (by omega) (.of w rfl w.ret (bar_lt w) L.ne.2 rfl cs) (fun F σ hq a => ?_)
      exact L.stepL F σ s.cp hq (by rw [a _ (Nat.le_refl _) (by omega), c0]) (by rw [a _ (by omega) (by omega), cc])
  cases ht : w.tent with
  | none t f =>
    apply alone
    by_cases b : s.barrier = some s.cp
    · exact .inr b
    · refine .inl fun o => ?_
      obtain ⟨q, l, _⟩ := w.push b o; simp [St.tent, b, o, l] at t
  | pop q k t f b o l e c d => exact alone (.inl (by omega))
  | push q t f br o l e c =>
    -- merged: an instruction of n words at q that pushes, then does T
    have fin' : ∀ (u : St) (n : Nat), u.pending = s.pending → 0 < n → u.pend = 0 → u.retAdd = 0 → u.barrier = s.barrier → u.op ≠ 9 ∧ u.op ≠ 19 → u.cp = q + n →
        (∀ x, x < q → u.code x = s.code x) →
        (∀ (F : Mem) (x : Spec), Q x.push → Agree F u q (q + n) → Step F (x.at q) (Outcome.next ({ x.push with accu := T x.push }.at (q + n)))) →
        Ext s u ∧ ∀ (F : Mem) (x σ : Spec), Agree F u s.fz u.fz → Q σ → At s x σ → ∃ k y, Go F k x y ∧ (At u y { σ with accu := T σ } ∨ Full y) := by
      intro u n upe n0 up ur ub uo uc sm st
      have tn : u.tent = none := by simp [St.tent, uo]
      have fu : u.fz = q + n := by simp [St.fz, tn, uc]
      have wu : WF u := ⟨up, ur, fun b hb => by
          rw [ub] at hb; have := w.bar b hb; have : b ≠ s.cp := fun h => br (by rw [hb, h]); omega,
        fun _ h => absurd h uo.1, fun _ h => absurd h uo.2, w.keep upe (by omega), upe ▸ w.uniq⟩
      refine ⟨⟨wu, by omega, fun x hx => sm x (by omega), no_new upe⟩, fun F x σ a hq h => ?_⟩
      obtain ⟨rx, h⟩ := h
      simp only [t] at h
      have hqx : Q x.push := by
        have e2 := h.2; simp only [St.eff, o, if_pos] at e2; rw [← hQ x.push 0, ← e2, hQ]; exact hq
      refine ⟨1, _, .one (?_ : Step F x (Outcome.next ({ x.push with accu := T x.push }.at (q + n)))) rx, ?_⟩
      · have := st F x hqx (fun y h1 h2 => a y (by omega) (by omega)); rwa [at_self h.1] at this
      have e2 := h.2
      have ys : ({ x.push with accu := T x.push }.at (q + n) : Spec).sp = σ.sp := by
        have := congrArg Spec.sp e2; simp only [St.eff, o, if_pos] at this; exact this.symm
      refine (room_or σ).imp (fun r => (at_none tn).mpr ⟨?_, r⟩) (fun r => by unfold Full at *; rw [ys]; exact r)
      rw [uc]
      simp only [St.eff, o, if_pos] at e2
      have e3 := at_of (q + n) e2
      have e4 : T x.push = T σ := by rw [← hT x.push 0, ← e2, hT]
      rw [e4]
      have := congrArg (fun s : Spec => ({ s with accu := T σ } : Spec)) e3
      simpa [Vm.Spec.at] using this.symm
    have br' : s.barrier ≠ some s.cp := br
    by_cases hv : lo ≤ v ∧ v ≤ hi
    · obtain ⟨v0, pf, nh, p1, p2, p3, p4⟩ := L.sform hv.1 hv.2
      have e1 : (s.op2 m v).short s.cp lo hi b = s.shorter m v b := by
        simp only [short, cc, shorter]; rw [if_pos hv]
      have e2 : ((s.op2 m v).short s.cp lo hi b).fuse s.cp = { s.op2 m v with code := upd (upd (s.op2 m v).code s.cp (b + v)) q (b' + v), cp := q + 1, last := some q, op := b' + v.toNat, prev := none, prevOp := 0 } := by
        have : ((b' + v.toNat : Nat) : Int) = b' + v := by omega
        rw [e1]; simp only [shorter, fuse, pf]; simp only [op2, l, o, e, nh]
        simp [br', this]
        exact e
      rw [e2]
      refine fin' _ 1 rfl (by omega) rfl w.ret rfl ⟨p3, p4⟩ rfl (fun x hx => ?_) (fun F x hq a => ?_)
      · simp only []; rw [upd_other (by omega), upd_other (by omega)]; exact cs x (by omega)
      · exact L.stepPS hv.1 hv.2 F x q hq (by rw [a _ (Nat.le_refl _) (by omega)]; simp)
    · have e1 : (s.op2 m v).short s.cp lo hi b = s.op2 m v := by simp only [short, cc]; rw [if_neg hv]
      have e2 : ((s.op2 m v).short s.cp lo hi b).fuse s.cp = { s.op2 m v with code := upd (upd (s.op2 m v).code (q + 1) v) q m', cp := q + 2, last := some q, op := m', prev := none, prevOp := 0 } := by
        rw [e1]; have := L.form.2
        simp only [fuse, show (s.op2 m v).op = m from rfl, L.form.1, cc, this]
        simp only [op2, l, o, e]
        simp [br']
      rw [e2]
      refine fin' _ 2 rfl (by omega) rfl w.ret rfl L.op' rfl (fun x hx => ?_) (fun F x hq a => ?_)
      · simp only []; rw [upd_other (by omega), upd_other (by omega)]; exact cs x (by omega)
      · exact L.stepPL F x q hq (by rw [a _ (Nat.le_refl _) (by omega)]; simp) (by rw [a _ (by omega) (by omega)]; simp only []; rw [upd_other (by omega)]; simp)

/-! The loads. -/

theorem word_setWidth (n : Nat) (k : Nat) (h : n ≤ 32) : (word k).setWidth n = BitVec.ofNat n k := by
  apply BitVec.eq_of_toNat_eq
  simp only [word, BitVec.toNat_setWidth, BitVec.toNat_ofInt, BitVec.toNat_ofNat]
  have : (((k : Int) % ((2 ^ 32 : Nat) : Int)).toNat) = k % 2 ^ 32 := by omega
  rw [this]; exact Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 h)

theorem word_int (v : BitVec 31) : (word v.toInt).setWidth 31 = v := by
  apply BitVec.eq_of_toNat_eq
  have h := v.isLt
  simp only [word, BitVec.toNat_setWidth, BitVec.toNat_ofInt, BitVec.toInt_eq_toNat_cond]
  split <;> omega

theorem small {P : Nat → Prop} (h : ∀ k, k < 11 → P k) (v lo hi : Int) (h1 : 0 ≤ lo) (h2 : lo ≤ v) (h3 : v ≤ hi) (h4 : hi < 11) : P v.toNat := h _ (by omega)

theorem load_acc (i : Nat) : Load 8 i 0 7 0 18 10 (fun _ => True) (fun σ => σ.stack (σ.sp + BitVec.ofNat 15 i)) where
  one := rfl
  ne := by omega
  sw := by omega
  op' := by omega
  done t q h := by simp [done, h]
  form := ⟨rfl, .inl rfl⟩
  sform h1 h2 := by
    have : pushedForm i = some (i + 10) := by unfold pushedForm; rw [if_pos (by omega)]
    refine ⟨h1, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | omega | (rw [Int.toNat_natCast, Nat.zero_add, Nat.add_comm 10]; exact this)
  stepL F σ c _ h1 h2 := by
    refine (step_loc h1 (op := .acc none) rfl).eq ?_; simp only [exec, exec.operand, at_pc, loc_one, (F.of_get h2).1, loc_two, word_nat15]; rfl
  stepS h1 h2 F σ c _ h := by
    have hi : i < 8 := by omega
    have h : F.get c = some (word i) := by rw [h]; simp
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (refine (step_loc h rfl).eq ?_; simp only [exec, exec.operand, at_pc, loc_one]; rfl)
  stepPL F σ c _ h1 h2 := by
    refine (step_loc h1 (op := .pushacc none) rfl).eq ?_; simp only [exec, exec.operand, at_pc, loc_one, (F.of_get h2).1, loc_two, word_nat15]; rfl
  stepPS h1 h2 F σ c _ h := by
    have h : F.get c = some (word ((10 + i : Nat) : Int)) := by rw [h]; simp
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (refine (step_loc h rfl).eq ?_; simp only [exec, exec.operand, at_pc, loc_one]; rfl)

theorem load_const (v : BitVec 31) : Load 103 v.toInt 0 3 99 108 104 (fun _ => True) (fun _ => .int v) where
  one := rfl
  ne := by omega
  sw := by omega
  op' := by omega
  done t q h := by simp [done, h]
  form := ⟨rfl, by omega⟩
  sform h1 h2 := by
    have : pushedForm (99 + v.toInt.toNat) = some (104 + v.toInt.toNat) := by
      have : v.toInt.toNat = 0 ∨ v.toInt.toNat = 1 ∨ v.toInt.toNat = 2 ∨ v.toInt.toNat = 3 := by omega
      rcases this with h | h | h | h <;> rw [h] <;> rfl
    exact ⟨h1, this, by omega, by omega, by omega, by omega, by omega⟩
  stepL F σ c _ h1 h2 := by
    refine (step_loc h1 (op := .constint) rfl).eq ?_; simp only [exec, at_pc, loc_one, (F.of_get h2).1, loc_two, word_int]; rfl
  stepS h1 h2 F σ c _ h := by
    have : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by
      have : v.toInt = 0 ∨ v.toInt = 1 ∨ v.toInt = 2 ∨ v.toInt = 3 := by omega
      rcases this with h | h | h | h
      · exact .inl (BitVec.eq_of_toInt_eq h)
      · exact .inr (.inl (BitVec.eq_of_toInt_eq h))
      · exact .inr (.inr (.inl (BitVec.eq_of_toInt_eq h)))
      · exact .inr (.inr (.inr (BitVec.eq_of_toInt_eq h)))
    rcases this with rfl | rfl | rfl | rfl
    · refine (step_loc (m := 99) h (op := .const 0) rfl).eq ?_; simp only [exec, at_pc, loc_one]; rfl
    · refine (step_loc (m := 100) h (op := .const 1) rfl).eq ?_; simp only [exec, at_pc, loc_one]; rfl
    · refine (step_loc (m := 101) h (op := .const 2) rfl).eq ?_; simp only [exec, at_pc, loc_one]; rfl
    · refine (step_loc (m := 102) h (op := .const 3) rfl).eq ?_; simp only [exec, at_pc, loc_one]; rfl
  stepPL F σ c _ h1 h2 := by
    refine (step_loc h1 (op := .pushconstint) rfl).eq ?_; simp only [exec, at_pc, loc_one, (F.of_get h2).1, loc_two, word_int]; rfl
  stepPS h1 h2 F σ c _ h := by
    have : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by
      have : v.toInt = 0 ∨ v.toInt = 1 ∨ v.toInt = 2 ∨ v.toInt = 3 := by omega
      rcases this with h | h | h | h
      · exact .inl (BitVec.eq_of_toInt_eq h)
      · exact .inr (.inl (BitVec.eq_of_toInt_eq h))
      · exact .inr (.inr (.inl (BitVec.eq_of_toInt_eq h)))
      · exact .inr (.inr (.inr (BitVec.eq_of_toInt_eq h)))
    rcases this with rfl | rfl | rfl | rfl
    · refine (step_loc (m := 104) h (op := .pushconst 0) rfl).eq ?_; simp only [exec, at_pc, loc_one]; rfl
    · refine (step_loc (m := 105) h (op := .pushconst 1) rfl).eq ?_; simp only [exec, at_pc, loc_one]; rfl
    · refine (step_loc (m := 106) h (op := .pushconst 2) rfl).eq ?_; simp only [exec, at_pc, loc_one]; rfl
    · refine (step_loc (m := 107) h (op := .pushconst 3) rfl).eq ?_; simp only [exec, at_pc, loc_one]; rfl

theorem load_global (k : Nat) : Load 53 k 1 0 0 54 0 (fun _ => True) (fun σ => σ.globals (BitVec.ofNat 13 k)) where
  one := rfl
  ne := by omega
  sw := by omega
  op' := by omega
  done t q h := by
    have : t.short q 1 0 0 = t := by simp only [short]; rw [if_neg (by omega)]
    rw [this]; simp [done, h]
  form := ⟨rfl, by omega⟩
  sform h1 h2 := by omega
  stepL F σ c _ h1 h2 := by
    refine (step_loc h1 (op := .getglobal) rfl).eq ?_; simp only [exec, at_pc, loc_one, (F.of_get h2).1, loc_two, word_setWidth 13 k (by omega)]; rfl
  stepS h1 h2 := by omega
  stepPL F σ c _ h1 h2 := by
    refine (step_loc h1 (op := .pushgetglobal) rfl).eq ?_; simp only [exec, at_pc, loc_one, (F.of_get h2).1, loc_two, word_setWidth 13 k (by omega)]; rfl
  stepPS h1 h2 := by omega

/-- ENVACC k. -/
theorem load_env (k : Nat) : Load 25 k 1 4 20 30 25 (fun σ => ∃ v, σ.field σ.env (word k) = some v) (fun σ => (σ.field σ.env (word k)).getD (.int 0)) where
  one := rfl
  ne := by omega
  sw := by omega
  op' := by omega
  done t q h := by simp [done, h]
  form := ⟨rfl, by omega⟩
  sform h1 h2 := by
    have : pushedForm (20 + k) = some (25 + k) := by
      have : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> rfl
    exact ⟨by omega, this, by omega, by omega, by omega, by omega, by omega⟩
  stepL F σ c hq h1 h2 := by
    obtain ⟨v, hv⟩ := hq
    have hv' : (σ.at c).field (σ.at c).env (word k) = some v := hv
    refine (step_loc h1 (op := .envacc none) rfl).eq ?_
    simp only [exec, exec.operand, at_pc, loc_one, (F.of_get h2).1, loc_two, hv', hv, Option.getD_some]; rfl
  stepS h1 h2 F σ c hq h := by
    obtain ⟨v, hv⟩ := hq
    have h : F.get c = some (word ((20 + k : Nat) : Int)) := by rw [h]; simp
    have hv' : (σ.at c).field (σ.at c).env (word k) = some v := hv
    have : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · refine (step_loc h (op := .envacc (some 1)) rfl).eq ?_; simp only [exec, exec.operand, at_pc, loc_one, show (1 : BitVec 32) = word (1 : Nat) from rfl, hv', hv, Option.getD_some]; rfl
    · refine (step_loc h (op := .envacc (some 2)) rfl).eq ?_; simp only [exec, exec.operand, at_pc, loc_one, show (2 : BitVec 32) = word (2 : Nat) from rfl, hv', hv, Option.getD_some]; rfl
    · refine (step_loc h (op := .envacc (some 3)) rfl).eq ?_; simp only [exec, exec.operand, at_pc, loc_one, show (3 : BitVec 32) = word (3 : Nat) from rfl, hv', hv, Option.getD_some]; rfl
    · refine (step_loc h (op := .envacc (some 4)) rfl).eq ?_; simp only [exec, exec.operand, at_pc, loc_one, show (4 : BitVec 32) = word (4 : Nat) from rfl, hv', hv, Option.getD_some]; rfl
  stepPL F x c hq h1 h2 := by
    obtain ⟨v, hv⟩ := hq
    have hv' : (x.at c).field (x.at c).env (word k) = some v := hv
    refine (step_loc h1 (op := .pushenvacc none) rfl).eq ?_
    simp only [exec, exec.operand, at_pc, loc_one, (F.of_get h2).1, loc_two, hv', hv, Option.getD_some]; rfl
  stepPS h1 h2 F x c hq h := by
    obtain ⟨v, hv⟩ := hq
    have h : F.get c = some (word ((25 + k : Nat) : Int)) := by rw [h]; simp
    have hv' : (x.at c).field (x.at c).env (word k) = some v := hv
    have : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · refine (step_loc h (op := .pushenvacc (some 1)) rfl).eq ?_; simp only [exec, exec.operand, at_pc, loc_one, show (1 : BitVec 32) = word (1 : Nat) from rfl, hv', hv, Option.getD_some]; rfl
    · refine (step_loc h (op := .pushenvacc (some 2)) rfl).eq ?_; simp only [exec, exec.operand, at_pc, loc_one, show (2 : BitVec 32) = word (2 : Nat) from rfl, hv', hv, Option.getD_some]; rfl
    · refine (step_loc h (op := .pushenvacc (some 3)) rfl).eq ?_; simp only [exec, exec.operand, at_pc, loc_one, show (3 : BitVec 32) = word (3 : Nat) from rfl, hv', hv, Option.getD_some]; rfl
    · refine (step_loc h (op := .pushenvacc (some 4)) rfl).eq ?_; simp only [exec, exec.operand, at_pc, loc_one, show (4 : BitVec 32) = word (4 : Nat) from rfl, hv', hv, Option.getD_some]; rfl

/-! ### GETFIELD and SETFIELD, which have one-word forms but are not merged -/

theorem field_adds {s : St} (w : WF s) {m b : Nat} (hm : (m = 71 ∧ b = 67) ∨ (m = 77 ∧ b = 73)) (i : Nat) :
    ∃ n, Adds s ((s.emit m).emit i) n ∧
      ((((s.emit m).emit i).code s.cp = m ∧ ((s.emit m).emit i).code (s.cp + 1) = i ∧ n = 2) ∨
       (i ≤ 3 ∧ ((s.emit m).emit i).code s.cp = ((b + i : Nat) : Int) ∧ n = 1)) := by
  have d : ∀ t : St, t.op = m → t.done s.cp = t.short s.cp 0 3 b := by
    intro t h; rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [done, h]
  rw [emit1 w (by omega) (by rcases hm with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl), d _ rfl]
  have cc : (s.op2 m i).code (s.cp + 1) = i := by simp [op2]
  have cs : ∀ x, x < s.cp → (s.op2 m i).code x = s.code x := fun x hx => by simp only [op2]; rw [upd_other (by omega), upd_other (by omega)]
  by_cases h : i ≤ 3
  · have e : (s.op2 m i).short s.cp 0 3 b = s.shorter m i b := by simp only [short, cc, shorter]; rw [if_pos (by omega)]
    rw [e]
    refine ⟨1, .of w rfl w.ret (bar_lt w) ⟨by simp only [shorter]; omega, by simp only [shorter]; omega⟩ rfl (fun x hx => ?_), .inr ⟨h, ?_, rfl⟩⟩
    · simp only [shorter]; rw [upd_other (by omega)]; exact cs x hx
    · simp [shorter]
  · have e : (s.op2 m i).short s.cp 0 3 b = s.op2 m i := by simp only [short, cc]; rw [if_neg (by omega)]
    rw [e]
    exact ⟨2, .of w rfl w.ret (bar_lt w) ⟨by simp only [op2]; omega, by simp only [op2]; omega⟩ rfl cs,
      .inl ⟨by simp only [op2]; rw [upd_other (by omega)]; exact upd_same, cc, rfl⟩⟩

/-! ### Instructions with two operands -/

def St.op3 (s : St) (m : Nat) (v u : Int) : St :=
  { s with code := upd (upd (upd s.code s.cp m) (s.cp + 1) v) (s.cp + 2) u, prev := s.last, prevOp := s.op, last := some s.cp, op := m, cp := s.cp + 3, pend := 0, nth := 2 }

theorem emit2 {s : St} (w : WF s) {m : Nat} (h : Plain m) (n : nops m = 2) (v u : Int) : ((s.emit m).emit v).emit u = s.op3 m v u := by
  have e1 : s.emit m = s.op1 m := by rw [emit_op w h.2.1]; simp [finished, op1, n]
  have e2 : (s.op1 m).emit v = { s.op2 m v with pend := 1 } := by simp [emit, op1, n, finished, op2, h.sw]
  rw [e1, e2]
  have p : ({ s.op2 m v with pend := 1 } : St).pend > 0 := Nat.one_pos
  rw [emit, if_pos p]
  simp only [finished, op2, Nat.sub_self, if_true, op3, h.sw, false_and, if_false]
  rw [done_plain (.inr h)]

theorem adds2 {s : St} (w : WF s) {m : Nat} (h : Plain m) (_h87 : m ≠ 87) (n : nops m = 2) (v u : Int) :
    Adds s (((s.emit m).emit v).emit u) 3 ∧ (((s.emit m).emit v).emit u).code s.cp = m ∧ (((s.emit m).emit v).emit u).code (s.cp + 1) = v ∧
      (((s.emit m).emit v).emit u).code (s.cp + 2) = u := by
  rw [emit2 w h n]
  refine ⟨.of w rfl w.ret (bar_lt w) ⟨by simp only [op3]; have := h.1; omega, h.2.2.1⟩ rfl
    (fun x hx => by simp only [op3]; rw [upd_other (by omega), upd_other (by omega), upd_other (by omega)]), ?_, ?_, by simp [op3]⟩
  · simp only [op3]; rw [upd_other (by omega), upd_other (by omega)]; exact upd_same
  · simp only [op3]; rw [upd_other (by omega)]; exact upd_same

/-- CLOSURE n, its code address to be patched when the body `it` is compiled. -/
def St.clos (s : St) (n : Nat) (ps : List String) (b : Expr) (caps : List String) : St :=
  { ((s.emit 43).emit n).here.emit 0 with pending := ⟨((s.emit 43).emit n).cp, ps, b, caps⟩ :: ((s.emit 43).emit n).pending }

theorem clos_ok {s : St} (w : WF s) (n : Nat) (ps : List String) (b : Expr) (caps : List String) :
    let t := s.clos n ps b caps
    Ext s t ∧ t.tent = none ∧ t.cp = s.cp + 3 ∧ t.fz = s.cp + 3 ∧ (∀ x, x < s.cp → t.code x = s.code x) ∧ t.code s.cp = (43 : Nat) ∧ t.code (s.cp + 1) = n ∧
      t.pending = ⟨s.cp + 2, ps, b, caps⟩ :: s.pending := by
  intro t
  have h : Plain 43 := by simp only [Plain]; omega
  have e1 : s.emit 43 = s.op1 43 := by rw [show (43 : Int) = (43 : Nat) from rfl, emit_op w h.2.1]; simp [finished, op1, nops]
  have e2 : (s.op1 43).emit n = { s.op2 43 n with pend := 1 } := by simp [emit, op1, nops, finished, op2]
  have e3 : ({ s.op2 43 n with pend := 1 } : St).here.emit 0 = { s.op3 43 n 0 with barrier := some (s.cp + 2) } := by
    have p : ({ s.op2 43 n with pend := 1 } : St).here.pend > 0 := Nat.one_pos
    rw [emit, if_pos p]
    simp only [finished, here, op2, Nat.sub_self, if_true, op3, show ¬ ((43 : Nat) = 87 ∧ (1 : Nat) = 0) by omega, if_false]
    rw [done_plain (.inr h)]
  have et : t = { ({ s.op3 43 n 0 with barrier := some (s.cp + 2) } : St) with pending := ⟨s.cp + 2, ps, b, caps⟩ :: s.pending } := by
    show St.clos s n ps b caps = _
    unfold St.clos; rw [e1, e2, e3]; rfl
  rw [et]
  have l := w.le
  have tn : ({ ({ s.op3 43 n 0 with barrier := some (s.cp + 2) } : St) with pending := ⟨s.cp + 2, ps, b, caps⟩ :: s.pending } : St).tent = none := by
    simp [St.tent, op3]
  have f : ({ ({ s.op3 43 n 0 with barrier := some (s.cp + 2) } : St) with pending := ⟨s.cp + 2, ps, b, caps⟩ :: s.pending } : St).fz = s.cp + 3 := by
    rw [St.fz, tn]; rfl
  have sm : ∀ x, x < s.cp → (s.op3 43 n 0).code x = s.code x := fun x hx => by
    simp only [op3]; rw [upd_other (by omega), upd_other (by omega), upd_other (by omega)]
  refine ⟨⟨⟨rfl, w.ret, fun b hb => ?_, fun _ h => by simp [op3] at h, fun _ h => by simp [op3] at h, fun it hi => ?_, List.nodup_cons.2 ⟨fun h => ?_, w.uniq⟩⟩, by rw [f]; omega, fun x hx => sm x (by omega),
    ⟨[⟨s.cp + 2, ps, b, caps⟩], rfl, fun it hi => ?_⟩⟩, tn, rfl, f, sm, ?_, ?_, rfl⟩
  · simp only [Option.some.injEq] at hb; simp only [op3]; omega
  · rw [f]
    rcases List.mem_cons.mp hi with rfl | hi
    · show s.cp + 2 < s.cp + 3; omega
    · have := w.holes it hi; omega
  · obtain ⟨it, hi, e⟩ := List.mem_map.1 h
    have := w.holes it hi; have e : it.pos = s.cp + 2 := e; omega
  · rw [f, List.mem_singleton.mp hi]; exact ⟨by show s.fz ≤ s.cp + 2; omega, by show s.cp + 2 < s.cp + 3; omega⟩
  · simp only [op3]; rw [upd_other (by omega), upd_other (by omega)]; exact upd_same
  · simp only [op3]; rw [upd_other (by omega)]; exact upd_same

/-! ### SWITCH -/

theorem zeros_ok : ∀ (k : Nat) (u : St), u.pend = k → u.op = 87 → u.nth ≠ 0 → let v := zeros k u
    v.pend = 0 ∧ v.op = 87 ∧ v.cp = u.cp + k ∧ v.retAdd = u.retAdd ∧ v.barrier = u.barrier ∧ v.pending = u.pending ∧ ∀ w, w < u.cp → v.code w = u.code w
  | 0, u, h, o, _ => ⟨h, o, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
  | k + 1, u, h, o, n => by
    have dn : ∀ (t : St) (q : Nat), t.op = 87 → t.done q = t := fun t q h => by simp [done, h]
    have fn : ∀ t : St, t.op = 87 → t.finished = t := fun t h => by unfold finished; repeat' split
                                                                    all_goals first | rfl | exact dn _ _ h
    have e : u.emit 0 = { u with code := upd u.code u.cp 0, cp := u.cp + 1, nth := u.nth + 1, pend := k } := by
      rw [emit, if_pos (by omega)]
      simp only [o, n, and_false, if_false, h, Nat.add_sub_cancel]
      exact fn _ rfl
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := zeros_ok k (u.emit 0) (by rw [e]) (by rw [e]; exact o) (by rw [e]; exact Nat.succ_ne_zero _)
    refine ⟨h1, h2, h3.trans (by rw [e]; simp only []; omega), h4.trans (by rw [e]), h5.trans (by rw [e]), h6.trans (by rw [e]), fun w hw => ?_⟩
    have := h7 w (by rw [e]; simp only []; omega)
    rw [show zeros (k + 1) u = zeros k (u.emit 0) from rfl, this, e]; exact upd_other (by omega)

/-- SWITCH and its table. -/
theorem switch_ok {s : St} (w : WF s) (c b : Nat) (hc : c < 65536) :
    Adds s (switch c b s) (2 + (c + b)) ∧ (switch c b s).code s.cp = (87 : Nat) ∧ (switch c b s).code (s.cp + 1) = (c + b * 65536 : Nat) ∧ (switch c b s).pending = s.pending := by
  have e1 : s.emit 87 = s.op1 87 := by rw [show (87 : Int) = (87 : Nat) from rfl, emit_op w (by omega)]; simp [finished, op1, nops]
  have hp : (c + b * 65536) % 65536 + (c + b * 65536) / 65536 = c + b := by omega
  have e2 : (s.op1 87).emit (c + b * 65536 : Nat) = { s.op2 87 (c + b * 65536 : Nat) with pend := c + b } := by
    have p : (s.op1 87).pend > 0 := by simp [op1, nops]
    rw [emit, if_pos p]
    simp only [op1, true_and, if_true, Int.toNat_natCast, hp, finished, op2]
    split
    · simp [done]
    · rfl
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := zeros_ok (c + b) ({ s.op2 87 (c + b * 65536 : Nat) with pend := c + b } : St).here rfl rfl (Nat.one_ne_zero)
  have eq : switch c b s = zeros (c + b) ({ s.op2 87 (c + b * 65536 : Nat) with pend := c + b } : St).here := by unfold switch; rw [e1, e2]
  rw [← eq] at h1 h2 h3 h4 h5 h6 h7
  have cp : ({ s.op2 87 (c + b * 65536 : Nat) with pend := c + b } : St).here.cp = s.cp + 2 := rfl
  rw [cp] at h3 h7
  have k : ∀ w, w < s.cp + 2 → (switch c b s).code w = (s.op2 87 (c + b * 65536 : Nat)).code w := fun w hw => h7 w hw
  refine ⟨.of w h1 (h4.trans w.ret) (fun b hb => ?_) (by omega) (by omega) (fun x hx => ?_) h6, ?_, ?_, h6⟩
  · rw [h5] at hb; simp only [here, op2, Option.some.injEq] at hb; omega
  · rw [k x (by omega)]; simp only [op2]; rw [upd_other (by omega), upd_other (by omega)]
  · rw [k _ (by omega)]; simp only [op2]; rw [upd_other (by omega)]; exact upd_same
  · rw [k _ (by omega)]; simp only [op2, upd_same]

end Ml
