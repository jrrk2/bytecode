import Compiler.Heap
/- The surroundings of an expression: its locals and captured variables, what must survive it, and how it may end. -/
namespace Ml
open Vm St
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option autoImplicit false

def slot (a : Nat) : BitVec 15 := BitVec.ofNat 15 a
theorem slot_nat {a : Nat} (h : a < 2 ^ 15) : (slot a).toNat = a := by simp only [slot, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h
theorem slot_of (a : BitVec 15) : slot a.toNat = a := BitVec.eq_of_toNat_eq (slot_nat a.isLt)
theorem slot_sp (a : BitVec 15) (i : Nat) : slot (a.toNat + i) = a + BitVec.ofNat 15 i := by simp [slot, BitVec.ofNat_add]

variable {F : Mem} {σ τ υ σ0 : Spec} {W W' W'' W0 : World} {μ μ' : Store} {n k q : Nat} {env cap : List String} {ρ : Locals} {S : String → Prop}

/-- From `σ` to `τ` nothing that belongs to the surroundings has changed, except that a collection may have moved it; and `n` words
have been pushed. -/
structure Kept (n : Nat) (W : World) (σ : Spec) (W' : World) (τ : Spec) : Prop where
  sp : τ.sp.toNat + n = σ.sp.toNat
  extra : τ.extra = σ.extra
  env : Carry W σ.env W' τ.env
  stack : ∀ i, σ.sp.toNat ≤ i → i < 2 ^ 15 - 1 → Carry W (σ.stack (slot i)) W' (τ.stack (slot i))
  trap : τ.trap = σ.trap

theorem Kept.refl (W : World) (σ : Spec) : Kept 0 W σ W σ := ⟨rfl, rfl, .refl _ _, fun _ _ _ => .refl _ _, rfl⟩
theorem Kept.trans {m : Nat} (h : Kept n W σ W' τ) (g : Kept m W' τ W'' υ) : Kept (n + m) W σ W'' υ :=
  ⟨by have := h.sp; have := g.sp; omega, g.extra.trans h.extra, h.env.trans g.env,
    fun i h1 h2 => (h.stack i h1 h2).trans (g.stack i (by have := h.sp; omega) h2), g.trap.trans h.trap⟩
/-- `n` words taken off again (and the accumulator set). -/
theorem Kept.pop {m : Nat} (h : Kept (m + n) W σ W' τ) {υ : Spec} (s : υ.sp.toNat = τ.sp.toNat + n) (e : υ.extra = τ.extra) (v : υ.env = τ.env) (st : υ.stack = τ.stack) (t : υ.trap = τ.trap := by rfl) :
    Kept m W σ W' υ := ⟨by have := h.sp; omega, e.trans h.extra, by rw [v]; exact h.env, fun i h1 h2 => by rw [st]; exact h.stack i h1 h2, t.trans h.trap⟩
theorem Kept.same (h : Kept n W σ W' τ) {υ : Spec} (s : υ.sp = τ.sp) (e : υ.extra = τ.extra) (v : υ.env = τ.env) (st : υ.stack = τ.stack) (t : υ.trap = τ.trap := by rfl) : Kept n W σ W' υ :=
  h.pop (n := 0) (by rw [s, Nat.add_zero]) e v st t
theorem Kept.world (h : Kept n W σ W' τ) (c : ∀ x, Carry W' x W'' x) : Kept n W σ W'' τ :=
  ⟨h.sp, h.extra, h.env.trans (c _), fun i h1 h2 => (h.stack i h1 h2).trans (c _), h.trap⟩

theorem push_top : σ.push.stack (slot σ.push.sp.toNat) = σ.accu := by rw [slot_of]; simp [Spec.push]
theorem push_old (p : 0 < σ.sp.toNat) {i : Nat} (h : σ.sp.toNat ≤ i) (h' : i < 2 ^ 15) : σ.push.stack (slot i) = σ.stack (slot i) := by
  simp only [Spec.push]; rw [if_neg]; intro e
  have := congrArg BitVec.toNat e; rw [slot_nat h', sub_one' p] at this; omega
theorem Kept.push (p : 0 < σ.sp.toNat) : Kept 1 W σ W σ.push :=
  ⟨by show (σ.sp - 1).toNat + 1 = _; rw [sub_one' p]; omega, rfl, .refl _ _, fun i h h' => by rw [push_old p h (by omega)]; exact .refl _ _, rfl⟩

/-! ### Names -/

theorem idx_lt : ∀ {env : List String} {x : String} {i : Nat}, stackIdx env x = some i → i < env.length
  | [], _, _, h => by cases h
  | n :: r, x, i, h => by
    simp only [stackIdx] at h; split at h
    · cases h; simp
    · obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.mp h; have := idx_lt hj; simp; omega
theorem idx_get : ∀ {env : List String} {x : String} {i : Nat}, stackIdx env x = some i → env[i]? = some x
  | [], _, _, h => by cases h
  | n :: r, x, i, h => by
    simp only [stackIdx] at h; split at h
    · next e => cases h; simp [e]
    · obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.mp h; simpa using idx_get hj
theorem idx_none : ∀ {env : List String} {x : String}, stackIdx env x = none ↔ x ∉ env
  | [], _ => by simp [stackIdx]
  | n :: r, x => by
    simp only [stackIdx]; split
    · next e => simp [e]
    · next e => simp only [Option.map_eq_none_iff, idx_none, List.mem_cons, not_or]; exact ⟨fun h => ⟨fun e' => e e'.symm, h⟩, fun h => h.2⟩
theorem idx_pad {x : String} (hx : x ≠ "") : ∀ n : Nat, stackIdx (List.replicate n "" ++ env) x = (stackIdx env x).map (· + n)
  | 0 => by simp
  | n + 1 => by
    simp only [List.replicate_succ, List.cons_append, stackIdx, if_neg (fun h : "" = x => hx h.symm), idx_pad hx n, Option.map_map]
    rfl

/-- The locals and what is captured are where the compiler thinks, for the names that matter (`S`). -/
structure EnvOk (W : World) (σ : Spec) (env cap : List String) (ρ : Locals) (S : String → Prop) : Prop where
  len : σ.sp.toNat + env.length < 2 ^ 15
  loc : ∀ x i, S x → x ≠ "" → stackIdx env x = some i → ∃ v, ρ.lookup x = some v ∧ VR W v (σ.stack (slot (σ.sp.toNat + i)))
  capt : ∀ x, S x → x ≠ "" → x ∉ env → x ∈ cap → ∃ c q a v, σ.env = .block a ∧ W.obj a = some (.clo c q cap none) ∧ ρ.lookup x = some v ∧ c.outer.lookup x = some v
  out : ∀ x, S x → x ≠ "" → x ∉ env → x ∉ cap → ρ.lookup x = none

theorem EnvOk.sub {S' : String → Prop} (h : EnvOk W σ env cap ρ S) (g : ∀ x, S' x → S x) : EnvOk W σ env cap ρ S' :=
  ⟨h.len, fun x i s => h.loc x i (g x s), fun x s => h.capt x (g x s), fun x s => h.out x (g x s)⟩
theorem EnvOk.kept (h : EnvOk W σ env cap ρ S) (kp : Kept n W σ W' τ) : EnvOk W' τ (List.replicate n "" ++ env) cap ρ S := by
  have hl := h.len; have hs := kp.sp
  have nm : ∀ x, x ≠ "" → (x ∉ List.replicate n "" ++ env ↔ x ∉ env) := fun x hx => by
    simp only [List.mem_append, List.mem_replicate, not_or]; exact ⟨fun h => h.2, fun h => ⟨fun e => hx e.2, h⟩⟩
  refine ⟨by simp; omega, fun x i s hx e => ?_, fun x s hx e hc => ?_, fun x s hx e hc => h.out x s hx ((nm x hx).1 e) hc⟩
  · rw [idx_pad hx] at e
    obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.mp e
    obtain ⟨v, h1, h2⟩ := h.loc x j s hx hj
    have := idx_lt hj
    refine ⟨v, h1, ?_⟩
    rw [show τ.sp.toNat + (j + n) = σ.sp.toNat + j by omega]
    exact h2.carry (kp.stack _ (by omega) (by omega))
  · obtain ⟨c, q, a, v, h1, h2, h3⟩ := h.capt x s hx ((nm x hx).1 e) hc
    have := kp.env; rw [h1] at this
    obtain ⟨a', e', h2'⟩ := this _ h2
    exact ⟨c, q, a', v, e', h2', h3⟩
/-- The word on top of the stack gets a name. -/
theorem EnvOk.name (h : EnvOk W σ ("" :: env) cap ρ S) (x : String) {v : Val} (hv : VR W v (σ.stack (slot σ.sp.toNat))) :
    EnvOk W σ (x :: env) cap ((x, v) :: ρ) (fun y => S y ∨ y = x) := by
  have look : ∀ y, y ≠ x → ((x, v) :: ρ).lookup y = ρ.lookup y := fun y hy => by
    have : (y == x) = false := by simp [hy]
    simp [List.lookup, this]
  have key : ∀ y, y ≠ x → stackIdx (x :: env) y = (stackIdx env y).map (· + 1) := fun y hy => by simp only [stackIdx, if_neg (fun e : x = y => hy e.symm)]
  have key' : ∀ y, y ≠ "" → stackIdx ("" :: env) y = (stackIdx env y).map (· + 1) := fun y hy => by simp only [stackIdx, if_neg (fun e : "" = y => hy e.symm)]
  refine ⟨h.len, fun y i s hy e => ?_, fun y s hy e hc => ?_, fun y s hy e hc => ?_⟩
  · by_cases c : y = x
    · subst c; simp only [stackIdx, if_true, Option.some.injEq] at e; subst e
      exact ⟨v, by simp [List.lookup], hv⟩
    · rw [look y c]; rw [key y c, ← key' y hy] at e; exact h.loc y i (s.resolve_right c) hy e
  · have c : y ≠ x := fun c => e (by simp [c])
    rw [look y c]; exact h.capt y (s.resolve_right c) hy (by simp only [List.mem_cons, not_or] at e ⊢; exact ⟨hy, e.2⟩) hc
  · have c : y ≠ x := fun c => e (by simp [c])
    rw [look y c]; exact h.out y (s.resolve_right c) hy (by simp only [List.mem_cons, not_or] at e ⊢; exact ⟨hy, e.2⟩) hc

/-! ### Calls -/

/-- A return frame at stack address `fr`. -/
structure Frame (σ : Spec) (fr : Nat) (p : BitVec 24) (en : Value) (x : BitVec 31) : Prop where
  code : σ.stack (slot fr) = .code p
  env : σ.stack (slot (fr + 1)) = en
  extra : σ.stack (slot (fr + 2)) = .int x ∧ x.toNat < 256
  room : fr + 3 ≤ 2 ^ 15 - 1

/-- The stack from address `a` up is as it was in `σ0`. -/
def Below (W0 : World) (σ0 : Spec) (a : Nat) (W : World) (σ : Spec) : Prop := ∀ i, a ≤ i → i < 2 ^ 15 - 1 → Carry W0 (σ0.stack (slot i)) W (σ.stack (slot i))
theorem Below.trans {a : Nat} (h : Below W0 σ0 a W σ) (g : Kept n W σ W' τ) (l : σ.sp.toNat ≤ a) : Below W0 σ0 a W' τ :=
  fun i h1 h2 => (h i h1 h2).trans (g.stack i (by omega) h2)
theorem Below.mono {a b : Nat} (h : Below W0 σ0 a W σ) (l : a ≤ b) : Below W0 σ0 b W σ := fun i h1 h2 => h i (by omega) h2

/-- The values `vs` on the stack, from address `a` up. -/
def Slots (W : World) (σ : Spec) (a : Nat) (vs : List Val) : Prop := ∀ i v, vs[i]? = some v → VR W v (σ.stack (slot (a + i)))
theorem Slots.kept {a : Nat} {vs : List Val} (h : Slots W σ a vs) (g : Kept n W σ W' τ) (l : σ.sp.toNat ≤ a) (m : a + vs.length ≤ 2 ^ 15 - 1) : Slots W' τ a vs :=
  fun i v hv => (h i v hv).carry (g.stack _ (by omega) (by have := (List.getElem?_eq_some_iff.mp hv).1; omega))

def Fn.with (c : Fn) (had : List Val) : Val := if had = [] then c.val else c.part had
/-- Neither a function nor one that waits for arguments. -/
def NotFn : Val → Prop
  | .clo .. | .pap .. => False
  | _ => True

/-- The machine has jumped into function `v`, with `args` on the stack from address `q` up.  If `v` waits for arguments, those it has may
already have been put in front of `args`. -/
inductive Enters (W : World) (v : Val) (args : List Val) (q : Nat) (y : Spec) : Prop
  | direct (c : Fn) (had : List Val) (k : Nat) (caps : List String) (a : BitVec 18) (e : v = c.with had) (en : y.env = .block a) (o : W.obj a = some (.clo c k caps none))
      (pc : y.pc = loc k) (sp : y.sp.toNat + had.length = q) (ex : y.extra.toNat + 1 = had.length + args.length) (hd : had.length < c.ps.length ∨ had = [])
      (s : Slots W y y.sp.toNat (had ++ args))
  | waits (c : Fn) (had : List Val) (k : Nat) (caps : List String) (a : BitVec 18) (e : v = c.part had) (en : y.env = .block a) (o : W.obj a = some (.pap c had k caps))
      (pc : y.pc = loc (k - 1)) (sp : y.sp.toNat = q) (ex : y.extra.toNat + 1 = args.length) (s : Slots W y q args)

/-- How a piece of code ends, if it does: with a value, or by raising an exception. -/
inductive Ans
  | ret (v : Val)
  | exn (v : Val)

/-- The next instruction raises exception `v`: the stack goes back to the innermost handler, if there is one (`Spec.raise`).  That is the one there
was in `σ`, and it finds the stack, from its frame up, as it was then (of what is above `lo`). -/
def Raised (F : Mem) (W : World) (σ : Spec) (lo : Nat) (v : Val) (μ : Store) (y : Spec) : Prop :=
  ∃ W' z, Step F y (Spec.raise z) ∧ Room y ∧ VR W' v z.accu ∧ Ok F W' μ z ∧ z.trap = σ.trap ∧ z.sp.toNat ≤ lo ∧
    ∀ i, lo ≤ i → σ.trap.toNat ≤ i → i < 2 ^ 15 - 1 → Carry W (σ.stack (slot i)) W' (z.stack (slot i))
theorem Raised.base {lo lo' : Nat} {v : Val} {y : Spec} (h : Raised F W' τ lo v μ y) (t : τ.trap = σ.trap) (l : lo ≤ lo')
    (s : ∀ i, lo' ≤ i → i < 2 ^ 15 - 1 → Carry W (σ.stack (slot i)) W' (τ.stack (slot i))) : Raised F W σ lo' v μ y := by
  obtain ⟨W1, z, h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨W1, z, h1, h2, h3, h4, h5.trans t, by omega, fun i a b c => (s i a c).trans (h7 i (by omega) (by rw [t]; exact b) c)⟩
theorem Raised.kept {v : Val} {y : Spec} (h : Raised F W' τ τ.sp.toNat v μ y) (kp : Kept n W σ W' τ) : Raised F W σ σ.sp.toNat v μ y :=
  h.base kp.trap (by have := kp.sp; omega) kp.stack
/-- It is raised here and now. -/
theorem Raised.now {v : Val} {y z : Spec} (kp : Kept n W σ W' τ) (st : Step F y (Spec.raise z)) (rm : Room y) (r : VR W' v z.accu) (O : Ok F W' μ z)
    (t : z.trap = τ.trap) (sp : z.sp.toNat ≤ σ.sp.toNat) (s : z.stack = τ.stack) : Raised F W σ σ.sp.toNat v μ y :=
  ⟨W', z, st, rm, r, O, t.trans kp.trap, sp, fun i a _ c => by rw [s]; exact kp.stack i a c⟩

/-- `v` has been returned to whoever called: to the frame just after `bs`, if no arguments are left; else it is entered with them. -/
def Post (F : Mem) (W0 : World) (σ0 : Spec) (q : Nat) (bs : List Val) (a : Ans) (μ : Store) (y : Spec) : Prop :=
  match a with
  | .exn v => Raised F W0 σ0 (q + bs.length) v μ y
  | .ret v => if bs = [] then ∃ W' p en x, Ok F W' μ y ∧ VR W' v y.accu ∧ Frame σ0 q p en x ∧ y.pc = p ∧ Carry W0 en W' y.env ∧ y.extra = x.setWidth 8 ∧
      y.sp.toNat = q + 3 ∧ Below W0 σ0 (q + 3) W' y ∧ y.trap = σ0.trap
  else NotFn v ∨ ∃ W', Ok F W' μ y ∧ Enters W' v bs q y ∧ Below W0 σ0 (q + bs.length) W' y ∧ y.trap = σ0.trap

theorem Post.ret {bs : List Val} {v : Val} {y : Spec} : Post F W0 σ0 q bs (.ret v) μ y = (
  if bs = [] then ∃ W' p en x, Ok F W' μ y ∧ VR W' v y.accu ∧ Frame σ0 q p en x ∧ y.pc = p ∧ Carry W0 en W' y.env ∧ y.extra = x.setWidth 8 ∧
      y.sp.toNat = q + 3 ∧ Below W0 σ0 (q + 3) W' y ∧ y.trap = σ0.trap
  else NotFn v ∨ ∃ W', Ok F W' μ y ∧ Enters W' v bs q y ∧ Below W0 σ0 (q + bs.length) W' y ∧ y.trap = σ0.trap) := rfl

/-- Inside a function's body: `q` is where its frame of locals ends; there are the arguments `bs` left over, and then the return frame. -/
structure Tail (W0 : World) (σ0 : Spec) (q : Nat) (bs : List Val) (env : List String) (W : World) (σ : Spec) : Prop where
  sp : σ.sp.toNat + env.length = q
  extra : σ.extra.toNat = bs.length
  args : Slots W σ q bs
  below : Below W0 σ0 (q + bs.length) W σ
  frame : ∃ p en x, Frame σ0 (q + bs.length) p en x
  trap : σ.trap = σ0.trap
theorem Tail.kept {bs : List Val} (h : Tail W0 σ0 q bs env W σ) (g : Kept n W σ W' τ) : Tail W0 σ0 q bs (List.replicate n "" ++ env) W' τ := by
  have h1 := h.sp; have h2 := g.sp
  obtain ⟨p, en, x, fr⟩ := h.frame
  exact ⟨by simp; omega, by rw [g.extra]; exact h.extra, h.args.kept g (by omega) (by have := fr.room; omega), h.below.trans g (by omega), ⟨p, en, x, fr⟩, g.trap.trans h.trap⟩
theorem Tail.names {bs : List Val} {env' : List String} (h : Tail W0 σ0 q bs env W σ) (l : env'.length = env.length) : Tail W0 σ0 q bs env' W σ :=
  ⟨by rw [l]; exact h.sp, h.extra, h.args, h.below, h.frame, h.trap⟩

/-- What the body raises, the call raises. -/
theorem Tail.raised {bs : List Val} {v : Val} {y : Spec} (T : Tail W0 σ0 q bs env W σ) (h : Raised F W σ σ.sp.toNat v μ y) : Post F W0 σ0 q bs (.exn v) μ y :=
  Raised.base h T.trap (by have := T.sp; omega) T.below

/-! ### How an evaluation may end -/

/-- What is left to show, when what is being run means `r`: for a value, that `P` is reached from any state `Q` describes (at step `k` or
later); and so on.  Nothing is claimed for a program that means nothing. -/
def Ends (F : Mem) (P : Nat → Spec → Prop) (N : Nat) (Q : Ans → Store → Spec → Prop) (k : Nat) : Res → Prop
  | .val v μ => ∀ j y, k ≤ j → Q (.ret v) μ y → Must F P j y
  | .raised v μ => ∀ j y, k ≤ j → Q (.exn v) μ y → Must F P j y
  | .timeout => ∀ j y, k + N ≤ j → Must F P j y
  | .wrong => False

/-- The code for the expression has run to its end: the value is in the accumulator.  Or an exception is raised. -/
def Norm (F : Mem) (n : Nat) (t : St) (W : World) (σ : Spec) (a : Ans) (μ : Store) (y : Spec) : Prop :=
  match a with
  | .ret v => ∃ W' τ, At t y τ ∧ VR W' v τ.accu ∧ Kept n W σ W' τ ∧ Ok F W' μ τ
  | .exn v => Raised F W σ σ.sp.toNat v μ y
/-- In tail position (`tl`) it may instead have returned from the function already. -/
def Fin (F : Mem) (tl : Bool) (K : Ans → Store → Spec → Prop) (t : St) (W : World) (σ : Spec) (a : Ans) (μ : Store) (y : Spec) : Prop :=
  Norm F 0 t W σ a μ y ∨ (tl = true ∧ K a μ y)

/-- An exception that part of an expression raises, the expression raises. -/
theorem Fin.up {tl tl' : Bool} {K : Ans → Store → Spec → Prop} {s t : St} (kp : Kept n W σ W' τ) (l : tl' = true → tl = true := by first | exact id | nofun) :
    ∀ v μ y, Fin F tl' K s W' τ (.exn v) μ y → Fin F tl K t W σ (.exn v) μ y
  | _, _, _, .inl h => .inl (Raised.kept h kp)
  | _, _, _, .inr h => .inr ⟨l h.1, h.2⟩
theorem Norm.up {tl : Bool} {K : Ans → Store → Spec → Prop} {m : Nat} {s t : St} (kp : Kept n W σ W' τ) :
    ∀ v μ y, Norm F m s W' τ (.exn v) μ y → Fin F tl K t W σ (.exn v) μ y := fun _ _ _ h => .inl (Raised.kept h kp)

/-- `Q` allows for the exceptions raised in the course of what began at `σ`. -/
def Passes (F : Mem) (W : World) (σ : Spec) (Q : Ans → Store → Spec → Prop) : Prop :=
  ∀ n W' τ, Kept n W σ W' τ → ∀ v μ y, Raised F W' τ τ.sp.toNat v μ y → Q (.exn v) μ y
theorem Passes.kept {Q : Ans → Store → Spec → Prop} (h : Passes F W σ Q) (kp : Kept n W σ W' τ) : Passes F W' τ Q := fun _ _ _ g => h _ _ _ (kp.trans g)
theorem Passes.fin {Q : Ans → Store → Spec → Prop} {K : Ans → Store → Spec → Prop} {s : St} (h : Passes F W σ Q) (kp : Kept n W σ W' τ) :
    ∀ v μ y, Fin F false K s W' τ (.exn v) μ y → Q (.exn v) μ y
  | _, _, _, .inl g => h _ _ _ kp _ _ _ g
  | _, _, _, .inr g => nomatch g.1
theorem Fin.passes {tl : Bool} {K : Ans → Store → Spec → Prop} {t : St} : Passes F W σ (Fin F tl K t W σ) := fun _ _ _ kp _ _ _ h => .inl (Raised.kept h kp)
theorem Norm.passes {m : Nat} {t : St} : Passes F W σ (Norm F m t W σ) := fun _ _ _ kp _ _ _ h => Raised.kept h kp

/-- Finds what an exception needs to be passed on. -/
macro "pass" : tactic => `(tactic| first
  | exact fun _ _ _ h => h
  | exact Fin.up (.refl _ _)
  | exact Norm.up (.refl _ _)
  | exact Fin.up (by assumption)
  | exact Norm.up (by assumption))

variable {P : Nat → Spec → Prop} {N : Nat} {Q Q' : Ans → Store → Spec → Prop} {r : Res}

theorem Ends.mono {k' N' : Nat} (h : Ends F P N Q k r) (l : k ≤ k') (l' : k + N ≤ k' + N') : Ends F P N' Q k' r := by
  cases r with
  | val v μ => exact fun j y hj hq => h j y (by omega) hq
  | raised v μ => exact fun j y hj hq => h j y (by omega) hq
  | timeout => exact fun j y hj => h j y (by omega)
  | wrong => exact h
theorem Ends.later {k' : Nat} (h : Ends F P N Q k r) (l : k ≤ k') : Ends F P N Q k' r := h.mono l (by omega)
theorem Ends.bind {f : Val → Store → Res} (h : Ends F P N Q k (r.bind f))
    (g : ∀ v μ j y, k ≤ j → Q' (.ret v) μ y → Ends F P N Q j (f v μ) → Must F P j y) (e : ∀ v μ y, Q' (.exn v) μ y → Q (.exn v) μ y := by pass) : Ends F P N Q' k r := by
  cases r with
  | val v μ => exact fun j y hj hq => g v μ j y hj hq (h.later hj)
  | raised v μ => exact fun j y hj hq => h j y hj (e v μ y hq)
  | timeout => exact h
  | wrong => exact h
theorem Ends.imp (h : Ends F P N Q k r) (g : ∀ a μ y, Q' a μ y → Q a μ y) : Ends F P N Q' k r := by
  cases r with
  | val v μ => exact fun j y hj hq => h j y hj (g _ μ y hq)
  | raised v μ => exact fun j y hj hq => h j y hj (g _ μ y hq)
  | timeout => exact h
  | wrong => exact h

def TailOk (F : Mem) (tl : Bool) (K : Ans → Store → Spec → Prop) (env : List String) (W : World) (σ : Spec) : Prop :=
  tl = true → ∃ W0 σ0 q bs, K = Post F W0 σ0 q bs ∧ Tail W0 σ0 q bs env W σ
theorem TailOk.kept {tl : Bool} {K : Ans → Store → Spec → Prop} (h : TailOk F tl K env W σ) (g : Kept n W σ W' τ) :
    TailOk F tl K (List.replicate n "" ++ env) W' τ := fun t => by obtain ⟨W0, σ0, q, bs, e, h⟩ := h t; exact ⟨W0, σ0, q, bs, e, h.kept g⟩
theorem TailOk.names {tl : Bool} {K : Ans → Store → Spec → Prop} {env' : List String} (h : TailOk F tl K env W σ) (l : env'.length = env.length) :
    TailOk F tl K env' W σ := fun t => by obtain ⟨W0, σ0, q, bs, e, h⟩ := h t; exact ⟨W0, σ0, q, bs, e, h.names l⟩
theorem TailOk.no {K : Ans → Store → Spec → Prop} : TailOk F false K env W σ := fun h => by cases h

/-- Applying functions is right, for calls of what `ap` can do. -/
def ApOk (F : Mem) (ap : Val → List Val → Store → Res) (M : Nat) : Prop :=
  ∀ (v : Val) (args bs : List Val) (y : Spec) (q : Nat) (W : World) (μ : Store) (W0 : World) (σ0 : Spec) (P : Nat → Spec → Prop) (k : Nat), args ≠ [] →
    NotFn v ∨ (Enters W v (args ++ bs) q y ∧ Ok F W μ y ∧ Below W0 σ0 (q + args.length + bs.length) W y ∧ (∃ p en x, Frame σ0 (q + args.length + bs.length) p en x) ∧ y.trap = σ0.trap) →
    Ends F P M (Post F W0 σ0 (q + args.length) bs) k (ap v args μ) → Must F P k y

/-- The operands still to be patched, and the bodies they are for, are right in the final code. -/
def Items (F : Mem) (Γ : Ctx) (t : St) (a : Nat) : Prop :=
  ∀ it, it ∈ t.pending → a ≤ it.pos → ∃ q : Nat, F.get it.pos = some (word ((q : Int) - it.pos)) ∧ FnCode F Γ it.ps it.body it.caps q

/-- The code generator is right about `e`. -/
def Correct (F : Mem) (ap : Val → List Val → Store → Res) (N : Nat) (e : Expr) : Prop :=
  ∀ (Γ : Ctx) (cap : List String) (tl : Bool) (env : List String) (s t : St), comp Γ cap tl env e s = some t → WF s → AgreeH F t s.fz t.fz → Items F Γ t s.fz →
  ∀ (W : World) (x σ : Spec) (ρ : Locals) (μ : Store) (k : Nat) (P : Nat → Spec → Prop) (K : Ans → Store → Spec → Prop),
    At s x σ → Ok F W μ σ → EnvOk W σ env cap ρ (Uses e) → TailOk F tl K env W σ →
    Ends F P N (Fin F tl K t W σ) k (evalE ap N Γ e ρ μ) → Must F P k x

/-! ### Agreement with the final code -/

theorem AgreeH.left {t u : St} {a : Nat} (h : AgreeH F u a u.fz) (e : Ext t u) : AgreeH F t a t.fz := by
  intro w h1 h2 hw
  obtain ⟨l, e1, e2⟩ := e.new
  rw [h w h1 (Nat.lt_of_lt_of_le h2 e.le) (fun it hi => ?_), e.same w h2]
  rw [e1] at hi
  rcases List.mem_append.mp hi with hi | hi
  · have := e2 it hi; omega
  · exact hw it hi
theorem AgreeH.right {u : St} {a a' b : Nat} (h : AgreeH F u a b) (l : a ≤ a') : AgreeH F u a' b := fun w h1 => h w (Nat.le_trans l h1)
theorem AgreeH.words {u : St} {a b : Nat} (h : AgreeH F u a b) (g : ∀ it, it ∈ u.pending → it.pos < a) : Agree F u a b :=
  fun w h1 h2 => h w h1 h2 fun it hi => by have := g it hi; omega
/-- Straight-line code from `s` to `t` adds no operands to patch. -/
theorem AgreeH.line {s t : St} (h : AgreeH F t s.fz t.fz) (w : WF s) (e : t.pending = s.pending) : Agree F t s.fz t.fz :=
  h.words fun it hi => w.holes it (e ▸ hi)
theorem Items.left {Γ : Ctx} {t u : St} {a : Nat} (h : Items F Γ u a) (e : Ext t u) : Items F Γ t a := fun it hi => by
  obtain ⟨l, e1, _⟩ := e.new; exact h it (by rw [e1]; exact List.mem_append_right _ hi)
theorem Items.right {Γ : Ctx} {u : St} {a a' : Nat} (h : Items F Γ u a) (l : a ≤ a') : Items F Γ u a' := fun it hi hp => h it hi (Nat.le_trans l hp)

end Ml
