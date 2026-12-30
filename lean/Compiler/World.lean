import Compiler.EmitOk
import Compiler.Strings
import VmProof.Resume
/-
How the values of the language are held in the machine's heap, and why a garbage collection does not disturb them.

A `World` says what the blocks of the heap stand for.  It only speaks of blocks, never of addresses that a program
could see, so when a collection moves the blocks there is a new world in which everything still reachable stands for
what it did (`moved_ok`).
-/
namespace Ml
open Vm
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option autoImplicit false

/-! ### Compiled functions -/

/-- F holds what `s` holds from `a` up to `b`, but for operands still to be patched. -/
def AgreeH (F : Mem) (s : St) (a b : Nat) : Prop := ∀ w, a ≤ w → w < b → (∀ it, it ∈ s.pending → it.pos ≠ w) → F.get w = some (word (s.code w))

/-- At `q` the program has the code of a function that takes `ps`, computes `b` and has captured `caps`: RESTART just
before it and GRAB first, if it takes several arguments; the body, in tail position; RETURN.  And so on for the
functions made inside it. -/
inductive FnCode (F : Mem) : Ctx → List String → Expr → List String → Nat → Prop
  | mk {Γ : Ctx} {ps : List String} {b : Expr} {caps : List String} {q : Nat} (s t : St) (Q : Item → Nat) :
      WF s → s.tent = none →
      (ps.length > 1 → 1 ≤ q ∧ F.get (q - 1) = some (word (41 : Nat)) ∧ F.get q = some (word (42 : Nat)) ∧ F.get (q + 1) = some (word (ps.length - 1 : Nat)) ∧ s.cp = q + 2) →
      (ps.length ≤ 1 → s.cp = q) → comp Γ caps true ps b s = some t →
      AgreeH F ((t.emit 40).emit ps.length) s.cp ((t.emit 40).emit ps.length).cp →
      (∀ it, it ∈ t.pending → s.cp ≤ it.pos → F.get it.pos = some (word ((Q it : Int) - it.pos))) →
      (∀ it, it ∈ t.pending → s.cp ≤ it.pos → FnCode F Γ it.ps it.body it.caps (Q it)) →
      FnCode F Γ ps b caps q

mutual
/-- `x` occurs free in `e`. -/
def Uses : Expr → String → Prop
  | .int _, _ | .bool _, _ => False
  | .var y, x => x = y
  | .binop _ a b, x => Uses a x ∨ Uses b x
  | .ite c a b, x => Uses c x ∨ Uses a x ∨ Uses b x
  | .letin y a b, x => Uses a x ∨ (Uses b x ∧ x ≠ y)
  | .while c b, x => Uses c x ∨ Uses b x
  | .for y lo hi _ b, x => Uses lo x ∨ Uses hi x ∨ (Uses b x ∧ x ≠ y)
  | .field a _, x => Uses a x
  | .setfield a _ v, x => Uses a x ∨ Uses v x
  | .fn ps b, x => Uses b x ∧ x ∉ ps
  | .app f args, x => Uses f x ∨ UsesArgs args x
  | .letrec bs b, x => (Uses b x ∨ UsesDefs bs x) ∧ x ∉ bs.map (·.1)
  | .tuple es, x => UsesArgs es x
  | .con _ es, x => UsesArgs es x
  | .record fs, x => UsesFields fs x
  | .update a fs, x => Uses a x ∨ UsesFields fs x
  | .match a arms, x => Uses a x ∨ UsesArms arms x
  | .exn _, _ => False
  | .raise a, x | .exnIs _ a, x | .exnArg a, x => Uses a x
  | .str _, _ => False
  | .arr es, x | .prim _ es, x => UsesArgs es x
  | .tryw a y h, x => Uses a x ∨ (Uses h x ∧ x ≠ y)
def UsesArgs : List Expr → String → Prop
  | [], _ => False
  | a :: r, x => Uses a x ∨ UsesArgs r x
def UsesDefs : List (String × List String × Expr) → String → Prop
  | [], _ => False
  | (_, ps, b) :: r, x => (Uses b x ∧ x ∉ ps) ∨ UsesDefs r x
def UsesFields : List (String × Expr) → String → Prop
  | [], _ => False
  | (_, e) :: r, x => Uses e x ∨ UsesFields r x
def UsesArms : List (Pat × Option Expr × Expr) → String → Prop
  | [], _ => False
  | (p, none, b) :: r, x => (Uses b x ∧ x ∉ p.vars []) ∨ UsesArms r x
  | (p, some g, b) :: r, x => ((Uses g x ∨ Uses b x) ∧ x ∉ p.vars []) ∨ UsesArms r x
end

/-! ### Worlds -/

/-- A function as the source has it. -/
structure Fn where
  Γ : Ctx
  ps : List String
  b : Expr
  ρ : Locals
  grp : List (String × List String × Expr)
def Fn.val (c : Fn) : Val := .clo c.Γ c.ps c.b c.ρ c.grp
def Fn.part (c : Fn) (args : List Val) : Val := .pap c.Γ c.ps c.b c.ρ c.grp args
def Fn.outer (c : Fn) : Locals := group c.Γ c.ρ c.grp ++ c.ρ

/-- What a block stands for: a record, or an array of `n` elements (`some n`); a function, with where its code is and what it captured (while the functions of a `let rec` are
still being tied together, `tie` is some number that marks them); one that has some of its arguments; or a constructor with its arguments, or a tuple.  `exn k` is one of the runtime's
blocks for the predefined exceptions, which are among the constants of the image: they do not move, and the collector leaves them alone.  `str s` is a string: among those constants, or in
the heap, where the collector moves it but does not look inside. -/
inductive Obj
  | cell (l : Nat) (n : Option Nat)
  | clo (c : Fn) (q : Nat) (caps : List String) (tie : Option Nat)
  | pap (c : Fn) (args : List Val) (q : Nat) (caps : List String)
  | data (t : Nat) (vs : List Val)
  | exn (k : Nat)
  | str (s : Bytes)
  | bytes (l n : Nat)

/-- What the store calls it, if it is there. -/
def Obj.name : Obj → Option Nat
  | .cell l _ | .bytes l _ => some l
  | _ => none

/-- Not one whose fields are values that the program put there. -/
def Obj.still : Obj → Prop
  | .exn _ | .str _ | .bytes _ _ => True
  | _ => False

structure World where
  B : List Nat
  obj : BitVec 18 → Option Obj

/-- Value `v` is held as `x`. -/
def VR (W : World) : Val → Value → Prop
  | .int n, x => x = .int n
  | .bool b, x => x = Vm.bool b
  | .ref l, x => ∃ a, x = .block a ∧ W.obj a = some (.cell l none)
  | .arr l n, x => ∃ a, x = .block a ∧ W.obj a = some (.cell l (some n))
  | .str s, x => ∃ a, x = .block a ∧ W.obj a = some (.str s)
  | .bytes l n, x => ∃ a, x = .block a ∧ W.obj a = some (.bytes l n)
  | .clo Γ ps b ρ grp, x => ∃ a q caps, x = .block a ∧ W.obj a = some (.clo ⟨Γ, ps, b, ρ, grp⟩ q caps none)
  | .pap Γ ps b ρ grp args, x => ∃ a q caps, x = .block a ∧ W.obj a = some (.pap ⟨Γ, ps, b, ρ, grp⟩ args q caps)
  | .block t vs, x => ∃ a, x = .block a ∧ W.obj a = some (.data t vs)
  | .exn k, x => ∃ a, x = .block a ∧ W.obj a = some (.exn k)

/-- `y` in `W'` is what `x` is in `W`: itself, or the same block after it has moved. -/
def Carry (W : World) (x : Value) (W' : World) (y : Value) : Prop :=
  match x with
  | .int _ | .code _ => y = x
  | .block a => ∀ o, W.obj a = some o → ∃ a', y = .block a' ∧ W'.obj a' = some o

theorem Carry.refl (W : World) (x : Value) : Carry W x W x := by
  cases x <;> first | rfl | exact fun o h => ⟨_, rfl, h⟩
theorem Carry.trans {W W' W'' : World} {x y z : Value} (h : Carry W x W' y) (g : Carry W' y W'' z) : Carry W x W'' z := by
  cases x with
  | int n => cases (show y = _ from h); exact g
  | code p => cases (show y = _ from h); exact g
  | block a => intro o ho; obtain ⟨a', rfl, h'⟩ := h o ho; exact g o h'
theorem VR.carry {W W' : World} {x y : Value} {v : Val} (h : VR W v x) (c : Carry W x W' y) : VR W' v y := by
  cases v with
  | int n => cases (show x = _ from h); exact c
  | bool b => cases (show x = _ from h); exact c
  | ref l => obtain ⟨a, rfl, h⟩ := h; obtain ⟨a', rfl, h'⟩ := c _ h; exact ⟨a', rfl, h'⟩
  | arr l n => obtain ⟨a, rfl, h⟩ := h; obtain ⟨a', rfl, h'⟩ := c _ h; exact ⟨a', rfl, h'⟩
  | str s => obtain ⟨a, rfl, h⟩ := h; obtain ⟨a', rfl, h'⟩ := c _ h; exact ⟨a', rfl, h'⟩
  | bytes l n => obtain ⟨a, rfl, h⟩ := h; obtain ⟨a', rfl, h'⟩ := c _ h; exact ⟨a', rfl, h'⟩
  | clo Γ ps b ρ grp => obtain ⟨a, q, caps, rfl, h⟩ := h; obtain ⟨a', rfl, h'⟩ := c _ h; exact ⟨a', q, caps, rfl, h'⟩
  | pap Γ ps b ρ grp args => obtain ⟨a, q, caps, rfl, h⟩ := h; obtain ⟨a', rfl, h'⟩ := c _ h; exact ⟨a', q, caps, rfl, h'⟩
  | block t vs => obtain ⟨a, rfl, h⟩ := h; obtain ⟨a', rfl, h'⟩ := c _ h; exact ⟨a', rfl, h'⟩
  | exn k => obtain ⟨a, rfl, h⟩ := h; obtain ⟨a', rfl, h'⟩ := c _ h; exact ⟨a', rfl, h'⟩

theorem cell_A (a : BitVec 18) (i : Nat) : A (a.toNat + 1 + i) = cellAt a i := by
  apply BitVec.eq_of_toNat_eq; simp [cellAt, A, BitVec.toNat_add]
theorem cell_nat {a : BitVec 18} {i : Nat} (h : a.toNat + 1 + i < 2 ^ 18) : (cellAt a i).toNat = a.toNat + 1 + i := by
  rw [← cell_A, A_toNat h]

/-! ### The halves of the heap -/

def Mem.half (F : Mem) (σ : Spec) : Half := { low := F.low, lo := σ.limit.toNat - F.semi, semi := F.semi }
def Mem.to (F : Mem) (σ : Spec) : Nat := if σ.limit.toNat = F.low + F.semi then F.low + F.semi else F.low
/-- The allocation limit is the end of one of the halves. -/
def Mem.Fit (F : Mem) (σ : Spec) : Prop := 0 < F.semi ∧ (σ.limit.toNat = F.low + F.semi ∨ σ.limit.toNat = F.low + 2 * F.semi)

variable {F : Mem} {σ τ σ' : Spec} {W W' : World} {μ : Store}

theorem fit_halves (h : F.Fit σ) : Halves (F.half σ) (F.to σ) ∧ F.low ≤ F.to σ ∧ F.low ≤ (F.half σ).lo := by
  have := F.fits; obtain ⟨h0, h⟩ := h
  unfold Mem.half Mem.to
  by_cases c : σ.limit.toNat = F.low + F.semi
  · refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [if_pos c] <;> omega
  · refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [if_neg c] <;> omega
theorem fit_other (h : F.Fit σ) (hl : σ'.limit.toNat = F.to σ + F.semi) : F.Fit σ' ∧ F.half σ' = other (F.half σ) (F.to σ) ∧ F.to σ' = (F.half σ).lo := by
  have := F.fits; obtain ⟨h0, h⟩ := h
  unfold Mem.Fit Mem.half Mem.to other at *
  by_cases c : σ.limit.toNat = F.low + F.semi
  · rw [if_pos c] at hl ⊢
    refine ⟨⟨h0, by omega⟩, ?_, ?_⟩
    · simp only [Half.mk.injEq, true_and, and_true]; omega
    · rw [if_neg (by omega)]; simp only []; omega
  · rw [if_neg c] at hl ⊢
    refine ⟨⟨h0, by omega⟩, ?_, ?_⟩
    · simp only [Half.mk.injEq, true_and, and_true]; omega
    · rw [if_pos (by omega)]; simp only []; omega

/-! ### Objects in the heap -/

/-- The block at `a`, of `n` fields, is what `o` says. -/
def ObjOk (F : Mem) (W : World) (μ : Store) (heap : BitVec 18 → Cell) (a : BitVec 18) (n : Nat) : Obj → Prop
  | .cell l k => (∀ m, k = some m → n = m) ∧ ∀ i v, μ.cells l i = some v → i < n ∧ ∃ y, heap (cellAt a i) = .val y ∧ VR W v y
  | .clo c q caps tie => n = 2 + caps.length ∧ heap (cellAt a 0) = .val (.code (loc q)) ∧ (0 < c.ps.length ∧ c.ps.length < 256) ∧ c.b.ok ∧
      FnCode F c.Γ (hideDups c.ps) c.b caps q ∧ (∀ x, Uses c.b x → x ∉ c.ps → x ∈ caps ∨ c.outer.lookup x = none) ∧ "" ∉ caps ∧
      ∀ j x, caps[j]? = some x → ∃ y, heap (cellAt a (2 + j)) = .val y ∧ (tie = none ∨ x ∉ c.grp.map (·.1) → ∃ v, c.outer.lookup x = some v ∧ VR W v y)
  | .pap c args q caps => n = 3 + args.length ∧ heap (cellAt a 0) = .val (.code (loc (q - 1))) ∧ 0 < args.length ∧ args.length < c.ps.length ∧
      (∃ b, heap (cellAt a 2) = .val (.block b) ∧ W.obj b = some (.clo c q caps none)) ∧
      ∀ j v, args[j]? = some v → ∃ y, heap (cellAt a (3 + j)) = .val y ∧ VR W v y
  | .data _ vs => n = vs.length ∧ ∀ j v, vs[j]? = some v → ∃ y, heap (cellAt a j) = .val y ∧ VR W v y
  | .exn _ | .str _ | .bytes _ _ => True

/-- The header of a block that = may compare by its address: anything but a float. -/
def Plainly (heap : BitVec 18 → Cell) (a : BitVec 18) : Prop := ∃ n tag, heap a = .hdr n tag ∧ tag ≠ 253#8

/-- The block at `a`, among the image's constants, is a predefined exception: its first field is something else (its name). -/
structure ExnAt (F : Mem) (W : World) (heap : BitVec 18 → Cell) (a : BitVec 18) (k : Nat) : Prop where
  small : k < 12
  low : a.toNat < F.low
  plain : Plainly heap a
  name : (cellAt a 0).toNat < F.low ∧ ∃ b, heap (cellAt a 0) = .val (.block b) ∧ b.toNat < F.low ∧ W.obj b = none

/-- The block at `a` is the string `s`: among the image's constants, or a block of the heap. -/
structure StrOk (F : Mem) (W : World) (heap : BitVec 18 → Cell) (a : BitVec 18) (s : Bytes) : Prop where
  at_ : StrAt heap a s
  place : a.toNat ∈ W.B ∨ a.toNat + 1 + strWords s ≤ F.low

/-- The block at `a` is byte sequence `l` of the store, of `n` bytes, laid out as a string. -/
structure BytesOk (W : World) (μ : Store) (heap : BitVec 18 → Cell) (a : BitVec 18) (l n : Nat) : Prop where
  text : ∃ s : Bytes, s.length = n ∧ StrAt heap a s ∧ ∀ i v, μ.cells l i = some v → ∃ h : i < s.length, v = .int (s[i].setWidth 31)
  place : a.toNat ∈ W.B

/-- The tag of a block that is `o`: one whose fields the collector looks at; and for a constructor, its number. -/
def TagOk (o : Obj) (tag : BitVec 8) : Prop := scanned tag ∧ ∀ t vs, o = .data t vs → tag = BitVec.ofNat 8 t

/-- A value the collector can follow. -/
def G (F : Mem) (W : World) (σ : Spec) (x : Value) : Prop := Good σ (F.half σ) W.B x

/-- The machine's state is one the collector can work on, and its heap and globals hold what the source's store does. -/
structure Ok (F : Mem) (W : World) (μ : Store) (σ : Spec) : Prop where
  fit : F.Fit σ
  snd : Sound σ (F.half σ) W.B
  mem' : ∀ a o, W.obj a = some o → ¬ o.still → a.toNat ∈ W.B ∧ TagOk o (btag σ a.toNat) ∧ ObjOk F W μ σ.heap a (bsize σ a.toNat) o
  inj' : ∀ a a' o o' l, W.obj a = some o → W.obj a' = some o' → o.name = some l → o'.name = some l → a = a'
  fresh' : ∀ a o l, W.obj a = some o → o.name = some l → l < μ.next
  globs : ∀ k v, μ.globs k = some v → k < 2 ^ 13 ∧ VR W v (σ.globals (BitVec.ofNat 13 k))
  exn : ∀ a k, W.obj a = some (.exn k) → ExnAt F W σ.heap a k
  exn1 : ∀ a a' k, W.obj a = some (.exn k) → W.obj a' = some (.exn k) → a = a'
  /-- The bootstrap has put them in the first twelve globals. -/
  exns : ∀ k, k < 12 → VR W (.exn k) (σ.globals (BitVec.ofNat 13 k))
  strs : ∀ a s, W.obj a = some (.str s) → StrOk F W σ.heap a s
  byt : ∀ a l n, W.obj a = some (.bytes l n) → BytesOk W μ σ.heap a l n
  /-- The machine has put what an index out of bounds raises in the last global. -/
  bound : VR W .badIndex (σ.globals boundExn)

theorem Ok.mem (O : Ok F W μ σ) (a : BitVec 18) (o : Obj) (h : W.obj a = some o) (n : ¬ o.still := by exact id) :
    a.toNat ∈ W.B ∧ TagOk o (btag σ a.toNat) ∧ ObjOk F W μ σ.heap a (bsize σ a.toNat) o := O.mem' a o h n
theorem Ok.inj (O : Ok F W μ σ) (a a' : BitVec 18) (l : Nat) (k k' : Option Nat) (h : W.obj a = some (.cell l k)) (h' : W.obj a' = some (.cell l k')) : a = a' := O.inj' a a' _ _ l h h' rfl rfl
theorem Ok.fresh (O : Ok F W μ σ) (a : BitVec 18) (l : Nat) (k : Option Nat) (h : W.obj a = some (.cell l k)) : l < μ.next := O.fresh' a _ l h rfl
theorem StrAt.keep {heap heap' : BitVec 18 → Cell} {a a' : BitVec 18} {s : Bytes} (h : StrAt heap a s) (e : heap' a' = heap a)
    (g : ∀ i, i < strWords s → heap' (cellAt a' i) = heap (cellAt a i)) : StrAt heap' a' s :=
  ⟨h.small, by rw [e]; exact h.hdr, fun i hi => by rw [g i hi]; exact h.word i hi⟩
theorem BytesOk.keep {μ' : Store} {heap heap' : BitVec 18 → Cell} {a a' : BitVec 18} {l n : Nat} (h : BytesOk W μ heap a l n) (c : ∀ i, μ'.cells l i = μ.cells l i) (e : heap' a' = heap a)
    (g : ∀ i, i < n / 4 + 1 → heap' (cellAt a' i) = heap (cellAt a i)) (p : a'.toNat ∈ W'.B) : BytesOk W' μ' heap' a' l n := by
  obtain ⟨⟨s, h1, h2, h3⟩, _⟩ := h
  exact ⟨⟨s, h1, h2.keep e fun i hi => g i (by rw [← h1]; exact hi), fun i v hv => h3 i v (by rw [← c]; exact hv)⟩, p⟩
theorem BytesOk.world {heap : BitVec 18 → Cell} {a : BitVec 18} {l n : Nat} (h : BytesOk W μ heap a l n) (p : a.toNat ∈ W'.B) : BytesOk W' μ heap a l n := ⟨h.text, p⟩
theorem StrAt.size {a : BitVec 18} {s : Bytes} (h : StrAt σ.heap a s) : bsize σ a.toNat = strWords s ∧ btag σ a.toNat = 252#8 := by
  unfold bsize btag; rw [A_of, h.hdr]; exact ⟨size16 h.small, rfl⟩
theorem BytesOk.size {a : BitVec 18} {l n : Nat} (h : BytesOk W μ σ.heap a l n) : bsize σ a.toNat = n / 4 + 1 ∧ btag σ a.toNat = 252#8 := by
  obtain ⟨⟨s, h1, h2, _⟩, _⟩ := h; rw [← h1]; exact h2.size
/-- If the constants of the image are where they were, so are the exceptions. -/
theorem ExnAt.keep {heap heap' : BitVec 18 → Cell} {a : BitVec 18} {k : Nat} (h : ExnAt F W heap a k) (e : ∀ x : BitVec 18, x.toNat < F.low → heap' x = heap x)
    (n : ∀ b : BitVec 18, b.toNat < F.low → W.obj b = none → W'.obj b = none) : ExnAt F W' heap' a k := by
  obtain ⟨h1, h2, h3, h4, b, h5, h6, h7⟩ := h
  have p : ∀ {b : BitVec 18}, b.toNat < F.low → Plainly heap b → Plainly heap' b := fun hb hp => by unfold Plainly at *; rw [e _ hb]; exact hp
  exact ⟨h1, h2, p h2 h3, h4, b, by rw [e _ h4]; exact h5, h6, n b h6 h7⟩

theorem Ok.inHalf (O : Ok F W μ σ) {a : Nat} (h : a ∈ W.B) : (F.half σ).lo ≤ a ∧ a + 1 + bsize σ a ≤ σ.hp.toNat ∧ a + 1 + bsize σ a ≤ (F.half σ).lo + (F.half σ).semi := by
  have h1 := O.snd.blocks.mem h; have h2 := O.snd.room
  exact ⟨h1.1, h1.2.1, by omega⟩
theorem Ok.plain (O : Ok F W μ σ) {a : BitVec 18} (h : a.toNat ∈ W.B) : (F.half σ).has a ∧ base σ a = a.toNat ∧ inner σ a = 0 := by
  have h1 := O.snd.blocks.mem h; have h2 := O.inHalf h
  rw [A_of] at h1
  have := base_plain h1.2.2.1 h1.2.2.2.1
  exact ⟨⟨h2.1, by omega⟩, this⟩

/-! ### After a collection -/

open Classical in
/-- The same blocks at their new places. -/
noncomputable def World.move (W : World) (low : Nat) (σ : Spec) (to_ : Nat) (L : List Nat) : World where
  B := L.map fun a => to_ + posn (bsize σ) L a
  obj := fun a' => if h : ∃ a, a ∈ L ∧ A (to_ + posn (bsize σ) L a) = a' then W.obj (A h.choose) else if a'.toNat < low then W.obj a' else none

theorem objOk_mono {n : Nat} {heap heap' : BitVec 18 → Cell} {a a' : BitVec 18} {o : Obj} (h : ObjOk F W μ heap a n o)
    (H : ∀ i y, i < n → heap (cellAt a i) = .val y → ∃ y', heap' (cellAt a' i) = .val y' ∧ Carry W y W' y') : ObjOk F W' μ heap' a' n o := by
  cases o with
  | cell l k =>
    refine ⟨h.1, fun i v hv => ?_⟩; obtain ⟨hi, y, hy, r⟩ := h.2 i v hv
    obtain ⟨y', h', c⟩ := H i y hi hy; exact ⟨hi, y', h', r.carry c⟩
  | clo c q caps tie =>
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
    refine ⟨h1, ?_, h3, h4, h5, h6, h7, fun j x hx => ?_⟩
    · obtain ⟨y', h', c⟩ := H 0 _ (by omega) h2; rw [h', show y' = _ from c]
    · obtain ⟨y, hy, r⟩ := h8 j x hx
      have hj : j < caps.length := (List.getElem?_eq_some_iff.mp hx).1
      obtain ⟨y', h', c⟩ := H (2 + j) y (by omega) hy
      exact ⟨y', h', fun hr => (r hr).imp fun v hv => ⟨hv.1, hv.2.carry c⟩⟩
  | pap c args q caps =>
    obtain ⟨h1, h2, h3, h4, ⟨b, h5, h6⟩, h7⟩ := h
    refine ⟨h1, ?_, h3, h4, ?_, fun j v hv => ?_⟩
    · obtain ⟨y', h', c⟩ := H 0 _ (by omega) h2; rw [h', show y' = _ from c]
    · obtain ⟨y', h', c⟩ := H 2 _ (by omega) h5; obtain ⟨b', rfl, hb'⟩ := c _ h6; exact ⟨b', h', hb'⟩
    · obtain ⟨y, hy, r⟩ := h7 j v hv
      have hj : j < args.length := (List.getElem?_eq_some_iff.mp hv).1
      obtain ⟨y', h', c⟩ := H (3 + j) y (by omega) hy; exact ⟨y', h', r.carry c⟩
  | data t vs =>
    obtain ⟨h1, h2⟩ := h
    refine ⟨h1, fun j v hv => ?_⟩
    obtain ⟨y, hy, r⟩ := h2 j v hv
    have hj : j < vs.length := (List.getElem?_eq_some_iff.mp hv).1
    obtain ⟨y', h', c⟩ := H j y (by omega) hy; exact ⟨y', h', r.carry c⟩
  | exn k => trivial
  | str _ => trivial
  | bytes _ _ => trivial

/-- **A collection changes nothing that the program can see.**  In a new world, the state still holds the same store, and
every value it can reach is what it was. -/
theorem moved_ok (O : Ok F W μ σ) {L : List Nat} (M : Moved σ σ' (F.half σ) (F.to σ) L) :
    ∃ W', Ok F W' μ σ' ∧ Carry W σ.accu W' σ'.accu ∧ Carry W σ.env W' σ'.env ∧
      ∀ i, σ.sp.toNat ≤ i → i < 2 ^ 15 - 1 → Carry W (σ.stack (BitVec.ofNat 15 i)) W' (σ'.stack (BitVec.ofNat 15 i)) := by
  obtain ⟨hv, hl, hl'⟩ := fit_halves O.fit
  have so := O.snd
  have hB : ∀ a, a ∈ L → a ∈ W.B := fun a ha => live_in so ((M.live a).1 ha)
  have hfit : tot (bsize σ) L ≤ (F.half σ).semi := by
    have h1 := tot_le (sz := bsize σ) (B := W.B) M.nodup hB
    have h2 := so.blocks.le; have h3 := so.room; omega
  have so' := moved_sound so M hv hfit hl
  obtain ⟨f1, f2, f3⟩ := fit_other (σ' := σ') O.fit M.limit
  have ht := hv.top
  have bnd : ∀ a, a ∈ L → F.to σ + posn (bsize σ) L a < 2 ^ 18 := fun a ha => by have := posn_le (sz := bsize σ) ha; omega
  -- where a block went
  have hobj : ∀ a : BitVec 18, a.toNat ∈ L → (W.move F.low σ (F.to σ) L).obj (A (F.to σ + posn (bsize σ) L a.toNat)) = W.obj a := by
    intro a ha
    have hx : ∃ b, b ∈ L ∧ A (F.to σ + posn (bsize σ) L b) = A (F.to σ + posn (bsize σ) L a.toNat) := ⟨_, ha, rfl⟩
    simp only [World.move]; rw [dif_pos hx]
    have h1 := hx.choose_spec
    have h2 := (A_inj (bnd _ h1.1) (bnd _ ha)).1 h1.2
    rw [posn_inj (sz := bsize σ) h1.1 ha (by omega), A_of]
  have hlow : ∀ (a : BitVec 18) o, a.toNat < F.low → W.obj a = some o → (W.move F.low σ (F.to σ) L).obj a = some o := by
    intro a o h1 h
    simp only [World.move]
    rw [dif_neg, if_pos h1, h]
    rintro ⟨b, hb, e⟩
    have h2 := congrArg BitVec.toNat e; rw [A_toNat (bnd _ hb)] at h2; omega
  have hback' : ∀ a' o, (W.move F.low σ (F.to σ) L).obj a' = some o → (∃ a : BitVec 18, a.toNat ∈ L ∧ a' = A (F.to σ + posn (bsize σ) L a.toNat) ∧ W.obj a = some o) ∨ (a'.toNat < F.low ∧ W.obj a' = some o) := by
    intro a' o h
    simp only [World.move] at h
    split at h
    · next hx =>
      have h1 := hx.choose_spec
      have h2 := so.blocks.mem (hB _ h1.1)
      have h3 : (A hx.choose).toNat = hx.choose := A_toNat (by have := so.room; have := so.top; omega)
      exact .inl ⟨A hx.choose, by rw [h3]; exact h1.1, by rw [h3]; exact h1.2.symm, h⟩
    · split at h
      · next hx => exact .inr ⟨hx, h⟩
      · cases h
  have inL : ∀ {a : BitVec 18}, a.toNat ∈ L → F.low ≤ a.toNat := fun ha => by have := so.blocks.mem (hB _ ha); omega
  have hback : ∀ a' o, ¬ o.still → (W.move F.low σ (F.to σ) L).obj a' = some o → ∃ a : BitVec 18, a.toNat ∈ L ∧ a' = A (F.to σ + posn (bsize σ) L a.toNat) ∧ W.obj a = some o := by
    intro a' o hx h
    rcases hback' a' o h with h | ⟨h1, h2⟩
    · exact h
    · have := O.inHalf (O.mem _ _ h2 hx).1; omega
  have hbackn : ∀ a' o l, o.name = some l → (W.move F.low σ (F.to σ) L).obj a' = some o → ∃ a : BitVec 18, a.toNat ∈ L ∧ a' = A (F.to σ + posn (bsize σ) L a.toNat) ∧ W.obj a = some o := by
    intro a' o l hn h
    rcases hback' a' o h with h | ⟨h1, h2⟩
    · exact h
    · have : a'.toNat ∈ W.B := by
        cases o with
        | cell l k => exact (O.mem _ _ h2).1
        | bytes l k => exact (O.byt _ _ _ h2).place
        | _ => cases hn
      have := O.inHalf this; omega
  have hexn : ∀ a' k, (W.move F.low σ (F.to σ) L).obj a' = some (.exn k) → W.obj a' = some (.exn k) := by
    intro a' k h
    rcases hback' a' _ h with ⟨a, h1, _, h2⟩ | h
    · have := (O.exn _ _ h2).low; have := inL h1; omega
    · exact h.2
  have carry : ∀ v : Value, Black σ (F.half σ) L v → Carry W v (W.move F.low σ (F.to σ) L) (forward σ (F.half σ) (F.to σ) L v) := by
    intro v hb
    cases v with
    | int n => rfl
    | code p => rfl
    | block b =>
      intro o ho
      by_cases hx : b.toNat < F.low
      · refine ⟨b, ?_, hlow b o hx ho⟩
        simp only [forward]; rw [if_neg]; intro q; have := q.1; omega
      have hbB : b.toNat ∈ W.B := by
        cases o with
        | exn k => exact absurd (O.exn b k ho).low hx
        | str s => exact (O.strs b s ho).place.resolve_right fun h => hx (by omega)
        | bytes l n => exact (O.byt b l n ho).place
        | _ => exact (O.mem b _ ho).1
      obtain ⟨h1, h2, h3⟩ := O.plain hbB
      have hbL := hb b rfl h1
      rw [h2] at hbL
      refine ⟨A (F.to σ + posn (bsize σ) L b.toNat), ?_, by rw [hobj b hbL]; exact ho⟩
      simp only [forward, if_pos h1, h2, h3, Nat.add_zero]
  have live : ∀ a, a ∈ L → Live σ (F.half σ) a := fun a ha => (M.live a).1 ha
  have size' : ∀ a, a ∈ L → bsize σ' (F.to σ + posn (bsize σ) L a) = bsize σ a ∧ btag σ' (F.to σ + posn (bsize σ) L a) = btag σ a := by
    intro a ha
    have h1 := (so.blocks.mem (hB a ha)).2.2.2.2
    have hh := copy_header so M hB ha
    refine ⟨?_, by simp only [btag, hh]⟩
    simp only [bsize, hh]; rw [BitVec.toNat_ofNat]; simp only [bsize] at h1 ⊢; omega
  refine ⟨W.move F.low σ (F.to σ) L, { fit := f1, snd := by rw [f2]; exact so', mem' := ?_, inj' := ?_, fresh' := ?_, globs := ?_, exn := ?_, exn1 := ?_, exns := ?_, strs := ?_, byt := ?_, bound := ?_ }, ?_, ?_, ?_⟩
  · intro a' o h nx
    obtain ⟨a, ha, rfl, ho⟩ := hback a' o nx h
    obtain ⟨m1, m2, m3⟩ := O.mem a o ho nx
    rw [A_toNat (bnd _ ha), (size' _ ha).1, (size' _ ha).2]
    refine ⟨List.mem_map.2 ⟨_, ha, rfl⟩, m2, objOk_mono m3 fun i y hi hy => ?_⟩
    have hc := M.block _ ha (i + 1) (by omega)
    have e1 : A (F.to σ + posn (bsize σ) L a.toNat + (i + 1)) = cellAt (A (F.to σ + posn (bsize σ) L a.toNat)) i := by
      rw [← cell_A, A_toNat (bnd _ ha)]; congr 1; omega
    have e2 : A (a.toNat + (i + 1)) = cellAt a i := by rw [← cell_A]; congr 1; omega
    rw [e1, copyOf, if_pos ⟨by omega, m2.1⟩, e2, hy] at hc
    refine ⟨_, hc, carry y fun b e hb => ?_⟩
    subst e
    exact (M.live _).2 (.field (live _ ha) m2.1 hi (by rw [cell_A]; exact hy) hb)
  · intro a a' o o' l h1 h2 n1 n2
    obtain ⟨b, hb, rfl, k1⟩ := hbackn _ _ _ n1 h1
    obtain ⟨b', hb', rfl, k2⟩ := hbackn _ _ _ n2 h2
    rw [O.inj' _ _ _ _ _ k1 k2 n1 n2]
  · intro a o l h n
    obtain ⟨b, _, _, k⟩ := hbackn _ _ _ n h
    exact O.fresh' _ _ _ k n
  · intro k v hv
    obtain ⟨hk, r⟩ := O.globs k v hv
    refine ⟨hk, ?_⟩
    rw [M.globals k hk]; exact r.carry (carry _ fun b e hb => (M.live _).2 (.globals hk e hb))
  · intro a k h
    refine (O.exn a k (hexn a k h)).keep (fun x hx => by have := M.const x.toNat hx; rw [A_of] at this; exact this) fun b hb hn => ?_
    simp only [World.move]
    rw [dif_neg, if_pos hb, hn]
    rintro ⟨c, hc, e⟩
    have h2 := congrArg BitVec.toNat e; rw [A_toNat (bnd _ hc)] at h2; omega
  · intro a a' k h1 h2; exact O.exn1 a a' k (hexn _ _ h1) (hexn _ _ h2)
  · intro k hk
    rw [M.globals k (by omega)]; exact (O.exns k hk).carry (carry _ fun b e hb => (M.live _).2 (.globals (by omega) e hb))
  · intro a s h
    rcases hback' a _ h with ⟨a, ha, rfl, h'⟩ | ⟨h1, h⟩
    · have st := (O.strs a s h').at_
      have hh := copy_header so M hB ha
      have sz : bsize σ a.toNat = strWords s := by unfold bsize; rw [A_of, st.hdr]; exact size16 st.small
      have tg : btag σ a.toNat = 252#8 := by unfold btag; rw [A_of, st.hdr]
      refine ⟨st.keep ?_ fun i hi => ?_, .inl (by rw [A_toNat (bnd _ ha)]; exact List.mem_map.2 ⟨_, ha, rfl⟩)⟩
      · have := M.block _ ha 0 (Nat.zero_le _)
        rw [copyOf, if_neg (fun h => h.1 rfl), Nat.add_zero, Nat.add_zero, A_of] at this; exact this
      · have := M.block _ ha (i + 1) (by omega)
        rw [copyOf, if_neg (fun h => by rw [tg] at h; exact absurd h.2 (by decide))] at this
        have e1 : A (F.to σ + posn (bsize σ) L a.toNat + (i + 1)) = cellAt (A (F.to σ + posn (bsize σ) L a.toNat)) i := by
          rw [← cell_A, A_toNat (bnd _ ha)]; congr 1; omega
        have e2 : A (a.toNat + (i + 1)) = cellAt a i := by rw [← cell_A]; congr 1; omega
        rw [e1, e2] at this; exact this
    · obtain ⟨st, pl⟩ := O.strs a s h
      have pl : a.toNat + 1 + strWords s ≤ F.low := pl.resolve_left fun h => by have := O.inHalf h; omega
      have low := F.fits
      have cs : ∀ x : BitVec 18, x.toNat < F.low → σ'.heap x = σ.heap x := fun x hx => by have := M.const x.toNat hx; rw [A_of] at this; exact this
      exact ⟨st.keep (cs _ h1) fun i hi => cs _ (by rw [cell_nat (by omega)]; omega), .inr pl⟩
  · intro a l n h
    obtain ⟨a, ha, rfl, h'⟩ := hbackn a _ l rfl h
    have st := O.byt a l n h'
    have hh := copy_header so M hB ha
    have sz := st.size
    refine st.keep (fun _ => rfl) ?_ (fun i hi => ?_) (by rw [A_toNat (bnd _ ha)]; exact List.mem_map.2 ⟨_, ha, rfl⟩)
    · have := M.block _ ha 0 (Nat.zero_le _)
      rw [copyOf, if_neg (fun h => h.1 rfl), Nat.add_zero, Nat.add_zero, A_of] at this; exact this
    · have := M.block _ ha (i + 1) (by omega)
      rw [copyOf, if_neg (fun h => by rw [sz.2] at h; exact absurd h.2 (by decide))] at this
      have e1 : A (F.to σ + posn (bsize σ) L a.toNat + (i + 1)) = cellAt (A (F.to σ + posn (bsize σ) L a.toNat)) i := by
        rw [← cell_A, A_toNat (bnd _ ha)]; congr 1; omega
      have e2 : A (a.toNat + (i + 1)) = cellAt a i := by rw [← cell_A]; congr 1; omega
      rw [e1, e2] at this; exact this
  · have := O.bound.carry (carry _ fun b e hb => (M.live _).2 (.globals (i := 8191) (by omega) e hb))
    have g := M.globals 8191 (by omega)
    show VR _ _ (σ'.globals (BitVec.ofNat 13 8191)); rw [g]; exact this
  · rw [M.accu]; exact carry _ fun b e hb => (M.live _).2 (.accu e hb)
  · rw [M.env]; exact carry _ fun b e hb => (M.live _).2 (.env e hb)
  · intro i h1 h2; rw [M.stack i h1 h2]; exact carry _ fun b e hb => (M.live _).2 (.stack h1 h2 e hb)

/-! ### Changing the registers -/

theorem good_congr {f : Half} {B : List Nat} (h : τ.heap = σ.heap) (v : Value) : Good τ f B v ↔ Good σ f B v := by
  unfold Good base inner bsize; rw [h]
theorem half_congr (h : τ.limit = σ.limit) : F.half τ = F.half σ := by unfold Mem.half; rw [h]
theorem G.congr (h : τ.heap = σ.heap) (l : τ.limit = σ.limit) (x : Value) : G F W τ x ↔ G F W σ x := by
  unfold G; rw [half_congr l]; exact good_congr h x
theorem G.int (n : BitVec 31) : G F W σ (.int n) := fun b h => by cases h
theorem G.code (p : BitVec 24) : G F W σ (.code p) := fun b h => by cases h
theorem G.vbool (b : Bool) : G F W σ (Vm.bool b) := G.int _
theorem Ok.accu (O : Ok F W μ σ) : G F W σ σ.accu := O.snd.accu
theorem Ok.env (O : Ok F W μ σ) : G F W σ σ.env := O.snd.env
theorem Ok.stk (O : Ok F W μ σ) {i : Nat} (h : σ.sp.toNat ≤ i) (h' : i < 2 ^ 15 - 1) : G F W σ (σ.stack (BitVec.ofNat 15 i)) := O.snd.stack i h h'
theorem Ok.glob (O : Ok F W μ σ) {i : Nat} (h : i < 2 ^ 13) : G F W σ (σ.globals (BitVec.ofNat 13 i)) := O.snd.globals i h
/-- What a block that stands for something holds can be followed. -/
theorem Ok.fld (O : Ok F W μ σ) {a : BitVec 18} {o : Obj} (h : W.obj a = some o) {i : Nat} (hi : i < bsize σ a.toNat) {y : Value} (e : σ.heap (cellAt a i) = .val y) (n : ¬ o.still := by exact id) : G F W σ y := by
  have h1 := O.mem a o h n
  have := O.snd.fields _ h1.1 h1.2.1.1 i hi
  rw [cell_A, e] at this; exact this

theorem Ok.regs (O : Ok F W μ σ) (h : τ.heap = σ.heap) (hp : τ.hp = σ.hp) (l : τ.limit = σ.limit) (g : τ.globals = σ.globals)
    (a : G F W σ τ.accu) (e : G F W σ τ.env) (s : ∀ i, τ.sp.toNat ≤ i → i < 2 ^ 15 - 1 → G F W σ (τ.stack (BitVec.ofNat 15 i))) : Ok F W μ τ := by
  have bs : bsize τ = bsize σ := by funext x; unfold bsize; rw [h]
  have bt : btag τ = btag σ := by funext x; unfold btag; rw [h]
  have hl := half_congr (F := F) l
  have so := O.snd
  refine { fit := ?_, snd := ?_, mem' := ?_, inj' := O.inj', fresh' := O.fresh', globs := ?_, exn := by rw [h]; exact O.exn, exn1 := O.exn1, exns := by rw [g]; exact O.exns
           strs := by rw [h]; exact O.strs, byt := by rw [h]; exact O.byt, bound := by rw [g]; exact O.bound }
  · have := O.fit; unfold Mem.Fit at *; rw [l]; exact this
  · rw [hl]
    refine { blocks := ?_, room := by rw [hp]; exact so.room, top := so.top, low := so.low, fields := ?_
             accu := (good_congr h _).2 a, env := (good_congr h _).2 e, stack := fun i h1 h2 => (good_congr h _).2 (s i h1 h2)
             globals := fun i hi => (good_congr h _).2 (by rw [g]; exact so.globals i hi) }
    · rw [hp]
      have : ∀ {lo hi : Nat} {B : List Nat}, Blocks σ lo hi B → Blocks τ lo hi B := by
        intro lo hi B b
        induction b with
        | done a => exact .done a
        | block h1 h2 _ ih => exact .block (by rw [h]; exact h1) h2 ih
      exact this so.blocks
    · intro a ha ht i hi
      rw [bt] at ht; rw [bs] at hi
      have := so.fields a ha ht i hi
      rw [h]; generalize σ.heap (A (a + 1 + i)) = c at this ⊢
      cases c with
      | val v => exact (good_congr h v).2 this
      | hdr n t => exact this
      | raw w => exact this
      | junk w => exact this
  · intro a o ho n; rw [bs, bt, h]; exact O.mem a o ho n
  · intro k v hv; rw [g]; exact O.globs k v hv

end Ml
