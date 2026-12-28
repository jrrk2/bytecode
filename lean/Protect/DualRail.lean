/-
The second rail that Verilator's --map-only-dual-rail makes (V3EmitMap.cpp, DualRail): what it computes, and why a
fault in one rail cannot pass for a right answer.
-/
namespace Protect
set_option linter.unusedSimpArgs false

/-- A cell with one output: the net it drives, the nets it reads, its function. -/
structure Gate where
  out : Nat
  ins : List Nat
  fn : List Bool → Bool

/-- Its twin reads complements and gives the complement.  For a LUT that is the table INIT'[i] = !INIT[~i]. -/
def Gate.twin (g : Gate) : Gate := { g with fn := fun xs => !g.fn (xs.map not) }

abbrev Nets := Nat → Bool
def Gate.eval (g : Gate) (v : Nets) : Nets := fun n => if n = g.out then g.fn (g.ins.map v) else v n
/-- Logic, in an order in which every cell comes after those it reads. -/
def logic (gs : List Gate) (v : Nets) : Nets := gs.foldl (fun v g => g.eval v) v

/-- A flip-flop: q takes d, if enabled; or is reset.  The enable and the reset are nets too. -/
structure Ff where
  q : Nat
  d : Nat
  en : Nat
  rst : Nat
  rv : Bool
def Ff.next (f : Ff) (v : Nets) : Bool := if v f.rst then f.rv else if v f.en then v f.d else v f.q
/-- Its twin: reset to the other value (FDSE for FDRE), its enable and reset made true again from the second rail. -/
def Ff.nextTwin (f : Ff) (v : Nets) : Bool := if !v f.rst then !f.rv else if !v f.en then v f.d else v f.q

/-- One clock: the logic settles, the flip-flops take their values, and the inputs `i` for the next cycle arrive. -/
def clock (gs : List Gate) (fs : List Ff) (i : Nets) (v : Nets) : Nets := fun n =>
  match fs.find? (fun f => f.q = n) with
  | some f => f.next (logic gs v)
  | none => i n
def clockTwin (gs : List Gate) (fs : List Ff) (i : Nets) (v : Nets) : Nets := fun n =>
  match fs.find? (fun f => f.q = n) with
  | some f => f.nextTwin (logic (gs.map Gate.twin) v)
  | none => !i n

theorem logic_twin (gs : List Gate) : ∀ v : Nets, logic (gs.map Gate.twin) (fun n => !v n) = fun n => !logic gs v n := by
  induction gs with
  | nil => intro v; rfl
  | cons g gs ih =>
    intro v
    have : g.twin.eval (fun n => !v n) = fun n => !g.eval v n := by
      funext n; unfold Gate.eval Gate.twin
      by_cases h : n = g.out
      · simp [h, Function.comp_def]
      · simp [h]
    show logic (gs.map Gate.twin) (g.twin.eval _) = _
    rw [this, ih]; rfl

theorem clock_twin (gs : List Gate) (fs : List Ff) (i v : Nets) : clockTwin gs fs i (fun n => !v n) = fun n => !clock gs fs i v n := by
  funext n; unfold clockTwin clock
  cases fs.find? (fun f => f.q = n) with
  | none => rfl
  | some f =>
    simp only [logic_twin, Ff.next, Ff.nextTwin, Bool.not_not]
    by_cases hr : logic gs v f.rst = true <;> by_cases he : logic gs v f.en = true <;> simp [hr, he]

/-- `k` clocks, with inputs that change. -/
def run (step : Nets → Nets → Nets) (inputs : Nat → Nets) (v : Nets) : Nat → Nets
  | 0 => v
  | k + 1 => step (inputs k) (run step inputs v k)

/-- **With no fault the second rail is the complement of the first, for ever.** -/
theorem rails_agree (gs : List Gate) (fs : List Ff) (inputs : Nat → Nets) (v : Nets) (k : Nat) :
    run (clockTwin gs fs) inputs (fun n => !v n) k = fun n => !run (clock gs fs) inputs v k n := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [run, ih, clock_twin]

/-- **Whatever goes wrong in the first rail, and however much of it** (`wrong` is any behaviour at all), where the rails say they agree the
first one is right. -/
theorem first_rail_safe (gs : List Gate) (fs : List Ff) (inputs : Nat → Nets) (v : Nets) (wrong : Nat → Nets) (k n : Nat)
    (agree : wrong k n = !run (clockTwin gs fs) inputs (fun n => !v n) k n) : wrong k n = run (clock gs fs) inputs v k n := by
  rw [agree, rails_agree]; simp
/-- And the same for the second. -/
theorem second_rail_safe (gs : List Gate) (fs : List Ff) (inputs : Nat → Nets) (v : Nets) (wrong : Nat → Nets) (k n : Nat)
    (agree : run (clock gs fs) inputs v k n = !wrong k n) : wrong k n = run (clockTwin gs fs) inputs (fun n => !v n) k n := by
  rw [rails_agree]; simp only [agree]; simp

/-! ### The cells that are not LUTs -/

/-- CARRY4: O and CO, for S, DI and the carry in. -/
def carry4 (s di : BitVec 4) (c : Bool) : List Bool × List Bool :=
  (List.range 4).foldl (fun (r : (List Bool × List Bool) × Bool) k =>
    let co := if s.getLsbD k then r.2 else di.getLsbD k
    ((r.1.1 ++ [s.getLsbD k ^^ r.2], r.1.2 ++ [co]), co)) (([], []), c) |>.1
/-- Its own dual in DI and the carry, with S as it is. -/
theorem carry4_twin : ∀ (s di : BitVec 4) (c : Bool), carry4 s (~~~di) (!c) = ((carry4 s di c).1.map not, (carry4 s di c).2.map not) := by decide
/-- MUXF7, MUXF8: the twin's data inputs change places. -/
theorem mux_twin : ∀ i0 i1 s : Bool, (if !s then !i0 else !i1) = !(if s then i1 else i0) := by decide

/-! ### The checkers -/

/-- One LUT of a pair that reduces three pairs to one: 0 if one of them is not a pair of opposites, else the parity of their first halves
(or its complement). -/
def half (second : Bool) (p : List (Bool × Bool)) : Bool := p.all (fun x => x.1 != x.2) && p.foldl (fun a x => a ^^ x.1) second
/-- What comes out is a pair of opposites if and only if everything that went in is. -/
theorem checker_right : ∀ a b c d e f : Bool,
    (half false [(a, b), (c, d), (e, f)] != half true [(a, b), (c, d), (e, f)]) = (a != b && c != d && e != f) := by decide
/-- If one of its two LUTs gives the wrong value, on good inputs, that shows too. -/
theorem checker_checks_itself : ∀ a c e : Bool, ∀ wrong : Bool,
    wrong ≠ half false [(a, !a), (c, !c), (e, !e)] → (wrong != half true [(a, !a), (c, !c), (e, !e)]) = false := by decide

end Protect
