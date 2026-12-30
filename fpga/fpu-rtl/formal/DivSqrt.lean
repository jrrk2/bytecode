/- What the divider's steps add up to.

prove.py asks the solver about the RTL one clock at a time: how a division or a square root begins, what one clock does to the partial result X, the remainder R and the
counter c, and what is made of X and R at the end.  Here is the rest: starting like that and going on like that ends, with X the quotient or the root cut off after its last
bit; and rounding X, with a last bit that says whether anything was cut off, is rounding the exact value.

Core Lean, no Mathlib:  lean DivSqrt.lean -/
set_option autoImplicit false
namespace DivSqrt

structure S where
  c : Nat      -- cycleNum
  X : Nat      -- sigX_Z
  R : Nat      -- rem_Z

/-- Until the counter is 1. -/
inductive Ends (step : S → S) : S → S → Prop
  | now {s : S} : s.c = 1 → Ends step s s
  | later {s t : S} : 2 ≤ s.c → Ends step (step s) t → Ends step s t

/-- notZeroRem_Z -/
def sticky (s : S) : Nat := if s.R = 0 then 0 else 1

/-! ### Rounding to nearest, ties to even

A number is given by how it compares with the integers.  `Rounds v h k`: with grid points 2*h apart, the k-th is the nearest to v, the even one if two are as near. -/

def Rounds (v : Nat → Ordering) (h k : Nat) : Prop :=
  (k = 0 ∨ v ((2 * k - 1) * h) = .lt ∨ (v ((2 * k - 1) * h) = .eq ∧ k % 2 = 0)) ∧
  (v ((2 * k + 1) * h) = .gt ∨ (v ((2 * k + 1) * h) = .eq ∧ k % 2 = 0))

/-- n against N / D -/
def quot (N D n : Nat) : Ordering := compare (n * D) N
/-- n against the square root of N -/
def root (N n : Nat) : Ordering := compare (n * n) N
/-- n against X + 1/2 if something was cut off, and X if not: what the RTL rounds -/
def cut (s : S) (n : Nat) : Ordering := compare (2 * n) (2 * s.X + sticky s)

/-- Two numbers that compare alike with the multiples of u round alike, when the points halfway are multiples of u. -/
theorem rounds_same {v w : Nat → Ordering} {u : Nat} (e : ∀ n, v (n * u) = w (n * u)) (m k : Nat) : Rounds v (m * u) k ↔ Rounds w (m * u) k := by
  unfold Rounds; rw [← Nat.mul_assoc, ← Nat.mul_assoc, e, e]

theorem cmp_same {a b c d : Nat} (h1 : a < b ↔ c < d) (h2 : a = b ↔ c = d) : compare a b = compare c d := by
  show compareOfLessAndEq a b = compareOfLessAndEq c d
  unfold compareOfLessAndEq; simp only [h1, h2]

theorem pow_pred {c : Nat} (h : 2 ≤ c) : 2 ^ (c - 1) = 2 * 2 ^ (c - 2) := by
  obtain ⟨k, rfl⟩ : ∃ k, c = k + 2 := ⟨c - 2, by omega⟩
  show 2 ^ (k + 1) = 2 * 2 ^ k; rw [Nat.pow_succ]; omega

/-! ### Division: questions div_enter and div_step.  A and B are the significands, 1.f * 2^52 -/

def divEnter (A B : Nat) : S := if B ≤ A then ⟨55, 2 ^ 54, 2 * A - 2 * B⟩ else ⟨55, 0, 2 * A⟩
def divStep (B : Nat) (s : S) : S where
  c := if s.c = 3 ∧ 2 ^ 54 ≤ s.X then 1 else s.c - 1
  X := if 2 * B ≤ 2 * s.R then s.X + 2 ^ (s.c - 2) else s.X
  R := if 2 * B ≤ 2 * s.R then 2 * s.R - 2 * B else 2 * s.R

/-- What has been divided so far, and what is left; u is the last bit there is. -/
structure DivI (A B u : Nat) (s : S) : Prop where
  eq : A * 2 ^ 55 = s.X * (2 * B) + s.R * u
  low : u ∣ s.X
  rem : s.R < 2 * B

theorem div_step {A B : Nat} {s : S} (c : 2 ≤ s.c) (i : DivI A B (2 ^ (s.c - 1)) s) : DivI A B (2 ^ (s.c - 2)) (divStep B s) := by
  obtain ⟨eq, low, rem⟩ := i
  have p := pow_pred c
  have d : 2 ^ (s.c - 2) ∣ s.X := Nat.dvd_trans ⟨2, by omega⟩ low
  rw [p] at eq
  unfold divStep
  generalize 2 ^ (s.c - 2) = m at *
  have e : s.R * (2 * m) = 2 * s.R * m := by rw [← Nat.mul_assoc, Nat.mul_comm s.R 2]
  by_cases h : 2 * B ≤ 2 * s.R
  · refine ⟨?_, ?_, ?_⟩ <;> simp only [if_pos h]
    · have : 2 * s.R * m = (2 * s.R - 2 * B) * m + 2 * B * m := by rw [← Nat.add_mul]; congr 1; omega
      rw [eq, e, this, Nat.add_mul, Nat.mul_comm m (2 * B)]; omega
    · exact Nat.dvd_add d (Nat.dvd_refl _)
    · omega
  · refine ⟨?_, ?_, ?_⟩ <;> simp only [if_neg h]
    · rw [eq, e]
    · exact d
    · omega

/-- It ends, and with nothing left over but the remainder; the last bit is 1, or 2 when the first bit was there at once. -/
theorem div_ends {A B : Nat} : ∀ (n : Nat) (s : S), s.c = n → 1 ≤ n → (s.X < 2 ^ 54 ∨ 3 ≤ n) → (n ≤ 54 → s.X < 2 ^ 54 → s.X + 2 ^ (n - 1) ≤ 2 ^ 54) → DivI A B (2 ^ (n - 1)) s →
    ∃ t u, Ends (divStep B) s t ∧ DivI A B u t ∧ ((u = 1 ∧ t.X < 2 ^ 54) ∨ (u = 2 ∧ 2 ^ 54 ≤ t.X)) := by
  intro n
  induction n with
  | zero => intro s _ h; omega
  | succ n ih =>
    intro s c h1 big room i
    by_cases one : n = 0
    · subst one
      exact ⟨s, 1, .now c, i, .inl ⟨rfl, by omega⟩⟩
    · have c2 : 2 ≤ s.c := by omega
      have st := div_step c2 (by rw [c]; exact i)
      have xle : s.X ≤ (divStep B s).X := by unfold divStep; dsimp only; split; exact Nat.le_add_right _ _; exact Nat.le_refl _
      by_cases sk : s.c = 3 ∧ 2 ^ 54 ≤ s.X
      · have c' : (divStep B s).c = 1 := by unfold divStep; dsimp only; rw [if_pos sk]
        exact ⟨divStep B s, 2, .later c2 (.now c'), by rw [sk.1] at st; exact st, .inr ⟨rfl, by omega⟩⟩
      · have c' : (divStep B s).c = n := by unfold divStep; dsimp only; rw [if_neg sk]; omega
        have p := pow_pred c2
        rw [c, show n + 1 - 1 = n from rfl, show n + 1 - 2 = n - 1 by omega] at p
        have grow : s.X < 2 ^ 54 → n ≤ 53 → (divStep B s).X + 2 ^ (n - 1) ≤ 2 ^ 54 := fun l q => by
          have r := room (by omega) l
          rw [show n + 1 - 1 = n from rfl] at r
          unfold divStep; dsimp only; rw [c, show n + 1 - 2 = n - 1 by omega]; split <;> omega
        have pos : 0 < 2 ^ (n - 1) := Nat.pow_pos (by omega)
        have h3 : (divStep B s).X < 2 ^ 54 ∨ 3 ≤ n := by
          by_cases l : s.X < 2 ^ 54
          · by_cases q : n ≤ 53
            · have := grow l q; left; omega
            · right; omega
          · right; omega
        have h4 : n ≤ 54 → (divStep B s).X < 2 ^ 54 → (divStep B s).X + 2 ^ (n - 1) ≤ 2 ^ 54 := by
          intro q l
          by_cases w : n ≤ 53
          · exact grow (by omega) w
          · -- the step from 55
            have n54 : n = 54 := by omega
            subst n54
            have r0 := i.low
            rw [show 54 + 1 - 1 = 54 from rfl] at r0
            have x0 : s.X = 0 := by
              obtain ⟨k, hk⟩ := r0
              have : s.X < 2 ^ 54 := by omega
              rcases Nat.eq_zero_or_pos k with h | h
              · rw [hk, h, Nat.mul_zero]
              · have := Nat.mul_le_mul_left (2 ^ 54) h; omega
            unfold divStep; dsimp only; rw [c, x0]; split <;> decide
        obtain ⟨t, u, e, j, f⟩ := ih (divStep B s) c' (by omega) h3 h4 (by rw [c, show n + 1 - 2 = n - 1 by omega] at st; exact st)
        exact ⟨t, u, .later c2 e, j, f⟩

/-- **Division.**  From the state that div_enter describes, the steps end in a state with A/B * 2^54 rounded down to a multiple of u in X; its first bit is where div_finish
wants it; and on any grid of 53 bits or fewer, what div_finish rounds goes to where the quotient itself does. -/
theorem division {A B : Nat} (hA : 2 ^ 52 ≤ A ∧ A < 2 ^ 53) (hB : 2 ^ 52 ≤ B ∧ B < 2 ^ 53) :
    ∃ t u, Ends (divStep B) (divEnter A B) t ∧ ((u = 1 ∧ t.X < 2 ^ 54) ∨ (u = 2 ∧ 2 ^ 54 ≤ t.X)) ∧ 2 ^ 53 ≤ t.X ∧
      ∀ m k, Rounds (quot (A * 2 ^ 54) B) (m * u) k ↔ Rounds (cut t) (m * u) k := by
  have start : DivI A B (2 ^ (55 - 1)) (divEnter A B) := by
    unfold divEnter; split
    · refine ⟨?_, Nat.dvd_refl _, ?_⟩ <;> dsimp only <;> omega
    · refine ⟨?_, Nat.dvd_zero _, ?_⟩ <;> dsimp only <;> omega
  obtain ⟨t, u, e, ⟨eq, low, rem⟩, f⟩ := div_ends 55 (divEnter A B) (by unfold divEnter; split <;> rfl) (by omega) (.inr (by omega)) (by omega) start
  have u0 : 0 < u := by omega
  refine ⟨t, u, e, f, ?_, fun m k => rounds_same (fun n => ?_) m k⟩
  · -- the first bit: 2^53 * 2B ≤ A * 2^55
    refine Classical.byContradiction fun h => ?_
    have h : t.X < 2 ^ 53 := by omega
    have hu : u = 1 := by omega
    subst hu
    have := Nat.mul_le_mul_right (2 * B) (show t.X + 1 ≤ 2 ^ 53 by omega)
    rw [Nat.add_mul] at this; omega
  · obtain ⟨x, hx⟩ := low
    have hN : A * 2 ^ 54 * 2 = u * (x * (2 * B) + t.R) := by
      rw [Nat.mul_add, ← Nat.mul_assoc u x, ← hx, Nat.mul_comm u t.R]; omega
    have key : n * u * B * 2 = u * (n * (2 * B)) := by
      rw [Nat.mul_comm n u, Nat.mul_assoc u n B, Nat.mul_assoc u (n * B) 2, Nat.mul_assoc n B 2, Nat.mul_comm B 2]
    have a1 : n * u * B < A * 2 ^ 54 ↔ n * (2 * B) < x * (2 * B) + t.R := by
      rw [← Nat.mul_lt_mul_left u0 (b := n * (2 * B)), ← key, ← hN]; omega
    have a2 : n * u * B = A * 2 ^ 54 ↔ n * (2 * B) = x * (2 * B) + t.R := by
      rw [← Nat.mul_right_inj (Nat.pos_iff_ne_zero.1 u0) (b := n * (2 * B)), ← key, ← hN]; omega
    have b1 : ∀ {a b : Nat}, a < b → a * (2 * B) + 2 * B ≤ b * (2 * B) := fun {a b} h => by have := Nat.mul_le_mul_right (2 * B) (show a + 1 ≤ b from h); rwa [Nat.add_mul, Nat.one_mul] at this
    have b2 : ∀ {a b : Nat}, a < b → u * a + u ≤ u * b := fun {a b} h => by have := Nat.mul_le_mul_left u (show a + 1 ≤ b from h); rwa [Nat.mul_add, Nat.mul_one] at this
    have st : sticky t ≤ 1 ∧ (sticky t = 0 ↔ t.R = 0) := by unfold sticky; split <;> omega
    obtain ⟨s1, s0⟩ := st
    refine cmp_same ?_ ?_
    · rw [a1, hx, Nat.mul_comm n u]
      rcases Nat.lt_trichotomy n x with h | h | h
      · have := b1 h; have := b2 h; omega
      · subst h; omega
      · have := b1 h; have := b2 h; omega
    · rw [a2, hx, Nat.mul_comm n u]
      rcases Nat.lt_trichotomy n x with h | h | h
      · have := b1 h; have := b2 h; omega
      · subst h; omega
      · have := b1 h; have := b2 h; omega

/-! ### Square root: questions sqrt_enter and sqrt_step -/

def sqrtEnter (A : Nat) (odd : Bool) : S :=
  if odd then if 9 * 2 ^ 52 ≤ 8 * A then ⟨53, 3 * 2 ^ 52, 8 * A - 2 ^ 54 - 5 * 2 ^ 52⟩ else ⟨53, 2 ^ 53, 8 * A - 2 ^ 54⟩
  else ⟨54, 2 ^ 53, 2 * A - 2 ^ 53⟩
def sqrtStep (s : S) : S where
  c := s.c - 1
  X := if 2 * s.X + 2 ^ (s.c - 2) ≤ 2 * s.R then s.X + 2 ^ (s.c - 2) else s.X
  R := if 2 * s.X + 2 ^ (s.c - 2) ≤ 2 * s.R then 2 * s.R - (2 * s.X + 2 ^ (s.c - 2)) else 2 * s.R

structure SqrtI (N u : Nat) (s : S) : Prop where
  eq : N = s.X * s.X + s.R * u
  rem : s.R < 2 * s.X + u
  big : 2 ^ 53 ≤ s.X
  room : s.X + u ≤ 2 ^ 54

theorem sqrt_step {N : Nat} {s : S} (c : 2 ≤ s.c) (i : SqrtI N (2 ^ (s.c - 1)) s) : SqrtI N (2 ^ (s.c - 2)) (sqrtStep s) := by
  obtain ⟨eq, rem, big, room⟩ := i
  rw [pow_pred c] at eq rem room
  unfold sqrtStep
  generalize 2 ^ (s.c - 2) = m at *
  have e : s.R * (2 * m) = 2 * s.R * m := by rw [← Nat.mul_assoc, Nat.mul_comm s.R 2]
  by_cases h : 2 * s.X + m ≤ 2 * s.R
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [if_pos h]
    · have a : 2 * s.R * m = (2 * s.R - (2 * s.X + m)) * m + (2 * s.X + m) * m := by rw [← Nat.add_mul]; congr 1; omega
      have b : (s.X + m) * (s.X + m) = s.X * s.X + (2 * s.X + m) * m := by
        simp only [Nat.add_mul, Nat.mul_add, Nat.two_mul, Nat.mul_comm m s.X]; omega
      rw [eq, e, a, b]; omega
    · omega
    · omega
    · omega
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [if_neg h]
    · rw [eq, e]
    · omega
    · omega
    · omega

theorem sqrt_ends {N : Nat} : ∀ (n : Nat) (s : S), s.c = n → 1 ≤ n → SqrtI N (2 ^ (n - 1)) s → ∃ t, Ends sqrtStep s t ∧ SqrtI N 1 t := by
  intro n
  induction n with
  | zero => intro s _ h; omega
  | succ n ih =>
    intro s c _ i
    by_cases one : n = 0
    · subst one; exact ⟨s, .now c, i⟩
    · have c2 : 2 ≤ s.c := by omega
      have st := sqrt_step c2 (by rw [c]; exact i)
      obtain ⟨t, e, j⟩ := ih (sqrtStep s) (by show s.c - 1 = n; omega) (by omega) (by rw [c, show n + 1 - 2 = n - 1 by omega] at st; exact st)
      exact ⟨t, .later c2 e, j⟩

/-- **Square root.**  From the state that sqrt_enter describes, the steps end with the root of A * 2^54, or A * 2^55 for an odd exponent, cut off to an integer in X, between 2^53 and 2^54;
and on any grid of 53 bits or fewer, what sqrt_finish rounds goes to where the root itself does. -/
theorem squareRoot {A : Nat} (hA : 2 ^ 52 ≤ A ∧ A < 2 ^ 53) (odd : Bool) :
    ∃ t, Ends sqrtStep (sqrtEnter A odd) t ∧ 2 ^ 53 ≤ t.X ∧ t.X < 2 ^ 54 ∧
      ∀ m k, Rounds (root (A * 2 ^ (if odd then 55 else 54))) m k ↔ Rounds (cut t) m k := by
  have start : ∃ n, (sqrtEnter A odd).c = n ∧ 1 ≤ n ∧ SqrtI (A * 2 ^ (if odd then 55 else 54)) (2 ^ (n - 1)) (sqrtEnter A odd) := by
    unfold sqrtEnter
    cases odd
    · refine ⟨54, rfl, by omega, ?_, ?_, ?_, ?_⟩ <;> simp only [Bool.false_eq_true, if_false] <;> omega
    · simp only [if_true]; split
      · refine ⟨53, rfl, by omega, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;> omega
      · refine ⟨53, rfl, by omega, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;> omega
  obtain ⟨n, c, n1, i⟩ := start
  obtain ⟨t, e, ⟨eq, rem, big, room⟩⟩ := sqrt_ends n _ c n1 i
  refine ⟨t, e, big, by omega, fun m k => ?_⟩
  have := rounds_same (v := root (A * 2 ^ (if odd then 55 else 54))) (w := cut t) (u := 1) (fun n => ?_) m k
  · rwa [Nat.mul_one] at this
  · unfold root cut
    rw [eq, Nat.mul_one, Nat.mul_one]
    have sq : ∀ {a b : Nat}, a < b → a * a + 2 * a + 1 ≤ b * b := fun {a b} h => by
      have := Nat.mul_self_le_mul_self (show a + 1 ≤ b from h); simp only [Nat.add_mul, Nat.mul_add] at this; omega
    refine cmp_same ?_ ?_ <;> unfold sticky <;> rcases Nat.lt_trichotomy n t.X with h | h | h
    · have := sq h; split <;> omega
    · subst h; split <;> omega
    · have := sq h; split <;> omega
    · have := sq h; split <;> omega
    · subst h; split <;> omega
    · have := sq h; split <;> omega

end DivSqrt

#print axioms DivSqrt.division
#print axioms DivSqrt.squareRoot
