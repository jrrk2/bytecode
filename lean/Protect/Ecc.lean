/-
The check bits of the RTL's protected registers (`ecc_bits`, `ecc_read`) and of its memory words (`mem_parity`).
A word is a function from bit numbers; `synd col f n` is the xor of the columns of its bits that are set.
-/
namespace Protect
set_option linter.unusedSimpArgs false

/-- The xor of `col i` over the bits `i < n` that are set in `f`. -/
def synd {m : Nat} (col : Nat → BitVec m) (f : Nat → Bool) : Nat → BitVec m
  | 0 => 0
  | n + 1 => (if f n then col n else 0) ^^^ synd col f n

theorem synd_xor {m : Nat} (col : Nat → BitVec m) (f g : Nat → Bool) (n : Nat) :
    synd col (fun i => f i ^^ g i) n = synd col f n ^^^ synd col g n := by
  induction n with
  | zero => simp [synd]
  | succ n ih =>
    have e : (if (f n ^^ g n) = true then col n else 0) = (if f n = true then col n else 0) ^^^ (if g n = true then col n else 0) := by
      by_cases hf : f n = true <;> by_cases hg : g n = true <;> simp [hf, hg]
    simp only [synd, ih, e]
    ac_rfl

/-! ### Registers: `ECC_COL` and `ECC_ROW` -/

def cols : List Nat := [0x07, 0x0b, 0x0d, 0x0e, 0x13, 0x15, 0x16, 0x19, 0x1a, 0x1c, 0x23, 0x25, 0x26, 0x29, 0x2a, 0x2c, 0x31, 0x32, 0x34, 0x38, 0x43, 0x45, 0x46, 0x49, 0x4a, 0x4c, 0x51, 0x52, 0x54, 0x58, 0x61, 0x62, 0x64, 0x68, 0x70, 0x1f]
def rows : List Nat := [0x844b12cb7, 0x88952555b, 0x912649a6d, 0xa2388e38e, 0xc3c0f03f0, 0x7c00ffc00, 0x7fff00000]
def col (i : Nat) : BitVec 7 := BitVec.ofNat 7 (cols.getD i 0)
def row (k : Nat) : BitVec 36 := BitVec.ofNat 36 (rows.getD k 0)
/-- One bit wrong. -/
def one (k : Nat) : Nat → Bool := fun i => i == k

/-- What the RTL computes for check bit `k`: the parity of the bits in its row. -/
def rowParity (f : Nat → Bool) (k : Nat) : Nat → Bool
  | 0 => false
  | n + 1 => (f n && (row k).getLsbD n) ^^ rowParity f k n

theorem rows_are_cols : ∀ k : Fin 7, ∀ i : Fin 36, (row k).getLsbD i = (col i).getLsbD k := by decide

/-- `ecc_bits`, row by row, is `synd`. -/
theorem ecc_bits_eq (f : Nat → Bool) (k : Fin 7) (n : Nat) (h : n ≤ 36) : rowParity f k n = (synd col f n).getLsbD k := by
  induction n with
  | zero => simp [rowParity, synd]
  | succ n ih =>
    have e := rows_are_cols k ⟨n, by omega⟩
    simp only at e
    simp only [rowParity, synd, ih (by omega), BitVec.getLsbD_xor, e]
    cases f n <;> simp

theorem synd_one : ∀ k : Fin 36, synd col (one k) 36 = col k := by decide

/-- `ecc_read`, for a register of `w` bits read as `f`, with check bits `c`: the data; whether it was repaired; whether it is beyond repair. -/
def syn (f : Nat → Bool) (c : BitVec 7) : BitVec 7 := synd col f 36 ^^^ c
def isUnit (s : BitVec 7) : Bool := (List.range 7).any fun k => s == BitVec.twoPow 7 k
def isCol (w : Nat) (s : BitVec 7) : Bool := (List.range 36).any fun i => decide (i < w) && s == col i
def data (w : Nat) (f : Nat → Bool) (c : BitVec 7) : Nat → Bool := fun i => f i ^^ (decide (i < w) && syn f c == col i)
def fixed (w : Nat) (f : Nat → Bool) (c : BitVec 7) : Bool := isUnit (syn f c) || isCol w (syn f c)
def bad (w : Nat) (f : Nat → Bool) (c : BitVec 7) : Bool := syn f c != 0 && !fixed w f c
/-- What is stored for `f`. -/
def check (f : Nat → Bool) : BitVec 7 := synd col f 36

theorem syn_upset (f e : Nat → Bool) (ec : BitVec 7) : syn (fun i => f i ^^ e i) (check f ^^^ ec) = synd col e 36 ^^^ ec := by
  unfold syn check
  rw [synd_xor, BitVec.xor_comm (synd col f 36), BitVec.xor_assoc, ← BitVec.xor_assoc (synd col f 36)]
  simp

theorem cols_distinct : ∀ i k : Fin 36, (col i == col k) = (i == k) := by decide
theorem cols_not_zero : ∀ i : Fin 36, (0#7 == col i) = false := by decide
theorem units : ∀ j : Fin 7, isUnit (BitVec.twoPow 7 j) = true := by decide
theorem cols_not_units : ∀ (i : Fin 36) (j : Fin 7), (BitVec.twoPow 7 j == col i) = false := by decide

/-- With nothing wrong, a register reads as what was stored. -/
theorem read_right (w : Nat) (hw : w ≤ 36) (f : Nat → Bool) : (∀ i, data w f (check f) i = f i) ∧ bad w f (check f) = false := by
  have h : syn f (check f) = 0#7 := by unfold syn check; simp
  refine ⟨fun i => ?_, by simp [bad, h]⟩
  unfold data; rw [h]
  by_cases hi : i < w
  · have := cols_not_zero ⟨i, by omega⟩; simp only at this; simp [this]
  · simp [hi]

/-- **One upset bit of the data is put right.** -/
theorem one_data_bit (w : Nat) (hw : w ≤ 36) (f : Nat → Bool) (k : Nat) (hk : k < w) :
    (∀ i, data w (fun i => f i ^^ one k i) (check f) i = f i) ∧ bad w (fun i => f i ^^ one k i) (check f) = false := by
  have h : syn (fun i => f i ^^ one k i) (check f) = col k := by
    have := syn_upset f (one k) 0#7
    rw [BitVec.xor_zero, BitVec.xor_zero] at this; rw [this]; exact synd_one ⟨k, by omega⟩
  constructor
  · intro i
    unfold data; rw [h]
    by_cases hi : i < w
    · have := cols_distinct ⟨k, by omega⟩ ⟨i, by omega⟩
      simp only at this
      by_cases e : i = k
      · subst e; simp [one, hi]
      · have e' : (i == k) = false := by simpa using e
        have hne : ((⟨k, by omega⟩ : Fin 36) == ⟨i, by omega⟩) = false := by simp [Fin.ext_iff]; omega
        rw [hne] at this
        simp [one, hi, e', this]
    · have : i ≠ k := by omega
      have e : (i == k) = false := by simpa using this
      simp [one, hi, e]
  · have : isCol w (col k) = true := by
      unfold isCol; rw [List.any_eq_true]; exact ⟨k, by simp; omega, by simp [hk]⟩
    simp [bad, fixed, h, this]

/-- **One upset check bit does no harm.** -/
theorem one_check_bit (w : Nat) (hw : w ≤ 36) (f : Nat → Bool) (j : Fin 7) :
    (∀ i, data w f (check f ^^^ BitVec.twoPow 7 j) i = f i) ∧ bad w f (check f ^^^ BitVec.twoPow 7 j) = false := by
  have h : syn f (check f ^^^ BitVec.twoPow 7 j) = BitVec.twoPow 7 j := by
    unfold syn check; rw [← BitVec.xor_assoc]; simp
  constructor
  · intro i
    unfold data; rw [h]
    by_cases hi : i < w
    · have := cols_not_units ⟨i, by omega⟩ j; simp only at this; simp [this]
    · simp [hi]
  · simp [bad, fixed, h, units j]

/-- The columns of a whole code word: the data bits', then the check bits'. -/
def column (i : Nat) : BitVec 7 := if i < 36 then col i else BitVec.twoPow 7 (i - 36)
theorem two_columns : ∀ a b : Fin 43, a ≠ b → column a ^^^ column b ≠ 0 ∧ isUnit (column a ^^^ column b) = false ∧ isCol 36 (column a ^^^ column b) = false := by decide +kernel

theorem isCol_mono {w : Nat} {s : BitVec 7} (h : isCol 36 s = false) : isCol w s = false := by
  unfold isCol at *
  rw [List.any_eq_false] at *
  intro i hi; have := h i hi; simp at *; intro _; exact this hi

/-- **Two upset bits, wherever they are in the word and its check bits, are always noticed.**  `e` and `ec` are what is wrong; their syndrome is that of bits `a` and `b`. -/
theorem two_bits (w : Nat) (f e : Nat → Bool) (ec : BitVec 7) (a b : Fin 43) (hab : a ≠ b) (he : synd col e 36 ^^^ ec = column a ^^^ column b) :
    bad w (fun i => f i ^^ e i) (check f ^^^ ec) = true := by
  obtain ⟨h1, h2, h3⟩ := two_columns a b hab
  unfold bad fixed; rw [syn_upset, he]
  rw [h2, isCol_mono h3]; simpa using h1

/-! ### Memory words: bits 34:32 are the parities of every third bit of the others (31:0, and 35, here number 32) -/

def mcol (i : Nat) : BitVec 3 := BitVec.twoPow 3 (i % 3)
theorem mem_one : ∀ k : Fin 33, synd mcol (one k) 33 ≠ 0 := by decide
theorem mem_two : ∀ k : Fin 31, synd mcol (fun i => one k i ^^ one (k + 1) i) 33 ≠ 0 := by decide
theorem mem_three : ∀ k : Fin 30, synd mcol (fun i => one k i ^^ one (k + 1) i ^^ one (k + 2) i) 33 ≠ 0 := by decide

/-- **A word with something wrong in it fails its parity**, if the error's own parities are not all even: one bit always (`mem_one`),
and two or three neighbours (`mem_two`, `mem_three`). -/
theorem mem_caught (f e : Nat → Bool) (h : synd mcol e 33 ≠ 0) : synd mcol (fun i => f i ^^ e i) 33 ≠ synd mcol f 33 := by
  rw [synd_xor]; intro c
  apply h
  have := congrArg (synd mcol f 33 ^^^ ·) c
  simpa [← BitVec.xor_assoc] using this
/-- And so does one whose parity bits are wrong. -/
theorem mem_parity_bit (f : Nat → Bool) (ec : BitVec 3) (h : ec ≠ 0) : synd mcol f 33 ≠ synd mcol f 33 ^^^ ec := by
  intro c; apply h
  have := congrArg (synd mcol f 33 ^^^ ·) c
  simpa [← BitVec.xor_assoc] using this.symm

end Protect
