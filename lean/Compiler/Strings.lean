import Compiler.EmitOk
/- Strings in the machine's heap: OCaml's layout, and what the C primitives make of it. -/
namespace Ml
open Vm
set_option autoImplicit false

/-- Field `i` of the block at `a`. -/
def cellAt (a : BitVec 18) (i : Nat) : BitVec 18 := a + 1 + BitVec.ofNat 18 i

abbrev Bytes := List (BitVec 8)

/-- How many words a string takes: there is always at least one byte of padding. -/
def strWords (s : Bytes) : Nat := s.length / 4 + 1
/-- Byte `j` of the block: the string's; then zeros; and the very last says how many bytes of padding there are before it. -/
def strByte (s : Bytes) (j : Nat) : BitVec 8 := if j < s.length then s.getD j 0 else if j = 4 * strWords s - 1 then BitVec.ofNat 8 (j - s.length) else 0
def strWord (s : Bytes) (i : Nat) : BitVec 32 := strByte s (4 * i + 3) ++ (strByte s (4 * i + 2) ++ (strByte s (4 * i + 1) ++ strByte s (4 * i)))

/-- The block at `a` is the string `s`. -/
structure StrAt (heap : BitVec 18 → Cell) (a : BitVec 18) (s : Bytes) : Prop where
  small : strWords s < 65536
  hdr : heap a = .hdr (BitVec.ofNat 16 (strWords s)) 252#8
  word : ∀ i, i < strWords s → heap (cellAt a i) = .raw (strWord s i)

theorem byte_of (s : Bytes) (i k : Nat) (h : k < 4) : (strWord s i >>> (8 * k)).setWidth 8 = strByte s (4 * i + k) := by
  have parts : ∀ d c b a : BitVec 8, ((d ++ (c ++ (b ++ a)) : BitVec 32) >>> (8 * 0)).setWidth 8 = a ∧ ((d ++ (c ++ (b ++ a)) : BitVec 32) >>> (8 * 1)).setWidth 8 = b ∧
      ((d ++ (c ++ (b ++ a)) : BitVec 32) >>> (8 * 2)).setWidth 8 = c ∧ ((d ++ (c ++ (b ++ a)) : BitVec 32) >>> (8 * 3)).setWidth 8 = d := by
    intro d c b a
    refine ⟨?_, ?_, ?_, ?_⟩ <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj <;>
      simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append, hj, decide_true, Bool.true_and] <;>
      repeat' (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    all_goals (congr 1; omega)
  have := parts (strByte s (4 * i + 3)) (strByte s (4 * i + 2)) (strByte s (4 * i + 1)) (strByte s (4 * i))
  have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hk with rfl | rfl | rfl | rfl
  · exact this.1
  · exact this.2.1
  · exact this.2.2.1
  · exact this.2.2.2

theorem last_byte (s : Bytes) : ((strWord s (strWords s - 1)) >>> 24).toNat = 4 * strWords s - 1 - s.length := by
  have h := byte_of s (strWords s - 1) 3 (by omega)
  have h0 : 0 < strWords s := by unfold strWords; omega
  have h1 : s.length ≤ 4 * strWords s - 1 ∧ 4 * strWords s - 1 < s.length + 4 := by unfold strWords; omega
  rw [show 4 * (strWords s - 1) + 3 = 4 * strWords s - 1 by omega] at h
  unfold strByte at h; rw [if_neg (by omega), if_pos rfl] at h
  have h := congrArg BitVec.toNat h
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h
  have : (strWord s (strWords s - 1) >>> 24).toNat < 2 ^ 8 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; have := (strWord s (strWords s - 1)).isLt; omega
  rw [show 8 * 3 = 24 from rfl] at h
  omega

/-- The words tell strings apart. -/
theorem str_ext {s t : Bytes} (n : strWords s = strWords t) (h : ∀ i, i < strWords s → strWord s i = strWord t i) : s = t := by
  have l : s.length = t.length := by
    have h1 := last_byte s; have h2 := last_byte t
    rw [h _ (by unfold strWords; omega), n, h2] at h1
    have : s.length ≤ 4 * strWords s - 1 := by unfold strWords; omega
    have : t.length ≤ 4 * strWords t - 1 := by unfold strWords; omega
    omega
  refine List.ext_getElem l fun j h1 h2 => ?_
  have hb := byte_of s (j / 4) (j % 4) (by omega)
  rw [h _ (by unfold strWords; omega), byte_of t _ _ (by omega), show 4 * (j / 4) + j % 4 = j by omega] at hb
  unfold strByte at hb; rw [if_pos h1, if_pos h2] at hb
  simpa [List.getD_eq_getElem?_getD, h1, h2] using hb.symm

variable {σ : Spec} {a b : BitVec 18} {s t : Bytes}

theorem size16 (h : strWords s < 65536) : (BitVec.ofNat 16 (strWords s)).toNat = strWords s := by rw [BitVec.toNat_ofNat]; omega

/-- caml_ml_string_length -/
theorem strlen_eq (h : StrAt σ.heap a s) : σ.strlen a = some s.length := by
  have h0 : 0 < strWords s := by unfold strWords; omega
  have hs := h.small
  have e : a + (BitVec.ofNat 16 (strWords s)).setWidth 18 = cellAt a (strWords s - 1) := by
    unfold cellAt; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat, show (1 : BitVec 18).toNat = 1 from rfl]; omega
  have l := last_byte s
  unfold Spec.strlen
  simp only [h.hdr, e, h.word _ (show strWords s - 1 < strWords s by omega), l, size16 hs]
  have : s.length ≤ 4 * strWords s - 1 ∧ 4 * strWords s - 1 < s.length + 4 := by unfold strWords; omega
  have nz : BitVec.ofNat 16 (strWords s) ≠ 0 := fun e => by
    have := congrArg BitVec.toNat e; rw [size16 hs] at this; simp at this; omega
  rw [if_pos ⟨nz, by omega⟩]; congr 1; omega

/-- A character. -/
theorem strget_eq (h : StrAt σ.heap a s) {i : Nat} (hi : i < s.length) : ∃ w, σ.heap (a + 1 + BitVec.ofNat 18 (i / 4)) = .raw w ∧ (w >>> (8 * (i % 4))).setWidth 8 = s[i] := by
  refine ⟨_, h.word (i / 4) (by unfold strWords; omega), ?_⟩
  rw [byte_of _ _ _ (by omega), show 4 * (i / 4) + i % 4 = i by omega]
  unfold strByte; rw [if_pos hi]; simp [List.getD_eq_getElem?_getD, hi]

/-- caml_string_equal: the same number of words, and they are the same. -/
theorem streq_eq (h : StrAt σ.heap a s) (g : StrAt σ.heap b t) (n : strWords s = strWords t) :
    ((List.range (strWords s)).all fun i => (σ.heap (a + 1 + BitVec.ofNat 18 i)).isRaw ∧ (σ.heap (b + 1 + BitVec.ofNat 18 i)).isRaw) = true ∧
    ((List.range (strWords s)).all fun i => σ.heap (a + 1 + BitVec.ofNat 18 i) = σ.heap (b + 1 + BitVec.ofNat 18 i)) = decide (s = t) := by
  have h1 : ∀ i, i < strWords s → σ.heap (a + 1 + BitVec.ofNat 18 i) = .raw (strWord s i) := h.word
  have h2 : ∀ i, i < strWords s → σ.heap (b + 1 + BitVec.ofNat 18 i) = .raw (strWord t i) := fun i hi => g.word i (n ▸ hi)
  constructor
  · simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq]
    intro i hi; rw [h1 i hi, h2 i hi]; exact ⟨rfl, rfl⟩
  · rw [Bool.eq_iff_iff]
    simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq]
    constructor
    · intro q; exact str_ext n fun i hi => by have := q i hi; rw [h1 i hi, h2 i hi] at this; exact Cell.raw.inj this
    · intro e i hi; subst e; rw [h1 i hi, h2 i hi]

theorem words_ne (h : strWords s < 65536) (g : strWords t < 65536) : BitVec.ofNat 16 (strWords s) = BitVec.ofNat 16 (strWords t) ↔ strWords s = strWords t :=
  ⟨fun e => by have := congrArg BitVec.toNat e; rwa [size16 h, size16 g] at this, fun e => by rw [e]⟩

/-! ### A string of zeros, as caml_create_bytes makes it -/

theorem strWords_zero (n : Nat) : strWords (List.replicate n 0#8) = n / 4 + 1 := by unfold strWords; rw [List.length_replicate]
theorem blank_word {n i : Nat} (h : i < n / 4 + 1) : .raw (strWord (List.replicate n 0#8) i) = blankCell n i := by
  have z : ∀ j, strByte (List.replicate n 0#8) j = if j = 4 * (n / 4 + 1) - 1 then BitVec.ofNat 8 (3 - n % 4) else 0 := by
    intro j; unfold strByte; rw [strWords_zero, List.length_replicate]
    by_cases h : j < n
    · rw [if_pos h, if_neg (by omega)]; simp [List.getD_eq_getElem?_getD, h]
    · rw [if_neg h]; split
      · congr 1; omega
      · rfl
  unfold strWord blankCell
  rw [z, z, z, z]
  by_cases e : i = n / 4
  · rw [if_pos e, if_pos (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; rfl
  · rw [if_neg e, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; rfl

/-! ### A byte of a string changed -/

theorem lay_eq {f : BitVec 18 → Cell} (a : BitVec 18) {c : Nat → Cell} : lay f a 1 c a = c 0 := by unfold lay; simp
theorem lay_ne {f : BitVec 18 → Cell} {a x : BitVec 18} {c : Nat → Cell} (h : x ≠ a) : lay f a 1 c x = f x := by
  unfold lay; rw [if_neg]
  intro q
  have q0 : (x - a).toNat = 0 := by omega
  have : x - a = 0 := BitVec.eq_of_toNat_eq (by simpa using q0)
  exact h (by have := congrArg (· + a) this; simpa [BitVec.sub_add_cancel] using this)

theorem strByte_set {s : Bytes} {i j : Nat} {b : BitVec 8} (hi : i < s.length) : strByte (s.set i b) j = if j = i then b else strByte s j := by
  have hw : strWords (s.set i b) = strWords s := by unfold strWords; rw [List.length_set]
  unfold strByte; rw [hw, List.length_set]
  by_cases h : j = i
  · subst h; rw [if_pos hi, if_pos rfl]; simp [List.getD_eq_getElem?_getD, hi]
  · rw [if_neg h]; congr 1
    simp only [List.getD_eq_getElem?_getD, List.getElem?_set]; rw [if_neg (fun e => h e.symm)]
theorem word_same {s : Bytes} {i j : Nat} {b : BitVec 8} (h : j ≠ i / 4) (hi : i < s.length := by assumption) : strWord (s.set i b) j = strWord s j := by
  unfold strWord; rw [strByte_set hi, strByte_set hi, strByte_set hi, strByte_set hi]
  repeat rw [if_neg (by omega)]
/-- Bit `n` of a word is bit `n % 8` of its byte `n / 8`. -/
theorem word_bit (s : Bytes) (i n : Nat) (h : n < 32) : (strWord s i).getLsbD n = (strByte s (4 * i + n / 8)).getLsbD (n % 8) := by
  rw [← byte_of s i (n / 8) (by omega)]
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, show n % 8 < 8 by omega, decide_true, Bool.true_and]
  congr 1; omega
theorem put_word {s : Bytes} {i : Nat} {b : BitVec 8} (hi : i < s.length) : strWord (s.set i b) (i / 4) = putByte (strWord s (i / 4)) (i % 4) b := by
  apply BitVec.eq_of_getLsbD_eq; intro n hn
  rw [word_bit _ _ _ hn, strByte_set hi]
  unfold putByte
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, hn, decide_true, Bool.true_and, BitVec.getLsbD_ofNat]
  have ff : ∀ k, (255 : Nat).testBit k = decide (k < 8) := fun k => by rw [show (255 : Nat) = 2 ^ 8 - 1 from rfl, Nat.testBit_two_pow_sub_one]
  rw [ff]
  by_cases h : 4 * (i / 4) + n / 8 = i
  · rw [if_pos h]
    have e : n = 8 * (i % 4) + n % 8 := by omega
    have e1 : ¬ n < 8 * (i % 4) := by omega
    have e2 : n - 8 * (i % 4) = n % 8 := by omega
    simp only [e1, e2, decide_false, Bool.not_false, Bool.true_and, show n % 8 < 32 by omega, show n % 8 < 8 by omega, decide_true, Bool.not_true, Bool.and_false, Bool.false_or]
  · rw [if_neg h, ← word_bit _ _ _ hn]
    by_cases e1 : n < 8 * (i % 4)
    · simp only [e1, decide_true, Bool.not_true, Bool.false_and, Bool.not_false, Bool.and_true, Bool.or_false]
    · have e2 : ¬ n - 8 * (i % 4) < 8 := by omega
      have e3 : b.getLsbD (n - 8 * (i % 4)) = false := BitVec.getLsbD_of_ge _ _ (by omega)
      simp only [e1, e2, e3, decide_false, Bool.not_false, Bool.and_false, Bool.and_true, Bool.or_false]

end Ml
