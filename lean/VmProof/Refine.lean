import VmProof.Bytes
/-
The theorems: whatever the specification says the next instruction does, the hardware does.
-/
namespace Vm
variable {code : Code} {size : Nat}

/-- The instructions that take a fixed number of cycles: all but APPTERM, RESTART, C_CALL1 (new strings), C_CALL2 (new arrays, equality of strings) and those that may allocate. -/
def Op.fixed : Op → Bool
  | .appterm | .restart | .grab | .closure | .closurerec | .makeblock | .makeblock1 | .makeblock2 | .makeblock3
  | .atom0 | .atom | .pushatom0 | .pushatom | .ccall1 | .ccall2 => false
  | _ => true

/-- Every instruction, from S_EXEC. -/
theorem exec_ok (s : Spec) (op : Op) (j : Rtl) :
    Does code size (if op.fixed then some 35 else none) s (atExec code s op j) (exec code s op) := by
  cases op with
  | bin b => exact bin_ok s j b
  | cmp c => exact cmp_ok s j c
  | neg => exact neg_ok s j
  | boolnot => exact boolnot_ok s j
  | isint => exact isint_ok s j
  | offsetint => exact offsetint_ok s j
  | const k => exact const_ok s j k
  | constint => exact constint_ok s j
  | pushconst k => exact pushconst_ok s j k
  | pushconstint => exact pushconstint_ok s j
  | branch => exact branch_ok s j
  | branchif => exact branchif_ok s j
  | branchifnot => exact branchifnot_ok s j
  | brcmp c => exact brcmp_ok s j c
  | acc k => exact acc_ok s j k
  | push => exact push_ok s j
  | pushacc k => exact pushacc_ok s j k
  | pop => exact pop_ok s j
  | assign => exact assign_ok s j
  | envacc k => exact envacc_ok s j k
  | pushenvacc k => exact pushenvacc_ok s j k
  | getfield k => exact getfield_ok s j k
  | setfield k => exact setfield_ok s j k
  | offsetclosure k => exact offsetclosure_ok s j k
  | pushoffsetclosure k => exact pushoffsetclosure_ok s j k
  | getglobal => exact getglobal_ok s j
  | pushgetglobal => exact pushgetglobal_ok s j
  | setglobal => exact setglobal_ok s j
  | getglobalfield => exact getglobalfield_ok s j
  | pushgetglobalfield => exact pushgetglobalfield_ok s j
  | push_retaddr => exact push_retaddr_ok s j
  | apply => exact apply_ok s j
  | apply1 => exact apply1_ok s j
  | apply2 => exact apply2_ok s j
  | apply3 => exact apply3_ok s j
  | appterm => exact appterm_ok s j
  | appterm1 => exact appterm1_ok s j
  | appterm2 => exact appterm2_ok s j
  | appterm3 => exact appterm3_ok s j
  | «return» => exact return_ok s j
  | grab => exact grab_ok s j
  | restart => exact restart_ok s j
  | closure => exact closure_ok s j
  | closurerec => exact closurerec_ok s j
  | makeblock => exact makeblock_ok s j
  | makeblock1 => exact makeblock1_ok s j
  | makeblock2 => exact makeblock2_ok s j
  | makeblock3 => exact makeblock3_ok s j
  | atom0 => exact atom0_ok s j
  | atom => exact atom_ok s j
  | pushatom0 => exact pushatom0_ok s j
  | pushatom => exact pushatom_ok s j
  | switch => exact switch_ok s j
  | check_signals => exact check_signals_ok s j
  | pushtrap => exact pushtrap_ok s j
  | poptrap => exact poptrap_ok s j
  | raise => exact raise_ok s j
  | getvect => exact getvect_ok s j
  | setvect => exact setvect_ok s j
  | getbyte => exact getbyte_ok s j
  | setbyte => exact setbyte_ok s j
  | vectlength => exact vectlength_ok s j
  | ccall1 => exact ccall1_ok s j
  | ccall2 => exact ccall2_ok s j
  | ccall3 => exact ccall3_ok s j

/-- One instruction.  If the specification takes `s` to `s'`, the hardware goes from any representation of `s` to one
of `s'`: every register and every word of the stack, the globals and the heap.  Instructions of fixed length take at
most 41 clock cycles. -/
theorem instruction_correct {s s' : Spec} {y : Sys} (h : Ref code s y)
    (hpc : s.pc.toNat < size) (hsp : 256 ≤ s.sp.toNat) (hs : Spec.step code s = .next s') :
    ∃ n, 0 < n ∧ (∀ op, decode ((code s.pc).setWidth 8) = some op → op.fixed = true → n ≤ 41) ∧ Ref code s' (cycles code size n y) ∧
      half (cycles code size n y).vm = half y.vm := by
  simp only [Spec.step] at hs
  split at hs
  · rename_i op hop
    obtain ⟨n1, p1, j, l0, l1, e1, k1⟩ := fetch_ok h hpc hsp hop
    have h2 := exec_ok (code := code) (size := size) s op j
    rw [hs] at h2
    obtain ⟨b, hb, h2⟩ := h2
    obtain ⟨n2, r, p2, l2, e2, h3, k2⟩ := h2 p1
    refine ⟨n1 + n2 + 1, by omega, ?_, ?_, ?_⟩
    · intro op' e hf
      rw [hop] at e; cases e
      have := hb 35 (by rw [if_pos hf]); omega
    · rw [cycles_add, cycles_add, e1, e2]; exact done_ok h3
    · rw [cycles_add, cycles_add, e1, e2]
      obtain ⟨j', rfl⟩ := h3
      exact k2.trans k1
  · cases hs

/-- An exception that no handler is there for: the hardware reaches the halt, with the exception in accu. -/
theorem uncaught_correct {s s' : Spec} {y : Sys} (h : Ref code s y)
    (hpc : s.pc.toNat < size) (hsp : 256 ≤ s.sp.toNat) (hs : Spec.step code s = .uncaught s') :
    ∃ n, At .UNCAUGHT s' (cycles code size n y).vm := by
  simp only [Spec.step] at hs
  split at hs
  · rename_i op hop
    obtain ⟨n1, p1, j, _, _, e1, _⟩ := fetch_ok h hpc hsp hop
    have h2 := exec_ok (code := code) (size := size) s op j
    rw [hs] at h2
    obtain ⟨b, _, h2⟩ := h2
    obtain ⟨n2, r, p2, _, e2, h3, _⟩ := h2 p1
    exact ⟨n1 + n2, by rw [cycles_add, e1, e2]; exact h3⟩
  · cases hs

/-- A full heap: the hardware reaches the collector (S_GC_START) having changed nothing but pc, which is past the operands. -/
theorem heap_full_correct {s : Spec} {y : Sys} (h : Ref code s y)
    (hpc : s.pc.toNat < size) (hsp : 256 ≤ s.sp.toNat) (hs : Spec.step code s = .heapFull) :
    ∃ n pc, At .GC_START { s with pc := pc } (cycles code size n y).vm := by
  simp only [Spec.step] at hs
  split at hs
  · rename_i op hop
    obtain ⟨n1, p1, j, _, _, e1, _⟩ := fetch_ok h hpc hsp hop
    have h2 := exec_ok (code := code) (size := size) s op j
    rw [hs] at h2
    obtain ⟨b, _, h2⟩ := h2
    obtain ⟨n2, r, p2, _, e2, ⟨pc, h3⟩, _⟩ := h2 p1
    exact ⟨n1 + n2, pc, by rw [cycles_add, e1, e2]; exact h3⟩
  · cases hs

/-- A run of the specification: every state on the way is inside the program and above the stack margin. -/
inductive Runs (code : Code) (size : Nat) : Nat → Spec → Spec → Prop
  | refl (s) : Runs code size 0 s s
  | step {k s s' s''} : s.pc.toNat < size → 256 ≤ s.sp.toNat → Spec.step code s = .next s' →
      Runs code size k s' s'' → Runs code size (k + 1) s s''

/-- Whole programs: any number of instructions, until the collector, an exception or a C call is needed. -/
theorem program_correct {k : Nat} {s s' : Spec} (h : Runs code size k s s') :
    ∀ {y : Sys}, Ref code s y → ∃ n, k ≤ n ∧ Ref code s' (cycles code size n y) := by
  induction h with
  | refl => intro y hy; exact ⟨0, Nat.le_refl _, hy⟩
  | step h1 h2 h3 _ ih =>
    intro y hy
    obtain ⟨n, l, _, hn, _⟩ := instruction_correct hy h1 h2 h3
    obtain ⟨m, l', hm⟩ := ih hn
    exact ⟨n + m, by omega, by rw [cycles_add]; exact hm⟩

end Vm
