import Compiler.EmitOk
/- `comp` only adds to the code: what was settled before it stays as it was. -/
namespace Ml
open Vm St
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option autoImplicit false

/-- Emitting never touches the list of bodies to come. -/
@[simp] theorem emit_pending (s : St) (w : Int) : (s.emit w).pending = s.pending := by
  have fz : ∀ (s : St) (q : Nat), (s.fuse q).pending = s.pending := by
    intro s q; unfold fuse; split
    · split <;> rfl
    · rfl
  have sh : ∀ (s : St) (q : Nat) (a b : Int) (c : Nat), (s.short q a b c).pending = s.pending := by intro s q a b c; unfold short; simp only []; split <;> rfl
  have dn : ∀ (s : St) (q : Nat), (s.done q).pending = s.pending := by
    intro s q; unfold St.done; simp only []
    repeat' split
    all_goals first | rfl | (rw [fz, sh]) | (rw [fz]) | (rw [sh])
  have fn : ∀ s : St, s.finished.pending = s.pending := by
    intro s; unfold finished; repeat' split
    all_goals first | rfl | (rw [dn])
  have up : ∀ s : St, (s.unpop w).pending = s.pending := by intro s; unfold unpop; repeat' split
                                                            all_goals rfl
  unfold St.emit; split
  · rw [fn]
  · simp only []; rw [fn]; exact up s
@[simp] theorem here_pending (s : St) : s.here.pending = s.pending := rfl
@[simp] theorem patch_pending (s : St) (a b : Nat) : (s.patch a b).pending = s.pending := rfl
@[simp] theorem br_pending (s : St) (m : Nat) : (s.br m).pending = s.pending := by simp [br]
@[simp] theorem test_pending (s : St) (m : Nat) : (s.test m).pending = s.pending := by simp [test]
@[simp] theorem bump_pending (s : St) (d : Int) : (s.bump d).pending = s.pending := by simp [bump]

attribute [local irreducible] St.emit

theorem const_ext {s : St} (w : WF s) (v : BitVec 31) : Ext s ((s.emit 103).emit v.toInt) := (load_ok (load_const v) (fun _ _ => rfl) (fun _ _ => rfl) w).1
theorem acc_ext {s : St} (w : WF s) (i : Nat) : Ext s ((s.emit 8).emit i) := (load_ok (load_acc i) (fun _ _ => rfl) (fun _ _ => rfl) w).1
theorem global_ext {s : St} (w : WF s) (k : Nat) : Ext s ((s.emit 53).emit k) := (load_ok (load_global k) (fun _ _ => rfl) (fun _ _ => rfl) w).1
theorem env_ext {s : St} (w : WF s) (k : Nat) : Ext s ((s.emit 25).emit k) := (load_ok (load_env k) (fun _ _ => rfl) (fun _ _ => rfl) w).1
theorem pop_ext {s : St} (w : WF s) (k : Nat) : Ext s ((s.emit 19).emit k) := (pop_state w k).1

theorem op_plain (o : Op2) : Plain (opcode o) ∧ nops (opcode o) = 0 := by
  rcases o with b | c
  · cases b <;> (refine ⟨?_, rfl⟩; simp only [Plain, opcode]; omega)
  · cases c <;> (refine ⟨?_, rfl⟩; simp only [Plain, opcode]; omega)

theorem plain_exn : Plain 89 ∧ Plain 90 ∧ Plain 91 := by simp only [Plain]; omega
theorem plain_br : Plain 86 ∧ Plain 84 ∧ Plain 122 ∧ Plain 123 ∧ Plain 124 ∧ Plain 126 ∧ Plain 127 ∧ Plain 20 ∧ Plain 57 := by
  simp only [Plain]; omega

/-- A patch above what `s` had settled. -/
theorem patch_ext {s t : St} (h : Ext s t) (n : t.tent = none) {a b : Nat} (ha : s.fz ≤ a) : Ext s (t.patch a b) := by
  obtain ⟨w, _, f, _⟩ := patch_wf h.wf n a b
  exact ⟨w, by rw [f]; exact h.le, fun x hx => by simp only [patch]; rw [upd_other (by omega)]; exact h.same x hx, by
    obtain ⟨l, e, g⟩ := h.new; exact ⟨l, e, fun it hi => by rw [f]; exact g it hi⟩⟩

/-- The pieces of an `if` (`m` is BRANCHIFNOT), or of a `try` (it is PUSHTRAP), and what each leaves alone. -/
structure IfParts (s s1 s2 s3 s4 s5 s6 s7 : St) (p1 p2 : Nat) (m : Nat := 86) : Prop where
  c : Ext s s1
  br1 : Adds s1 s2 2 ∧ s2.code s1.cp = m ∧ p1 = s1.cp + 1
  a : Ext s2 s3
  br2 : Adds s3 s4 2 ∧ s4.code s3.cp = (84 : Nat) ∧ p2 = s3.cp + 1
  e5 : s5 = s4.here.patch p1 s4.cp
  b : Ext s5 s6
  e7 : s7 = s6.here.patch p2 s6.cp

theorem IfParts.facts {s s1 s2 s3 s4 s5 s6 s7 : St} {p1 p2 m : Nat} (h : IfParts s s1 s2 s3 s4 s5 s6 s7 p1 p2 m) (h2 : s2.pending = s1.pending) (h4 : s4.pending = s3.pending) :
    WF s5 ∧ s5.tent = none ∧ s5.cp = s3.cp + 2 ∧ s5.fz = s3.cp + 2 ∧ Ext s s7 ∧ s7.tent = none ∧ s7.cp = s6.cp ∧ s7.fz = s6.cp ∧ s6.fz ≤ s6.cp ∧
    s1.fz ≤ s1.cp ∧ s2.fz = s1.cp + 2 ∧ s2.cp = s1.cp + 2 ∧ s2.fz ≤ s3.fz ∧ s3.fz ≤ s3.cp ∧ s5.fz ≤ s6.fz ∧
    (∀ w, w < s1.cp → s7.code w = s1.code w) ∧ s7.code s1.cp = m ∧ s7.code (s1.cp + 1) = ((s3.cp + 2 : Nat) : Int) - (s1.cp + 1 : Nat) ∧
    (∀ w, s2.cp ≤ w → w < s3.cp → s7.code w = s3.code w) ∧ s7.code s3.cp = (84 : Nat) ∧ s7.code (s3.cp + 1) = (s6.cp : Int) - (s3.cp + 1 : Nat) ∧
    (∀ w, s5.fz ≤ w → s7.code w = s6.code w) ∧
    (∃ la lb, s7.pending = lb ++ (la ++ s1.pending) ∧ s3.pending = la ++ s1.pending ∧ s6.pending = lb ++ s3.pending ∧
      (∀ it, it ∈ la → s2.fz ≤ it.pos ∧ it.pos < s3.fz) ∧ ∀ it, it ∈ lb → s5.fz ≤ it.pos) := by
  obtain ⟨c, ⟨A1, k1, rfl⟩, a, ⟨A2, k2, rfl⟩, rfl, b, rfl⟩ := h
  obtain ⟨he4, ht4, hf4⟩ := here_ext A2.ext.wf
  obtain ⟨w5, t5, f5, c5⟩ := patch_wf he4.wf ht4 (s1.cp + 1) s4.cp
  obtain ⟨he6, ht6, hf6⟩ := here_ext b.wf
  obtain ⟨w7, t7, f7, c7⟩ := patch_wf he6.wf ht6 (s3.cp + 1) s6.cp
  have l1 := c.wf.le; have l3 := a.wf.le; have l6 := b.wf.le
  have F2 := A1.fz; have F4 := A2.fz; have C2 := A1.cp; have C4 := A2.cp
  have al := a.le; have bl := b.le
  have hc5 : (s4.here.patch (s1.cp + 1) s4.cp).cp = s3.cp + 2 := by rw [c5]; exact C4
  have hf5 : (s4.here.patch (s1.cp + 1) s4.cp).fz = s3.cp + 2 := by rw [f5, hf4]; exact C4
  have k7 : ∀ w, w ≠ s3.cp + 1 → (s6.here.patch (s3.cp + 1) s6.cp).code w = s6.code w := fun w hw => upd_other hw
  have k5 : ∀ w, w ≠ s1.cp + 1 → (s4.here.patch (s1.cp + 1) s4.cp).code w = s4.code w := fun w hw => upd_other hw
  have k65 : ∀ w, w < s3.cp + 2 → s6.code w = (s4.here.patch (s1.cp + 1) s4.cp).code w := fun w hw => b.same w (by omega)
  have low : ∀ w, w < s1.cp → (s6.here.patch (s3.cp + 1) s6.cp).code w = s1.code w := fun w hw => by
    rw [k7 w (by omega), k65 w (by omega), k5 w (by omega), A2.same w (by omega), a.same w (by omega), A1.same w hw]
  obtain ⟨la, na, ga⟩ := a.new
  obtain ⟨lb, nb, gb⟩ := b.new
  have nb' : s6.pending = lb ++ s3.pending := by rw [nb]; exact congrArg _ h4
  rw [h2] at na
  have cl := c.le
  refine ⟨w5, t5, hc5, hf5, ⟨w7, ?_, fun w hw => ?_, ?_⟩, t7, c7, by rw [f7, hf6], l6, l1, F2, C2, al, l3, bl, low, ?_, ?_, ?_, ?_, ?_, ?_,
    ⟨la, lb, by show s6.pending = _; rw [nb', na], na, nb', ga, fun it hi => (gb it hi).1⟩⟩
  · rw [f7, hf6]; have := c.le; omega
  · rw [low w (by have := c.le; omega), c.same w hw]
  · obtain ⟨lc, nc, gc⟩ := c.new
    refine ⟨lb ++ (la ++ lc), by show s6.pending = _; rw [nb', na, nc]; simp, fun it hi => ?_⟩
    rw [f7, hf6]
    rcases List.mem_append.mp hi with hi | hi
    · have := gb it hi; omega
    · rcases List.mem_append.mp hi with hi | hi
      · have := ga it hi; omega
      · have := gc it hi; omega
  · rw [k7 _ (by omega), k65 _ (by omega), k5 _ (by omega), A2.same _ (by omega), a.same _ (by omega), k1]
  · rw [k7 _ (by omega), k65 _ (by omega)]; simp only [patch, upd_same, C4]
  · intro w h1 h2; rw [k7 w (by omega), k65 w (by omega), k5 w (by omega), A2.same w h2]
  · rw [k7 _ (by omega), k65 _ (by omega), k5 _ (by omega), k2]
  · simp only [patch, upd_same]
  · intro w hw; exact k7 w (by omega)

/-- The pieces of a `while`. -/
structure WhileParts (s s1 s2 s3 s4 s5 s6 : St) (p1 : Nat) : Prop where
  h1 : s1 = s.here
  c : Ext s1 s2
  br1 : Adds s2 s3 2 ∧ s3.code s2.cp = (86 : Nat) ∧ p1 = s2.cp + 1
  b : Ext s3 s4
  br2 : Adds s4 s5 2 ∧ s5.code s4.cp = (84 : Nat)
  h6 : s6 = ((s5.patch (s4.cp + 1) s1.cp).here).patch p1 s5.cp

theorem WhileParts.facts {s s1 s2 s3 s4 s5 s6 : St} {p1 : Nat} (w : WF s) (h : WhileParts s s1 s2 s3 s4 s5 s6 p1) (h3 : s3.pending = s2.pending) (h5 : s5.pending = s4.pending) :
    Ext s s1 ∧ s1.tent = none ∧ s1.fz = s.cp ∧ s1.cp = s.cp ∧ Ext s s6 ∧ s6.tent = none ∧ s6.cp = s4.cp + 2 ∧ s6.fz = s4.cp + 2 ∧
    s.cp ≤ s2.fz ∧ s2.fz ≤ s2.cp ∧ s3.cp = s2.cp + 2 ∧ s3.fz = s2.cp + 2 ∧ s3.fz ≤ s4.fz ∧ s4.fz ≤ s4.cp ∧
    (∀ x, x < s2.cp → s6.code x = s2.code x) ∧ s6.code s2.cp = (86 : Nat) ∧ s6.code (s2.cp + 1) = ((s4.cp + 2 : Nat) : Int) - (s2.cp + 1 : Nat) ∧
    (∀ x, s3.cp ≤ x → x < s4.cp → s6.code x = s4.code x) ∧ s6.code s4.cp = (84 : Nat) ∧ s6.code (s4.cp + 1) = (s.cp : Int) - (s4.cp + 1 : Nat) ∧
    (∃ la lb, s6.pending = lb ++ (la ++ s.pending) ∧ s2.pending = la ++ s.pending ∧ s4.pending = lb ++ s2.pending ∧
      (∀ it, it ∈ la → s1.fz ≤ it.pos ∧ it.pos < s2.fz) ∧ ∀ it, it ∈ lb → s3.fz ≤ it.pos ∧ it.pos < s4.fz) := by
  obtain ⟨rfl, c, ⟨A1, k1, rfl⟩, b, ⟨A2, k2⟩, rfl⟩ := h
  obtain ⟨he, ht, hf⟩ := here_ext w
  obtain ⟨w5, t5, f5, c5⟩ := patch_wf A2.ext.wf A2.tent (s4.cp + 1) s.here.cp
  obtain ⟨he6, ht6, hf6⟩ := here_ext w5
  obtain ⟨w7, t7, f7, c7⟩ := patch_wf he6.wf ht6 (s2.cp + 1) s5.cp
  have l2 := c.wf.le; have l4 := b.wf.le
  have F3 := A1.fz; have F5 := A2.fz; have C3 := A1.cp; have C5 := A2.cp
  have cl := c.le; have bl := b.le
  have hc : s.here.cp = s.cp := rfl
  have k6 : ∀ x, x ≠ s2.cp + 1 → ((s5.patch (s4.cp + 1) s.here.cp).here.patch (s2.cp + 1) s5.cp).code x = (s5.patch (s4.cp + 1) s.here.cp).code x := fun x hx => upd_other hx
  have k5 : ∀ x, x ≠ s4.cp + 1 → (s5.patch (s4.cp + 1) s.here.cp).code x = s5.code x := fun x hx => upd_other hx
  have low : ∀ x, x < s2.cp → ((s5.patch (s4.cp + 1) s.here.cp).here.patch (s2.cp + 1) s5.cp).code x = s2.code x := fun x hx => by
    rw [k6 x (by omega), k5 x (by omega), A2.same x (by omega), b.same x (by omega), A1.same x hx]
  have hf7 : ((s5.patch (s4.cp + 1) s.here.cp).here.patch (s2.cp + 1) s5.cp).fz = s4.cp + 2 := by rw [f7, hf6, c5]; exact C5
  obtain ⟨la, na, ga⟩ := c.new
  obtain ⟨lb, nb, gb⟩ := b.new
  rw [h3] at nb
  have na' : s2.pending = la ++ s.pending := na
  have wl := w.le
  refine ⟨he, ht, hf, rfl, ⟨w7, ?_, fun x hx => ?_, ?_⟩, t7, ?_, hf7, by omega, l2, C3, F3, bl, l4, low, ?_, ?_, ?_, ?_, ?_,
    ⟨la, lb, by show s5.pending = _; rw [h5, nb, na'], na', nb, ga, gb⟩⟩
  · rw [hf7]; have := w.le; omega
  · rw [low x (by have := w.le; omega), c.same x (by have := w.le; omega)]; rfl
  · refine ⟨lb ++ la, by show s5.pending = _; rw [h5, nb, na']; simp, fun it hi => ?_⟩
    rw [hf7]
    rcases List.mem_append.mp hi with hi | hi
    · have := gb it hi; omega
    · have := ga it hi; omega
  · rw [c7]; exact c5.trans C5
  · rw [k6 _ (by omega), k5 _ (by omega), A2.same _ (by omega), b.same _ (by omega), k1]
  · simp only [patch, upd_same]; simp only [C5]
  · intro x h1 h2; rw [k6 x (by omega), k5 x (by omega), A2.same x h2]
  · rw [k6 _ (by omega), k5 _ (by omega), k2]
  · rw [k6 _ (by omega)]; simp only [patch, upd_same, hc]

/-- The pieces of a `for`: s1, both ends pushed; s2, the first test done; s3, its branch, and here(); s4, the body;
s5, the last test; s6, its branch; s7, the step; s8, the branch back; s9, the end. -/
structure ForParts (s1 s2 s3 s4 s5 s6 s7 s8 s9 : St) : Prop where
  t1 : Ext s1 s2
  br1 : ∃ t, Adds s2 t 2 ∧ t.code s2.cp = (86 : Nat) ∧ s3 = t.here
  b : Ext s3 s4
  t2 : Ext s4 s5
  br2 : Adds s5 s6 2 ∧ s6.code s5.cp = (86 : Nat)
  st : Ext s6 s7
  br3 : Adds s7 s8 2 ∧ s8.code s7.cp = (84 : Nat)
  h9 : s9 = (((s8.patch (s7.cp + 1) s3.cp).here).patch (s2.cp + 1) s8.cp).here.patch (s5.cp + 1) s8.cp

theorem ForParts.facts {s1 s2 s3 s4 s5 s6 s7 s8 s9 : St} (h : ForParts s1 s2 s3 s4 s5 s6 s7 s8 s9) (h2 : s3.pending = s1.pending) (h8 : s8.pending = s4.pending) :
    WF s3 ∧ s3.tent = none ∧ s3.cp = s2.cp + 2 ∧ s3.fz = s2.cp + 2 ∧ Ext s1 s9 ∧ s9.tent = none ∧ s9.cp = s7.cp + 2 ∧ s9.fz = s7.cp + 2 ∧
    s2.fz ≤ s2.cp ∧ s3.fz ≤ s4.fz ∧ s4.fz ≤ s5.fz ∧ s5.fz ≤ s5.cp ∧ s6.cp = s5.cp + 2 ∧ s6.fz = s5.cp + 2 ∧ s6.fz ≤ s7.fz ∧ s7.fz ≤ s7.cp ∧
    (∀ x, x < s2.cp → s9.code x = s2.code x) ∧ s9.code s2.cp = (86 : Nat) ∧ s9.code (s2.cp + 1) = ((s7.cp + 2 : Nat) : Int) - (s2.cp + 1 : Nat) ∧
    (∀ x, s3.cp ≤ x → x < s5.cp → s9.code x = s5.code x) ∧ s9.code s5.cp = (86 : Nat) ∧ s9.code (s5.cp + 1) = ((s7.cp + 2 : Nat) : Int) - (s5.cp + 1 : Nat) ∧
    (∀ x, s6.cp ≤ x → x < s7.cp → s9.code x = s7.code x) ∧ s9.code s7.cp = (84 : Nat) ∧ s9.code (s7.cp + 1) = (s3.cp : Int) - (s7.cp + 1 : Nat) ∧
    (∃ l, s9.pending = l ++ s1.pending ∧ s4.pending = l ++ s1.pending ∧ ∀ it, it ∈ l → s3.fz ≤ it.pos ∧ it.pos < s4.fz) := by
  obtain ⟨t1, ⟨t, A1, k1, rfl⟩, b, t2, ⟨A2, k2⟩, st, ⟨A3, k3⟩, rfl⟩ := h
  obtain ⟨he3, ht3, hf3⟩ := here_ext A1.ext.wf
  obtain ⟨wa, ta, fa, ca⟩ := patch_wf A3.ext.wf A3.tent (s7.cp + 1) t.here.cp
  obtain ⟨hea, hta, hfa⟩ := here_ext wa
  obtain ⟨wb, tb, fb, cb⟩ := patch_wf hea.wf hta (s2.cp + 1) s8.cp
  obtain ⟨heb, htb, hfb⟩ := here_ext wb
  obtain ⟨wc, tc, fc, cc⟩ := patch_wf heb.wf htb (s5.cp + 1) s8.cp
  have l2 := t1.wf.le; have l5 := t2.wf.le; have l7 := st.wf.le
  have Fa := A1.fz; have F6 := A2.fz; have F8 := A3.fz; have Ca := A1.cp; have C6 := A2.cp; have C8 := A3.cp
  have bl := b.le; have tl := t2.le; have sl := st.le; have l1 := t1.le
  have hc3 : t.here.cp = s2.cp + 2 := Ca
  have hf3' : t.here.fz = s2.cp + 2 := by rw [hf3]; exact Ca
  generalize hu : ((s8.patch (s7.cp + 1) t.here.cp).here.patch (s2.cp + 1) s8.cp).here.patch (s5.cp + 1) s8.cp = u at *
  have cu : u.cp = s7.cp + 2 := by rw [cc]; exact cb.trans (ca.trans C8)
  have fu : u.fz = s7.cp + 2 := by rw [fc, hfb]; exact cb.trans (ca.trans C8)
  have k : ∀ x, x ≠ s5.cp + 1 → x ≠ s2.cp + 1 → x ≠ s7.cp + 1 → u.code x = s8.code x := fun x h1 h2 h3 => by
    subst hu; simp only [patch, here]; rw [upd_other h1, upd_other h2, upd_other h3]
  have mid : ∀ x, x < s7.cp → s8.code x = s7.code x := A3.same
  have low : ∀ x, x < s5.cp → s8.code x = s5.code x := fun x hx => by rw [mid x (by omega), st.same x (by omega), A2.same x hx]
  have low2 : ∀ x, x < s2.cp + 2 → s5.code x = t.code x := fun x hx => by rw [t2.same x (by omega), b.same x (by omega)]; rfl
  have low' : ∀ x, x < s2.cp → u.code x = s2.code x := fun x hx => by
    rw [k x (by omega) (by omega) (by omega), low x (by omega), low2 x (by omega), A1.same x hx]
  obtain ⟨lb, nb, gb⟩ := b.new
  rw [h2] at nb
  have nu : u.pending = lb ++ s1.pending := by subst hu; show s8.pending = _; rw [h8, nb]
  refine ⟨he3.wf, ht3, hc3, hf3', ⟨wc, by omega, fun x hx => ?_, ⟨lb, nu, fun it hi => by have := gb it hi; omega⟩⟩, tc, cu, fu, l2, bl, tl, l5, C6, F6, sl, l7, low', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨lb, nu, nb, gb⟩⟩
  · rw [low' x (by omega), t1.same x hx]
  · rw [k _ (by omega) (by omega) (by omega), low _ (by omega), low2 _ (by omega), k1]
  · subst hu; simp only [patch, here]; rw [upd_other (by omega), upd_same]; simp only [C8]
  · intro x h1 h2; rw [k x (by omega) (by omega) (by omega), low x h2]
  · rw [k _ (by omega) (by omega) (by omega), mid _ (by omega), st.same _ (by omega), k2]
  · subst hu; simp only [patch, here, upd_same]; simp only [C8]
  · intro x h1 h2; rw [k x (by omega) (by omega) (by omega), mid x h2]
  · rw [k _ (by omega) (by omega) (by omega), k3]
  · subst hu; simp only [patch, here]; rw [upd_other (by omega), upd_other (by omega), upd_same]

theorem test_ext {s : St} (w : WF s) {m : Nat} (h : Plain m) (n : nops m = 0) : Ext s (s.test m) := by
  have a := acc_ext w 0
  have b := (push_ext a.wf).1
  have c := acc_ext b.wf 2
  exact a.trans (b.trans (c.trans (adds0 c.wf h n).1.ext))
theorem bump_ext {s : St} (w : WF s) (d : Int) : Ext s (s.bump d) := by
  have a := acc_ext w 1
  have b := (adds1 a.wf plain_br.2.2.2.2.2.2.1 rfl d).1.ext
  exact a.trans (b.trans (adds1 b.wf plain_br.2.2.2.2.2.2.2.1 rfl 1).1.ext)
theorem br_adds {s : St} (w : WF s) {m : Nat} (h : Plain m) (n : nops m = 1) : Adds s (s.br m) 2 ∧ (s.br m).code s.cp = m :=
  let a := adds_br w h n; ⟨a.1, a.2.1⟩
theorem plain_test (up : Bool) : Plain (if up then 124 else 126) ∧ nops (if up then 124 else 126) = 0 := by
  cases up
  · exact ⟨plain_br.2.2.2.2.2.1, rfl⟩
  · exact ⟨plain_br.2.2.2.2.1, rfl⟩

variable {Γ : Ctx}

/-- How the code for a `for` is put together, given that its body only adds. -/
theorem for_parts {s1 s4 : St} (w : WF s1) (m : Nat) (hm : Plain m ∧ nops m = 0) (d : Int) (b : Ext ((s1.test m).br 86).here s4) :
    ForParts s1 (s1.test m) ((s1.test m).br 86).here s4 (s4.test 122) ((s4.test 122).br 86) (((s4.test 122).br 86).bump d) ((((s4.test 122).br 86).bump d).br 84)
      (((((((s4.test 122).br 86).bump d).br 84).patch ((((s4.test 122).br 86).bump d).cp + 1) ((s1.test m).br 86).here.cp).here.patch ((s1.test m).cp + 1)
        ((((s4.test 122).br 86).bump d).br 84).cp).here.patch ((s4.test 122).cp + 1) ((((s4.test 122).br 86).bump d).br 84).cp) := by
  have e2 := test_ext w hm.1 hm.2
  have a1 := br_adds e2.wf plain_br.1 rfl
  have e5 := test_ext b.wf plain_br.2.2.1 rfl
  have a2 := br_adds e5.wf plain_br.1 rfl
  have e7 := bump_ext a2.1.ext.wf d
  have a3 := br_adds e7.wf plain_br.2.1 rfl
  exact ⟨e2, ⟨_, a1.1, a1.2, rfl⟩, b, e5, a2, e7, a3, rfl⟩

/-! ### Variables, closures, calls -/

theorem compVar_ext {cap env : List String} {x : String} {s t : St} (h : compVar Γ cap env x s = some t) (w : WF s) : Ext s t ∧ t.pending = s.pending := by
  unfold compVar at h; split at h
  · cases h; exact ⟨acc_ext w _, by simp⟩
  · split at h
    · cases h; exact ⟨env_ext w _, by simp⟩
    · split at h
      · cases h; exact ⟨global_ext w _, by simp⟩
      · cases h

theorem pushVars_ext {cap : List String} : ∀ {l env : List String} {s t : St}, pushVars Γ cap env l s = some t → WF s → Ext s t ∧ t.pending = s.pending := by
  intro l
  induction l with
  | nil => intro env s t h w; cases h; exact ⟨⟨w, Nat.le_refl _, fun _ _ => rfl, no_new rfl⟩, rfl⟩
  | cons x r ih =>
    intro env s t h w
    simp only [pushVars, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨s1, h1, h2⟩ := h
    have x1 := compVar_ext h1 w
    have x2 := (push_ext x1.1.wf).1
    have x3 := ih h2 x2.wf
    exact ⟨x1.1.trans (x2.trans x3.1), by rw [x3.2, emit_pending, x1.2]⟩

/-- The parts of a closure's code: the captured variables loaded, then CLOSURE. -/
theorem compFn_parts {cap env ps : List String} {b : Expr} {s t : St} {caps : List String} (h : compFn Γ cap env ps b s = some (t, caps)) :
    caps = captures cap env ps b ∧ ∃ s1 s2, pushVars Γ cap env caps.tail.reverse s = some s1 ∧
      (match caps with | [] => s2 = s1 | first :: _ => compVar Γ cap (List.replicate caps.tail.reverse.length "" ++ env) first s1 = some s2) ∧
      t = s2.clos caps.length (hideDups ps) b caps := by
  unfold compFn at h
  generalize captures cap env ps b = c at h ⊢
  cases c with
  | nil =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨s1, h1, s2, h2, h3, h4⟩ := h
    subst h4; exact ⟨rfl, s1, s2, h1, h2.symm, h3.symm⟩
  | cons f r =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨s1, h1, s2, h2, h3, h4⟩ := h
    subst h4; exact ⟨rfl, s1, s2, h1, h2, h3.symm⟩

theorem compFn_ext {cap env ps : List String} {b : Expr} {s t : St} {caps : List String} (h : compFn Γ cap env ps b s = some (t, caps)) (w : WF s) : Ext s t := by
  obtain ⟨_, s1, s2, h1, h2, rfl⟩ := compFn_parts h
  have x1 := pushVars_ext h1 w
  have x2 : Ext s1 s2 := by
    cases caps with
    | nil => simp only at h2; subst h2; exact ⟨x1.1.wf, Nat.le_refl _, fun _ _ => rfl, no_new rfl⟩
    | cons f r => exact (compVar_ext h2 x1.1.wf).1
  exact x1.1.trans (x2.trans (clos_ok x2.wf _ _ _ _).1)

theorem dummies_ext : ∀ {bs : List (String × List String × Expr)} {env : List String} {s : St}, WF s → Ext s (dummies bs env s).2 ∧ (dummies bs env s).2.pending = s.pending := by
  intro bs
  induction bs with
  | nil => intro env s w; exact ⟨⟨w, Nat.le_refl _, fun _ _ => rfl, no_new rfl⟩, rfl⟩
  | cons d r ih =>
    intro env s w
    have x1 := const_ext w 0
    have x2 := (push_ext x1.wf).1
    have x3 := ih (env := d.1 :: env) x2.wf
    exact ⟨x1.trans (x2.trans x3.1), by rw [show dummies (d :: r) env s = dummies r (d.1 :: env) (((s.emit 103).emit 0).emit 9) from rfl]; exact x3.2.trans (by simp)⟩

theorem plain_calls : Plain 20 ∧ Plain 31 ∧ Plain 32 ∧ Plain 33 ∧ Plain 34 ∧ Plain 35 ∧ Plain 36 ∧ Plain 37 ∧ Plain 38 ∧ Plain 39 ∧ Plain 41 ∧ Plain 42 := by
  simp only [Plain]; omega

theorem build_ext {cap env2 : List String} : ∀ {bs : List (String × List String × Expr)} {made made' : List (String × List String)} {s t : St},
    build Γ cap env2 bs made s = some (made', t) → WF s → Ext s t := by
  intro bs
  induction bs with
  | nil => intro made made' s t h w; cases h; exact ⟨w, Nat.le_refl _, fun _ _ => rfl, no_new rfl⟩
  | cons d r ih =>
    intro made made' s t h w
    obtain ⟨x, ps, b⟩ := d
    simp only [build, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨s1, caps⟩, h1, i, hi, h2⟩ := h
    have x1 := compFn_ext h1 w
    have x2 := (adds1 x1.wf plain_calls.1 rfl i).1.ext
    exact x1.trans (x2.trans (ih h2 x2.wf))

theorem patchOne_ext {env2 names : List String} {x : String} : ∀ {caps : List String} {p : Nat} {s t : St}, patchOne env2 names x caps p s = some t → WF s →
    Ext s t ∧ t.pending = s.pending := by
  intro caps
  induction caps with
  | nil => intro p s t h w; cases h; exact ⟨⟨w, Nat.le_refl _, fun _ _ => rfl, no_new rfl⟩, rfl⟩
  | cons c r ih =>
    intro p s t h w
    simp only [patchOne] at h
    split at h
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨i, hi, j, hj, h⟩ := h
      have x1 := acc_ext w i
      have x2 := (push_ext x1.wf).1
      have x3 := acc_ext x2.wf j
      obtain ⟨n, A, _⟩ := field_adds x3.wf (.inr ⟨rfl, rfl⟩) (2 + p)
      have x4 := ih h A.ext.wf
      exact ⟨x1.trans (x2.trans (x3.trans (A.ext.trans x4.1))), by rw [x4.2]; simp⟩
    · exact ih h w

theorem patchAll_ext {env2 names : List String} : ∀ {made : List (String × List String)} {s t : St}, patchAll env2 names made s = some t → WF s →
    Ext s t ∧ t.pending = s.pending := by
  intro made
  induction made with
  | nil => intro s t h w; cases h; exact ⟨⟨w, Nat.le_refl _, fun _ _ => rfl, no_new rfl⟩, rfl⟩
  | cons d r ih =>
    intro s t h w
    obtain ⟨x, caps⟩ := d
    simp only [patchAll, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨s1, h1, h2⟩ := h
    have x1 := patchOne_ext h1 w
    have x2 := ih h2 x1.1.wf
    exact ⟨x1.1.trans x2.1, by rw [x2.2, x1.2]⟩

theorem compCall_ext {s : St} (w : WF s) (tl : Bool) (n slots : Nat) : Ext s (compCall tl n slots s) ∧ (compCall tl n slots s).pending = s.pending := by
  obtain ⟨_, _, p32, p33, p34, p35, p36, p37, p38, p39, _⟩ := plain_calls
  unfold compCall
  repeat' split
  · exact ⟨(adds1 w p37 rfl _).1.ext, by simp⟩
  · exact ⟨(adds1 w p38 rfl _).1.ext, by simp⟩
  · exact ⟨(adds1 w p39 rfl _).1.ext, by simp⟩
  · exact ⟨(adds2 w p36 (by omega) rfl _ _).1.ext, by simp⟩
  · exact ⟨(adds0 w p33 rfl).1.ext, by simp⟩
  · exact ⟨(adds0 w p34 rfl).1.ext, by simp⟩
  · exact ⟨(adds0 w p35 rfl).1.ext, by simp⟩
  · exact ⟨(adds1 w p32 rfl _).1.ext, by simp⟩

/-- The pieces of a call whose return address is patched at the end. -/
theorem big_ext {s s2 s4 : St} (w : WF s) (h : Ext (s.br 31) s2) (g : Ext s2 s4) :
    Ext s (s4.here.patch (s.cp + 1) s4.here.cp) ∧ (s4.here.patch (s.cp + 1) s4.here.cp).tent = none := by
  have a1 := br_adds w plain_calls.2.1 rfl
  have e := a1.1.ext.trans (h.trans g)
  have x := here_ext e.wf
  have y := patch_ext (e.trans x.1) x.2.1 (a := s.cp + 1) (b := s4.here.cp) (by have := w.le; omega)
  exact ⟨y, (patch_wf x.1.wf x.2.1 _ _).2.1⟩

theorem Ext.refl {s : St} (w : WF s) : Ext s s := ⟨w, Nat.le_refl _, fun _ _ => rfl, no_new rfl⟩

/-! ### Patches of what has been settled already

A `match` leaves branches open, to be patched later.  `ExtX s t X`: `t` comes from `s`, and of what was settled only the words at `X` have changed. -/

structure ExtX (s t : St) (X : Nat → Prop) : Prop where
  wf : WF t
  le : s.fz ≤ t.fz
  same : ∀ w, w < s.fz → ¬ X w → t.code w = s.code w
  new : ∃ l, t.pending = l ++ s.pending ∧ ∀ it, it ∈ l → s.fz ≤ it.pos ∧ it.pos < t.fz

theorem Ext.x {s t : St} (h : Ext s t) (X : Nat → Prop) : ExtX s t X := ⟨h.wf, h.le, fun w hw _ => h.same w hw, h.new⟩
theorem ExtX.trans {s t u : St} {X : Nat → Prop} (h : ExtX s t X) (g : ExtX t u X) : ExtX s u X :=
  ⟨g.wf, Nat.le_trans h.le g.le, fun w hw hx => by rw [g.same w (Nat.lt_of_lt_of_le hw h.le) hx, h.same w hw hx], by
    obtain ⟨l, e, a⟩ := h.new; obtain ⟨l', e', a'⟩ := g.new
    refine ⟨l' ++ l, by rw [e', e, List.append_assoc], fun it hi => ?_⟩
    have := h.le; have := g.le
    rcases List.mem_append.mp hi with hi | hi
    · have := a' it hi; omega
    · have := a it hi; omega⟩
theorem ExtX.ext {s t : St} {X : Nat → Prop} (h : ExtX s t X) (hX : ∀ x, X x → s.fz ≤ x) : Ext s t := ⟨h.wf, h.le, fun w hw => h.same w hw fun hx => by have := hX w hx; omega, h.new⟩

/-- Changing words of the code, where nothing can be taken back. -/
theorem recode_wf {s : St} (w : WF s) (t : s.tent = none) (c : Nat → Int) : WF { s with code := c } ∧ ({ s with code := c } : St).tent = none ∧ ({ s with code := c } : St).fz = s.fz := by
  have t' : ({ s with code := c } : St).tent = none := t
  have f' : ({ s with code := c } : St).fz = s.fz := by rw [St.fz, St.fz, t, t']
  refine ⟨⟨w.pend, w.ret, w.bar, fun h o => ?_, fun h o => ?_, w.keep rfl (by rw [f']; exact Nat.le_refl _), w.uniq⟩, t', f'⟩
  · obtain ⟨q, l, _⟩ := w.push h o
    have h' : s.barrier ≠ some s.cp := h; have o' : s.op = 9 := o
    simp [St.tent, h', o', l] at t
  · obtain ⟨q, k, l, _⟩ := w.pop h o
    have h' : s.barrier ≠ some s.cp := h; have o' : s.op = 19 := o
    simp [St.tent, h', o', l] at t

/-- `t` is `s` but for words of the code, at `X`. -/
structure Recode (s t : St) (X : Nat → Prop) : Prop where
  ex : ExtX s t X
  tent : t.tent = none
  fz : t.fz = s.fz
  cp : t.cp = s.cp
  pend : t.pending = s.pending
  same : ∀ w, ¬ X w → t.code w = s.code w

theorem Recode.of {s t : St} {X : Nat → Prop} (w : WF s) (n : s.tent = none) (e : t = { s with code := t.code }) (h : ∀ w, ¬ X w → t.code w = s.code w) : Recode s t X := by
  obtain ⟨a, b, c⟩ := recode_wf w n t.code
  rw [← e] at a b c
  exact ⟨⟨a, by rw [c]; exact Nat.le_refl _, fun x _ hx => h x hx, no_new (by rw [e])⟩, b, c, by rw [e], by rw [e], h⟩

/-- Each of these places leads to its target. -/
def patchTo {α : Type} (pos tgt : α → Nat) (l : List α) (s : St) : St := l.foldl (fun s q => s.patch (pos q) (tgt q)) s
theorem patchTo_code {α : Type} (pos tgt : α → Nat) : ∀ (l : List α) (s : St), patchTo pos tgt l s = { s with code := (patchTo pos tgt l s).code } ∧
    (∀ w, (∀ q, q ∈ l → pos q ≠ w) → (patchTo pos tgt l s).code w = s.code w) ∧
    ((l.map pos).Nodup → ∀ q, q ∈ l → (patchTo pos tgt l s).code (pos q) = (tgt q : Int) - pos q)
  | [], s => ⟨rfl, fun _ _ => rfl, fun _ q h => by cases h⟩
  | a :: l, s => by
    obtain ⟨h1, h2, h3⟩ := patchTo_code pos tgt l (s.patch (pos a) (tgt a))
    have e : patchTo pos tgt (a :: l) s = patchTo pos tgt l (s.patch (pos a) (tgt a)) := rfl
    rw [e]
    refine ⟨h1, fun w hw => ?_, fun nd q hq => ?_⟩
    · rw [h2 w fun q hq => hw q (List.mem_cons_of_mem _ hq)]; exact upd_other (hw a (List.mem_cons_self ..)).symm
    · rw [List.map_cons, List.nodup_cons] at nd
      rcases List.mem_cons.1 hq with rfl | hq
      · rw [h2 _ fun r hr e => nd.1 (List.mem_map.2 ⟨r, hr, e⟩)]; exact upd_same
      · exact h3 nd.2 q hq
theorem patches_code (l : List Nat) (t : Nat) (s : St) : patches l t s = { s with code := (patches l t s).code } ∧ (∀ w, w ∉ l → (patches l t s).code w = s.code w) ∧
    ∀ a, a ∈ l → (patches l t s).code a = (t : Int) - a := by
  have h := patchTo_code (fun a : Nat => a) (fun _ => t) l s
  refine ⟨h.1, fun w hw => h.2.1 w fun q hq e => hw (e ▸ hq), ?_⟩
  clear h
  induction l generalizing s with
  | nil => intro a h; cases h
  | cons b l ih =>
    intro a ha
    have e : patches (b :: l) t s = patches l t (s.patch b t) := rfl
    rw [e]
    by_cases m : a ∈ l
    · exact ih _ a m
    · have : a = b := (List.mem_cons.1 ha).resolve_right m
      subst this
      have h := (patchTo_code (fun a : Nat => a) (fun _ => t) l (s.patch a t)).2.1 a fun q hq e => m (e ▸ hq)
      exact h.trans upd_same

theorem patches_ok {s : St} (w : WF s) (n : s.tent = none) (l : List Nat) (t : Nat) : Recode s (patches l t s) (· ∈ l) ∧ ∀ a, a ∈ l → (patches l t s).code a = (t : Int) - a :=
  let h := patches_code l t s; ⟨.of w n h.1 h.2.1, h.2.2⟩
theorem patchTo_ok {α : Type} (pos tgt : α → Nat) {s : St} (w : WF s) (n : s.tent = none) (l : List α) :
    Recode s (patchTo pos tgt l s) (fun x => ∃ q, q ∈ l ∧ pos q = x) ∧ ((l.map pos).Nodup → ∀ q, q ∈ l → (patchTo pos tgt l s).code (pos q) = (tgt q : Int) - pos q) :=
  let h := patchTo_code pos tgt l s; ⟨.of w n h.1 fun x hx => h.2.1 x fun q hq e => hx ⟨q, hq, e⟩, h.2.2⟩

theorem fill_code (base : Nat) (f : Nat → Nat) : ∀ (n k : Nat) (s : St), fill base f k n s = { s with code := (fill base f k n s).code } ∧
    (∀ w, ¬ (base + k ≤ w ∧ w < base + k + n) → (fill base f k n s).code w = s.code w) ∧ ∀ j, k ≤ j → j < k + n → (fill base f k n s).code (base + j) = (f j : Int) - base
  | 0, k, s => ⟨rfl, fun _ _ => rfl, fun j h1 h2 => by omega⟩
  | n + 1, k, s => by
    obtain ⟨h1, h2, h3⟩ := fill_code base f n (k + 1) { s with code := upd s.code (base + k) (f k - base : Int) }
    have e : fill base f k (n + 1) s = fill base f (k + 1) n { s with code := upd s.code (base + k) (f k - base : Int) } := rfl
    rw [e]
    refine ⟨h1, fun w hw => ?_, fun j a b => ?_⟩
    · rw [h2 w (by omega)]; exact upd_other (by omega)
    · by_cases c : j = k
      · subst c; rw [h2 _ (by omega)]; exact upd_same
      · exact h3 j (by omega) (by omega)
theorem fill_ok {s : St} (w : WF s) (t : s.tent = none) (base : Nat) (f : Nat → Nat) (n : Nat) :
    Recode s (fill base f 0 n s) (fun x => base ≤ x ∧ x < base + n) ∧ ∀ j, j < n → (fill base f 0 n s).code (base + j) = (f j : Int) - base :=
  let h := fill_code base f n 0 s; ⟨.of w t h.1 fun x hx => h.2.1 x (by simpa using hx), fun j hj => h.2.2 j (Nat.zero_le _) (by omega)⟩

/-! ### Blocks -/

theorem mk_adds {s : St} (w : WF s) {n : Nat} (h : 0 < n) (tag : Nat) : ∃ k, Adds s (mkBlock n tag s) k ∧ (mkBlock n tag s).pending = s.pending ∧
    ((n ≤ 3 ∧ k = 2 ∧ (mkBlock n tag s).code s.cp = (62 + n : Nat) ∧ (mkBlock n tag s).code (s.cp + 1) = tag) ∨
     (k = 3 ∧ (mkBlock n tag s).code s.cp = (62 : Nat) ∧ (mkBlock n tag s).code (s.cp + 1) = n ∧ (mkBlock n tag s).code (s.cp + 2) = tag)) := by
  unfold mkBlock
  by_cases c : n ≤ 3
  · rw [if_pos c]
    have A := adds1 (m := 62 + n) w (by simp only [Plain]; omega) (by have : n = 1 ∨ n = 2 ∨ n = 3 := by omega
                                                                      rcases this with rfl | rfl | rfl <;> rfl) tag
    exact ⟨2, A.1, by simp, .inl ⟨c, rfl, A.2.1, A.2.2⟩⟩
  · rw [if_neg c]
    have A := adds2 (m := 62) w (by simp only [Plain]; omega) (by omega) rfl n tag
    exact ⟨3, A.1, by simp, .inr ⟨rfl, A.2.1, A.2.2.1, A.2.2.2⟩⟩

/-- A part of a block only adds. -/
def PartExt (p : Part) : Prop := ∀ i s t, p i s = some t → WF s → Ext s t

theorem pushParts_ext : ∀ {ps : List Part} {s t : St}, (∀ p, p ∈ ps → PartExt p) → pushParts ps s = some t → WF s → Ext s t
  | [], s, t, _, h, w => by cases h; exact .refl w
  | p :: r, s, t, a, h, w => by
    simp only [pushParts, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨s1, h1, s2, h2, h3⟩ := h; cases h3
    have x1 := pushParts_ext (fun p hp => a p (List.mem_cons_of_mem _ hp)) h1 w
    have x2 := a p (List.mem_cons_self ..) _ _ _ h2 x1.wf
    exact x1.trans (x2.trans (push_ext x2.wf).1)
theorem plain_prim : Plain 58 ∧ Plain 79 ∧ Plain 82 ∧ Plain 83 := by simp only [Plain]; omega

theorem prim_adds {s : St} (w : WF s) (p : Prim) (ne : p ≠ .same) : ∃ k, Adds s (primCode p s) k ∧ (primCode p s).pending = s.pending ∧
    ((∃ m, p.one = some m ∧ k = 1 ∧ (primCode p s).code s.cp = (m : Nat)) ∨
     (p.one = none ∧ k = 2 ∧ (primCode p s).code s.cp = (92 + p.arity : Nat) ∧ (primCode p s).code (s.cp + 1) = p.num)) := by
  unfold primCode
  cases c : p.one with
  | some m =>
    have A := adds0 (m := m) w (by cases p <;> cases c <;> simp only [plain_prim]) (by cases p <;> cases c <;> rfl)
    exact ⟨1, A.1, by simp, .inl ⟨m, rfl, rfl, A.2⟩⟩
  | none =>
    simp only [if_neg ne]
    have A := adds1 (m := 92 + p.arity) w (by cases p <;> simp only [Plain, Prim.arity] <;> omega) (by cases p <;> rfl) p.num
    exact ⟨2, A.1, by simp, .inr ⟨trivial, rfl, A.2.1, A.2.2⟩⟩
theorem primCode_same (s : St) : primCode .same s = s := rfl

theorem primParts_ext {ps : List Part} {q : Prim} {s t : St} (a : ∀ p, p ∈ ps → PartExt p) (h : primParts q ps s = some t) (w : WF s) : Ext s t := by
  cases ps with
  | nil => cases h
  | cons p r =>
    simp only [primParts, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨s1, h1, s2, h2, h3⟩ := h; cases h3
    have x1 := pushParts_ext (fun p hp => a p (List.mem_cons_of_mem _ hp)) h1 w
    have x2 := a p (List.mem_cons_self ..) _ _ _ h2 x1.wf
    by_cases e : q = .same
    · subst e; exact x1.trans x2
    obtain ⟨k, A, _⟩ := prim_adds x2.wf q e
    exact x1.trans (x2.trans A.ext)

theorem blockParts_ext {ps : List Part} {tag : Nat} {s t : St} (a : ∀ p, p ∈ ps → PartExt p) (h : blockParts tag ps s = some t) (w : WF s) : Ext s t := by
  cases ps with
  | nil => cases h; exact const_ext w 0
  | cons p r =>
    simp only [blockParts, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨s1, h1, s2, h2, h3⟩ := h; cases h3
    have x1 := pushParts_ext (fun p hp => a p (List.mem_cons_of_mem _ hp)) h1 w
    have x2 := a p (List.mem_cons_self ..) _ _ _ h2 x1.wf
    obtain ⟨k, A, _⟩ := mk_adds x2.wf (Nat.succ_pos r.length) tag
    exact x1.trans (x2.trans A.ext)

/-- Two lists of the same length, item by item. -/
inductive Zip {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | nil : Zip R [] []
  | cons {a b l m} : R a b → Zip R l m → Zip R (a :: l) (b :: m)

/-- What inOrder picks for each name. -/
theorem inOrder_spec {α : Type} {fs : List (String × α)} {d : String → Option α} : ∀ {names : List String} {ps : List α}, inOrder fs d names = some ps →
    Zip (fun f p => fs.lookup f = some p ∨ (fs.lookup f = none ∧ d f = some p)) names ps
  | [], ps, h => by simp [inOrder] at h; subst h; exact .nil
  | f :: r, ps, h => by
    simp only [inOrder, List.mapM_cons, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨p, h1, q, h2, rfl⟩ := h
    refine Zip.cons ?_ (inOrder_spec h2)
    split at h1
    · next x e => cases h1; exact .inl e
    · next e => exact .inr ⟨e, h1⟩
theorem lookup_mem {α : Type} {f : String} {p : α} : ∀ {fs : List (String × α)}, fs.lookup f = some p → (f, p) ∈ fs
  | [], h => by cases h
  | (g, q) :: r, h => by
    simp only [List.lookup] at h
    split at h
    · next e => cases h; rw [show f = g by simpa using e]; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (lookup_mem h)
theorem inOrder_all {α : Type} {fs : List (String × α)} {d : String → Option α} {Q : α → Prop} {names : List String} {ps : List α} (h : inOrder fs d names = some ps)
    (h1 : ∀ f p, (f, p) ∈ fs → Q p) (h2 : ∀ f p, d f = some p → Q p) : ∀ p, p ∈ ps → Q p := by
  have := inOrder_spec h
  clear h
  induction this with
  | nil => intro p h; cases h
  | cons a _ ih =>
    intro p hp
    rcases List.mem_cons.1 hp with rfl | hp
    · exact a.elim (fun a => h1 _ _ (lookup_mem a)) fun a => h2 _ _ a.2
    · exact ih p hp

/-! ### Patterns -/

theorem getfield_ext {s : St} (w : WF s) (i : Nat) : Ext s ((s.emit 71).emit i) := by obtain ⟨n, A, _⟩ := field_adds w (.inl ⟨rfl, rfl⟩) i; exact A.ext
theorem gets_ext : ∀ {path : List Nat} {s : St}, WF s → Ext s (path.foldl (fun (s : St) (i : Nat) => (s.emit 71).emit i) s) ∧ (path.foldl (fun (s : St) (i : Nat) => (s.emit 71).emit i) s).pending = s.pending
  | [], s, w => ⟨.refl w, rfl⟩
  | i :: r, s, w => by
    have x1 := getfield_ext w i
    have x2 := gets_ext (path := r) x1.wf
    exact ⟨x1.trans x2.1, x2.2.trans (by simp)⟩
theorem path_ext {s : St} (w : WF s) (d : Nat) (path : List Nat) : Ext s (compPath d path s) ∧ (compPath d path s).pending = s.pending := by
  have x1 := acc_ext w d
  have x2 := gets_ext (path := path) x1.wf
  exact ⟨x1.trans x2.1, x2.2.trans (by simp)⟩

theorem testConst_ext {s : St} (w : WF s) (path : List Nat) (n : BitVec 31) : Ext s (testConst path n.toInt s) ∧ (testConst path n.toInt s).pending = s.pending ∧ (testConst path n.toInt s).tent = none := by
  have x1 := path_ext w 0 path
  have x2 := (push_ext x1.1.wf).1
  have x3 := const_ext x2.wf n
  have x4 := adds0 (m := 121) x3.wf (by simp only [Plain]; omega) rfl
  exact ⟨x1.1.trans (x2.trans (x3.trans x4.1.ext)), by simp [testConst, x1.2], x4.1.tent⟩

/-- What compTest has done: the branches that it has left open are among what it has emitted. -/
structure TestOut (s t : St) (fails fails' : List Nat) : Prop where
  ext : Ext s t
  pend : t.pending = s.pending
  new : ∃ l, fails' = l ++ fails ∧ l.Nodup ∧ ∀ a, a ∈ l → s.fz ≤ a ∧ a < t.fz
theorem TestOut.refl {s : St} (w : WF s) (fails : List Nat) : TestOut s s fails fails := ⟨.refl w, rfl, [], rfl, List.nodup_nil, fun _ h => by cases h⟩
theorem TestOut.trans {s t u : St} {a b c : List Nat} (h : TestOut s t a b) (g : TestOut t u b c) : TestOut s u a c := by
  obtain ⟨l, e, n, r⟩ := h.new; obtain ⟨l', e', n', r'⟩ := g.new
  have := h.ext.le; have := g.ext.le
  refine ⟨h.ext.trans g.ext, g.pend.trans h.pend, l' ++ l, by rw [e', e, List.append_assoc], List.nodup_append.2 ⟨n', n, fun x hx y hy e => ?_⟩, fun x hx => ?_⟩
  · have := r' x hx; have := r y hy; omega
  · rcases List.mem_append.1 hx with hx | hx
    · have := r' x hx; omega
    · have := r x hx; omega
theorem TestOut.br {s u : St} (h : Ext s u) (p : u.pending = s.pending) (n : u.tent = none) (fails : List Nat) : TestOut s (u.br 86) fails ((u.cp + 1) :: fails) := by
  have a := br_adds h.wf plain_br.1 rfl
  have l := h.le
  have := h.wf.le
  refine ⟨h.trans a.1.ext, by simp [p], [u.cp + 1], rfl, by simp, fun x hx => ?_⟩
  rw [List.mem_singleton.1 hx, a.1.fz]; omega

/-- The pieces of the test for a constructor. -/
structure ConParts (s : St) (path : List Nat) (k : Ctor) (s0 s1 s2 s3 : St) : Prop where
  e0 : s0 = compPath 0 path s
  e1 : s1 = switch k.consts k.blocks s0
  e2 : s2 = (s1.here.br 84).here
  e3 : s3 = fill (s1.cp - (k.consts + k.blocks)) (fun j => if j = (if k.arity = 0 then k.idx else k.consts + k.idx) then s2.cp else s1.cp) 0 (k.consts + k.blocks) s2

theorem ConParts.facts {s s0 s1 s2 s3 : St} {path : List Nat} {k : Ctor} (w : WF s) (h : ConParts s path k s0 s1 s2 s3) :
    Ext s s0 ∧ s1.cp = s0.cp + 2 + (k.consts + k.blocks) ∧ s2.cp = s1.cp + 2 ∧ s3.cp = s1.cp + 2 ∧ s3.fz = s1.cp + 2 ∧ s3.tent = none ∧ Ext s0 s3 ∧ s3.pending = s.pending ∧ s0.pending = s.pending ∧
    s3.code s0.cp = (87 : Nat) ∧ s3.code (s0.cp + 1) = (k.consts + k.blocks * 65536 : Nat) ∧
    (∀ j, j < k.consts + k.blocks → s3.code (s0.cp + 2 + j) = ((if j = (if k.arity = 0 then k.idx else k.consts + k.idx) then s1.cp + 2 else s1.cp : Nat) : Int) - (s0.cp + 2 : Nat)) ∧
    s3.code s1.cp = (84 : Nat) ∧ (∀ x, x < s0.cp → s3.code x = s0.code x) := by
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h
  have x0 := path_ext w 0 path
  obtain ⟨A, c1, c2, pe⟩ := switch_ok x0.1.wf k.consts k.blocks k.small.1
  generalize compPath 0 path s = s0 at *
  generalize switch k.consts k.blocks s0 = s1 at *
  have x1 := here_ext A.ext.wf
  have a := br_adds x1.1.wf plain_br.2.1 rfl
  have x2 := here_ext a.1.ext.wf
  have cp1 : s1.cp = s0.cp + 2 + (k.consts + k.blocks) := A.cp.trans (by omega)
  have cp2 : (s1.here.br 84).here.cp = s1.cp + 2 := a.1.cp
  have hb : s1.cp - (k.consts + k.blocks) = s0.cp + 2 := by omega
  rw [hb]
  obtain ⟨R, v⟩ := fill_ok x2.1.wf x2.2.1 (s0.cp + 2) (fun j => if j = (if k.arity = 0 then k.idx else k.consts + k.idx) then (s1.here.br 84).here.cp else s1.cp) (k.consts + k.blocks)
  generalize fill (s0.cp + 2) (fun j => if j = (if k.arity = 0 then k.idx else k.consts + k.idx) then (s1.here.br 84).here.cp else s1.cp) 0 (k.consts + k.blocks) (s1.here.br 84).here = s3 at *
  have f3 : s3.fz = s1.cp + 2 := by rw [R.fz, x2.2.2]; exact a.1.cp
  have wl := x0.1.wf.le
  have k2 : ∀ x, x < s1.cp → (s1.here.br 84).here.code x = s1.code x := fun x hx => a.1.same x hx
  have k3 : ∀ x, x < s0.cp + 2 → s3.code x = s1.code x := fun x hx => by rw [R.same x (by omega), k2 x (by omega)]
  have e03 : ExtX s0 s3 (fun x => s0.cp + 2 ≤ x ∧ x < s0.cp + 2 + (k.consts + k.blocks)) := ((A.ext.trans (x1.1.trans (a.1.ext.trans x2.1))).x _).trans R.ex
  refine ⟨x0.1, cp1, cp2, by rw [R.cp]; exact cp2, f3, R.tent, e03.ext fun x hx => by omega, by rw [R.pend]; show (s1.here.br 84).pending = _; rw [br_pending]; exact pe.trans x0.2, x0.2,
    by rw [k3 _ (by omega), c1], by rw [k3 _ (by omega), c2], fun j hj => ?_, ?_, fun x hx => by rw [k3 x (by omega), A.same x hx]⟩
  · rw [v j hj, cp2]
  · rw [R.same _ (by omega)]; exact a.2

mutual
theorem compTest_ext : ∀ (p : Pat) {path : List Nat} {s t : St} {fails fails' : List Nat}, compTest Γ path p (s, fails) = some (t, fails') → WF s → TestOut s t fails fails'
  | .wild, path, s, t, fails, fails', h, w => by simp only [compTest] at h; cases h; exact .refl w _
  | .var x, path, s, t, fails, fails', h, w => by simp only [compTest] at h; cases h; exact .refl w _
  | .int n, path, s, t, fails, fails', h, w => by
    simp only [compTest] at h; cases h
    have x := testConst_ext w path n
    exact .br x.1 x.2.1 x.2.2 _
  | .bool b, path, s, t, fails, fails', h, w => by
    simp only [compTest] at h; cases h
    have x := testConst_ext w path (if b then 1 else 0)
    rw [show (if b then (1 : BitVec 31) else 0).toInt = if b then 1 else 0 by cases b <;> rfl] at x
    exact .br x.1 x.2.1 x.2.2 _
  | .recd fs, path, s, t, fails, fails', h, w => by simp only [compTest] at h; exact testRec_ext fs h w
  | .tuple ps, path, s, t, fails, fails', h, w => by simp only [compTest] at h; exact testAll_ext ps h w
  | .con c ps, path, s, t, fails, fails', h, w => by
    simp only [compTest] at h
    split at h
    · cases h
    next k hk =>
    have F := ConParts.facts w (k := k) (path := path) ⟨rfl, rfl, rfl, rfl⟩
    obtain ⟨x0, c1, c2, c3, f3, t3, x3, p3, p0, _⟩ := F
    have l0 := x0.le; have l1 := x0.wf.le
    have T : TestOut s _ fails _ := ⟨x0.trans x3, p3, [(switch k.consts k.blocks (compPath 0 path s)).cp + 1], rfl, by simp, fun x hx => by rw [List.mem_singleton.1 hx, f3]; omega⟩
    by_cases ha : k.arity = 0
    · simp only [if_pos ha] at h T; cases h; exact T
    · simp only [if_neg ha] at h T x3; exact T.trans (testAll_ext ps h x3.wf)
theorem testAll_ext : ∀ (ps : List Pat) {path : List Nat} {i : Nat} {s t : St} {fails fails' : List Nat}, testAll Γ path ps i (s, fails) = some (t, fails') → WF s → TestOut s t fails fails'
  | [], path, i, s, t, fails, fails', h, w => by simp only [testAll] at h; cases h; exact .refl w _
  | p :: r, path, i, s, t, fails, fails', h, w => by
    simp only [testAll, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨s1, f1⟩, h1, h2⟩ := h
    have x1 := compTest_ext p h1 w
    exact x1.trans (testAll_ext r h2 x1.ext.wf)
theorem testRec_ext : ∀ (fs : List (String × Pat)) {path : List Nat} {s t : St} {fails fails' : List Nat}, testRec Γ path fs (s, fails) = some (t, fails') → WF s → TestOut s t fails fails'
  | [], path, s, t, fails, fails', h, w => by simp only [testRec] at h; cases h; exact .refl w _
  | (f, p) :: r, path, s, t, fails, fails', h, w => by
    simp only [testRec] at h
    split at h
    · cases h
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨⟨s1, f1⟩, h1, h2⟩ := h
      have x1 := compTest_ext p h1 w
      exact x1.trans (testRec_ext r h2 x1.ext.wf)
end

mutual
theorem compBind_ext : ∀ (p : Pat) {path : List Nat} {env env' : List String} {n n' : Nat} {s t : St}, compBind Γ path p (env, n, s) = some (env', n', t) → WF s → Ext s t ∧ t.pending = s.pending
  | .wild, path, env, env', n, n', s, t, h, w => by simp only [compBind] at h; cases h; exact ⟨.refl w, rfl⟩
  | .int _, path, env, env', n, n', s, t, h, w => by simp only [compBind] at h; cases h; exact ⟨.refl w, rfl⟩
  | .bool _, path, env, env', n, n', s, t, h, w => by simp only [compBind] at h; cases h; exact ⟨.refl w, rfl⟩
  | .var x, path, env, env', n, n', s, t, h, w => by
    simp only [compBind] at h; cases h
    have x1 := path_ext w n path
    exact ⟨x1.1.trans (push_ext x1.1.wf).1, by simp [x1.2]⟩
  | .tuple ps, path, env, env', n, n', s, t, h, w => by simp only [compBind] at h; exact bindAll_ext ps h w
  | .con _ ps, path, env, env', n, n', s, t, h, w => by simp only [compBind] at h; exact bindAll_ext ps h w
  | .recd fs, path, env, env', n, n', s, t, h, w => by simp only [compBind] at h; exact bindRec_ext fs h w
theorem bindAll_ext : ∀ (ps : List Pat) {path : List Nat} {i : Nat} {env env' : List String} {n n' : Nat} {s t : St}, bindAll Γ path ps i (env, n, s) = some (env', n', t) → WF s → Ext s t ∧ t.pending = s.pending
  | [], path, i, env, env', n, n', s, t, h, w => by simp only [bindAll] at h; cases h; exact ⟨.refl w, rfl⟩
  | p :: r, path, i, env, env', n, n', s, t, h, w => by
    simp only [bindAll, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨e1, n1, s1⟩, h1, h2⟩ := h
    have x1 := compBind_ext p h1 w
    have x2 := bindAll_ext r h2 x1.1.wf
    exact ⟨x1.1.trans x2.1, x2.2.trans x1.2⟩
theorem bindRec_ext : ∀ (fs : List (String × Pat)) {path : List Nat} {env env' : List String} {n n' : Nat} {s t : St}, bindRec Γ path fs (env, n, s) = some (env', n', t) → WF s → Ext s t ∧ t.pending = s.pending
  | [], path, env, env', n, n', s, t, h, w => by simp only [bindRec] at h; cases h; exact ⟨.refl w, rfl⟩
  | (f, p) :: r, path, env, env', n, n', s, t, h, w => by
    simp only [bindRec] at h
    split at h
    · cases h
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨⟨e1, n1, s1⟩, h1, h2⟩ := h
      have x1 := compBind_ext p h1 w
      have x2 := bindRec_ext r h2 x1.1.wf
      exact ⟨x1.1.trans x2.1, x2.2.trans x1.2⟩
end

theorem popAny_ext {s : St} (w : WF s) (n : Nat) : Ext s (popAny n s) ∧ (popAny n s).pending = s.pending := by
  unfold popAny; split
  · exact ⟨pop_ext w n, by simp⟩
  · exact ⟨.refl w, rfl⟩

theorem matchFailure_ext {s : St} (w : WF s) : Ext s (matchFailure s) ∧ (matchFailure s).pending = s.pending ∧ (matchFailure s).tent = none := by
  have x1 := const_ext w 0
  have x2 := (push_ext x1.wf).1
  have x3 := global_ext x2.wf 7
  have x4 := (adds1 (m := 64) x3.wf (by simp only [Plain]; omega) rfl 0).1.ext
  have x5 := (adds0 (m := 91) x4.wf (by simp only [Plain]; omega) rfl).1
  exact ⟨x1.trans (x2.trans (x3.trans (x4.trans x5.ext))), by simp [matchFailure], x5.tent⟩

/-- What the arms of a `match` have added: each leaves a branch to the end open. -/
structure ArmsOut (s t : St) (ends ends' : List Nat) : Prop where
  ext : Ext s t
  new : ∃ l, ends' = l ++ ends ∧ l.Nodup ∧ ∀ a, a ∈ l → s.fz ≤ a ∧ a < t.fz

/-- The same for the arms of one SWITCH, which also leave branches to other arms open. -/
structure LooseOut (s t : St) (l l' : Loose) : Prop where
  ext : Ext s t
  labels : ∃ n, l'.labels = n ++ l.labels
  new : ∃ n m, l'.pend = n ++ l.pend ∧ l'.ends = m ++ l.ends ∧ (n.map (·.2) ++ m).Nodup ∧ ∀ a, a ∈ n.map (·.2) ++ m → s.fz ≤ a ∧ a < t.fz

/-- The end of an arm, from its body on: the variables are popped, a branch to the end; and if there is a `when`, what follows if it is false. -/
theorem armEnd_ext {s : St} (w : WF s) (n : Nat) : Ext s ((popAny n s).br 84).here ∧ ((popAny n s).br 84).here.tent = none ∧ ((popAny n s).br 84).here.fz = (popAny n s).cp + 2 ∧
    ((popAny n s).br 84).here.cp = (popAny n s).cp + 2 ∧ ((popAny n s).br 84).here.pending = s.pending ∧ s.fz ≤ (popAny n s).cp := by
  have x1 := popAny_ext w n
  have a := br_adds x1.1.wf plain_br.2.1 rfl
  have x2 := here_ext a.1.ext.wf
  have := x1.1.le; have := x1.1.wf.le
  exact ⟨x1.1.trans (a.1.ext.trans x2.1), x2.2.1, x2.2.2.trans a.1.cp, a.1.cp, by show ((popAny n s).br 84).pending = _; rw [br_pending, x1.2], by omega⟩

/-- After the arms of a chain: every `ends` leads here, and the scrutinee is popped. -/
theorem chainEnd_facts {s t : St} (h : Ext s t) {ends : List Nat} (hr : ∀ a, a ∈ ends → s.fz ≤ a ∧ a < t.fz) :
    let u := patches ends t.here.cp t.here
    Ext s u ∧ u.tent = none ∧ u.cp = t.cp ∧ u.fz = t.cp ∧ u.pending = t.pending ∧ (∀ w, w ∉ ends → u.code w = t.code w) ∧ ∀ a, a ∈ ends → u.code a = (t.cp : Int) - a := by
  intro u
  have x := here_ext h.wf
  obtain ⟨R, v⟩ := patches_ok x.1.wf x.2.1 ends t.here.cp
  have e : ExtX s u (· ∈ ends) := (Ext.x (h.trans x.1) _).trans R.ex
  exact ⟨e.ext fun a ha => (hr a ha).1, R.tent, R.cp, R.fz.trans x.2.2, R.pend, fun w hw => R.same w hw, v⟩

/-- After the arms of a SWITCH: s2 is the code with the arms, whose table is at `base`. -/
structure SwitchEnd (s0 s2 s4 s7 : St) (c b : Nat) (l : Loose) (first : Nat → Option Nat) (isOpen : Bool) (place : Option Nat → Nat) (base : Nat) : Prop where
  sw : Ext (switch c b s0) s2
  hb : base = s0.cp + 2
  h4 : s4 = (if isOpen then matchFailure s2.here else s2.here).here
  pl : ∀ t, place t = (t.bind fun t => l.labels.lookup t).getD s2.cp
  h7 : s7 = patches l.ends s4.cp (fill base (fun j => place (first j)) 0 (c + b) (patchTo (·.2) (fun q => place q.1) l.pend s4))

theorem SwitchEnd.facts {s0 s2 s4 s7 : St} {c b : Nat} {l : Loose} {first : Nat → Option Nat} {isOpen : Bool} {place : Option Nat → Nat} {base : Nat} (w : WF s0) (hc : c < 65536)
    (h : SwitchEnd s0 s2 s4 s7 c b l first isOpen place base) (nd : (l.pend.map (·.2) ++ l.ends).Nodup) (hr : ∀ a, a ∈ l.pend.map (·.2) ++ l.ends → (switch c b s0).fz ≤ a ∧ a < s2.fz) :
    Ext s0 s7 ∧ s7.tent = none ∧ s7.cp = s4.cp ∧ s7.fz = s4.cp ∧ s7.pending = s2.pending ∧ s2.cp ≤ s4.cp ∧ (switch c b s0).fz = base + (c + b) ∧
    (∀ x, x < s2.cp → x ∉ l.pend.map (·.2) ++ l.ends → ¬ (base ≤ x ∧ x < base + (c + b)) → s7.code x = s2.code x) ∧
    (∀ q, q ∈ l.pend → s7.code q.2 = (place q.1 : Int) - q.2) ∧ (∀ a, a ∈ l.ends → s7.code a = (s4.cp : Int) - a) ∧ (∀ j, j < c + b → s7.code (base + j) = (place (first j) : Int) - base) ∧
    (isOpen → ∀ x, s2.cp ≤ x → x < (matchFailure s2.here).cp → s7.code x = (matchFailure s2.here).code x) := by
  obtain ⟨sw, rfl, h4, pl, h7⟩ := h
  obtain ⟨A, _⟩ := switch_ok w c b hc
  have wl := w.le
  have fs := A.fz
  have ls := sw.le; have l2 := sw.wf.le
  have x3 := here_ext sw.wf
  have x4 : Ext s2.here s4 ∧ s4.tent = none ∧ s4.fz = s4.cp ∧ s4.pending = s2.pending ∧ s2.cp ≤ s4.cp ∧ (∀ x, x < s2.cp → s4.code x = s2.code x) ∧
      (isOpen → ∀ x, x < (matchFailure s2.here).cp → s4.code x = (matchFailure s2.here).code x ∧ (matchFailure s2.here).cp ≤ s4.cp) := by
    cases isOpen with
    | false =>
      have y := here_ext x3.1.wf
      simp only [Bool.false_eq_true, if_false] at h4; subst h4
      exact ⟨y.1, y.2.1, y.2.2, rfl, Nat.le_refl _, fun _ _ => rfl, fun h => by cases h⟩
    | true =>
      have m := matchFailure_ext x3.1.wf
      have y := here_ext m.1.wf
      simp only [if_true] at h4; subst h4
      have := m.1.le; have := m.1.wf.le
      refine ⟨m.1.trans y.1, y.2.1, y.2.2, m.2.1, by show s2.cp ≤ (matchFailure s2.here).cp; omega, fun x hx => ?_, fun _ x hx => ⟨rfl, Nat.le_refl _⟩⟩
      exact m.1.same x (by omega)
  obtain ⟨x4, t4, f4, p4, c4, k4, m4⟩ := x4
  obtain ⟨R5, v5⟩ := patchTo_ok (·.2) (fun q : Option Nat × Nat => place q.1) x4.wf t4 l.pend
  obtain ⟨R6, v6⟩ := fill_ok R5.ex.wf R5.tent (s0.cp + 2) (fun j => place (first j)) (c + b)
  obtain ⟨R7, v7⟩ := patches_ok R6.ex.wf R6.tent l.ends s4.cp
  rw [← h7] at R7 v7
  have nd := List.nodup_append.1 nd
  have pr : ∀ q, q ∈ l.pend → s0.cp + 2 + (c + b) ≤ q.2 ∧ q.2 ∉ l.ends := fun q hq =>
    ⟨by have := (hr q.2 (List.mem_append_left _ (List.mem_map.2 ⟨q, hq, rfl⟩))).1; omega, fun h => nd.2.2 _ (List.mem_map.2 ⟨q, hq, rfl⟩) _ h rfl⟩
  have er : ∀ a, a ∈ l.ends → s0.cp + 2 + (c + b) ≤ a := fun a ha => by have := (hr a (List.mem_append_right _ ha)).1; omega
  let X : Nat → Prop := fun x => x ∈ l.pend.map (·.2) ++ l.ends ∨ (s0.cp + 2 ≤ x ∧ x < s0.cp + 2 + (c + b))
  have weak : ∀ {a b : St} {Y : Nat → Prop}, ExtX a b Y → (∀ x, Y x → X x) → ExtX a b X := fun h g => ⟨h.wf, h.le, fun w hw hx => h.same w hw fun hy => hx (g w hy), h.new⟩
  have w5 := weak R5.ex fun x ⟨q, hq, e⟩ => .inl (List.mem_append_left _ (List.mem_map.2 ⟨q, hq, e⟩))
  have w6 := weak R6.ex fun x hx => .inr hx
  have w7 := weak R7.ex fun x hx => .inl (List.mem_append_right _ hx)
  have all : ExtX s0 s7 X := ((A.ext.trans (sw.trans (x3.1.trans x4))).x X).trans (w5.trans (w6.trans w7))
  have k7 : ∀ x, ¬ X x → s7.code x = s4.code x := fun x hx => by
    rw [R7.same x fun h => hx (.inl (List.mem_append_right _ h)), R6.same x fun h => hx (.inr h), R5.same x fun ⟨q, hq, e⟩ => hx (.inl (List.mem_append_left _ (List.mem_map.2 ⟨q, hq, e⟩)))]
  refine ⟨all.ext fun x hx => ?_, R7.tent, by rw [R7.cp, R6.cp, R5.cp], by rw [R7.fz, R6.fz, R5.fz, f4], by rw [R7.pend, R6.pend, R5.pend, p4], c4, by omega, fun x h1 h2 h3 => ?_, fun q hq => ?_, fun a ha => ?_, fun j hj => ?_, fun ho x h1 h2 => ?_⟩
  · rcases hx with hx | hx
    · have := (hr x hx).1; omega
    · omega
  · rw [k7 x fun h => h.elim h2 h3, k4 x h1]
  · have := pr q hq
    rw [R7.same _ this.2, R6.same _ (by omega)]; exact v5 nd.1 q hq
  · exact v7 a ha
  · rw [R7.same _ fun h => by have := er _ h; omega]; exact v6 j hj
  · rw [k7 x fun h => ?_, (m4 ho x h2).1]
    rcases h with h | h
    · have := (hr x h).2; omega
    · omega

/-- An arm that takes any value has no `when`. -/
def NoWhen (a : Pat × Option Expr × Expr) : Prop := (∃ c ps, a.1 = .con c ps) ∨ ((a.1 = .wild ∨ ∃ x, a.1 = .var x) ∧ a.2.1 = none)
/-- What a match that is one SWITCH looks like. -/
theorem shape_ok : ∀ {l : List (Pat × Option Expr × Expr)} {sh : Option (Nat × Nat)} {n c b : Nat}, dispatchShape Γ l sh n = some (c, b) → (∀ a d, sh = some (a, d) → a < 65536 ∧ d ≤ 246) →
    (c < 65536 ∧ b ≤ 246) ∧ (∀ p, sh = some p → p = (c, b)) ∧ (∀ a, a ∈ l → NoWhen a) ∧ ∀ a q ps, a ∈ l → a.1 = .con q ps → ∃ k, Γ.ctors q = some k ∧ k.consts = c ∧ k.blocks = b
  | [], sh, n, c, b, h, g => by
    simp only [dispatchShape] at h
    split at h
    · exact ⟨g c b h, fun p e => by rw [h] at e; exact (Option.some.inj e).symm, fun a h => (by cases h), fun a _ _ h => (by cases h)⟩
    · cases h
  | (.wild, none, _) :: r, sh, n, c, b, h, g => by
    simp only [dispatchShape] at h
    obtain ⟨h1, h2, h3, h4⟩ := shape_ok h g
    refine ⟨h1, h2, fun a ha => ?_, fun a q ps ha e => ?_⟩ <;> rcases List.mem_cons.1 ha with rfl | ha
    · exact .inr ⟨.inl rfl, rfl⟩
    · exact h3 a ha
    · cases e
    · exact h4 a q ps ha e
  | (.var x, none, _) :: r, sh, n, c, b, h, g => by
    simp only [dispatchShape] at h
    obtain ⟨h1, h2, h3, h4⟩ := shape_ok h g
    refine ⟨h1, h2, fun a ha => ?_, fun a q ps ha e => ?_⟩ <;> rcases List.mem_cons.1 ha with rfl | ha
    · exact .inr ⟨.inr ⟨x, rfl⟩, rfl⟩
    · exact h3 a ha
    · cases e
    · exact h4 a q ps ha e
  | (.wild, some _, _) :: r, sh, n, c, b, h, g => by simp [dispatchShape] at h
  | (.var _, some _, _) :: r, sh, n, c, b, h, g => by simp [dispatchShape] at h
  | (.int _, _, _) :: r, sh, n, c, b, h, g => by simp [dispatchShape] at h
  | (.bool _, _, _) :: r, sh, n, c, b, h, g => by simp [dispatchShape] at h
  | (.tuple _, _, _) :: r, sh, n, c, b, h, g => by simp [dispatchShape] at h
  | (.recd _, _, _) :: r, sh, n, c, b, h, g => by simp [dispatchShape] at h
  | (.con q ps, w, e) :: r, sh, n, c, b, h, g => by
    simp only [dispatchShape] at h
    split at h
    · cases h
    next k hk =>
    have key : ∃ sh', dispatchShape Γ r sh' (n + 1) = some (c, b) ∧ sh' = some (k.consts, k.blocks) ∧ ∀ p, sh = some p → p = (k.consts, k.blocks) := by
      split at h
      · exact ⟨_, h, rfl, fun p e => by cases e⟩
      · split at h
        · next e => exact ⟨_, h, by rw [e.1, e.2], fun p e' => by cases e'; rw [e.1, e.2]⟩
        · cases h
    obtain ⟨sh', h, e1, e2⟩ := key
    obtain ⟨h1, h2, h3, h4⟩ := shape_ok h fun a d e => by rw [e1] at e; cases e; exact k.small
    have h5 := h2 _ e1
    refine ⟨h1, fun p e => (e2 p e).trans h5, fun a ha => ?_, fun a q' ps' ha e => ?_⟩ <;> rcases List.mem_cons.1 ha with rfl | ha
    · exact .inl ⟨q, ps, rfl⟩
    · exact h3 a ha
    · cases e; cases h5; exact ⟨k, hk, rfl, rfl⟩
    · exact h4 a q' ps' ha e

/-- An arm of a chain without a `when`, up to the next arm; and what comes after. -/
theorem arm_out {s s1 s3 s5 t : St} {fails ends ends' : List Nat} {e : Nat} (x1 : TestOut s s1 [] fails) (x3 : Ext s1 s3)
    (x5 : Ext s3 s5 ∧ s5.tent = none ∧ s5.fz = e + 2 ∧ s5.cp = e + 2 ∧ s5.pending = s3.pending ∧ s3.fz ≤ e)
    (x6 : WF (patches fails s5.cp s5) → ArmsOut (patches fails s5.cp s5) t ((e + 1) :: ends) ends') : ArmsOut s t ends ends' := by
  obtain ⟨x5, t5, f5, c5, p5, l5⟩ := x5
  obtain ⟨R, _⟩ := patches_ok x5.wf t5 fails s5.cp
  have x6 := x6 R.ex.wf
  obtain ⟨l, e1, nd, hr⟩ := x6.new
  obtain ⟨lf, ef, _, hf⟩ := x1.new
  rw [List.append_nil] at ef; subst ef
  have a1 := x1.ext.le; have a3 := x3.le; have a5 := x5.le; have a6 := x6.ext.le; have rf := R.fz
  refine ⟨((((x1.ext.trans (x3.trans x5)).x _).trans R.ex).trans (x6.ext.x _)).ext fun a ha => (hf a ha).1, l ++ [e + 1], by rw [e1, List.append_assoc]; rfl,
    List.nodup_append.2 ⟨nd, by simp, fun a ha b hb e => ?_⟩, fun a ha => ?_⟩
  · have := hr a ha; rw [List.mem_singleton.1 hb] at e; omega
  · rcases List.mem_append.1 ha with ha | ha
    · have := hr a ha; omega
    · rw [List.mem_singleton.1 ha]; omega

/-- The code after an arm with a `when`: where its branch leads, with the variables popped. -/
theorem whenEnd_ext {s4 s5 : St} {g : Nat} (x5 : Ext s4 s5) (t5 : s5.tent = none) (hg : s4.fz ≤ s5.fz) (n : Nat) (X : Nat → Prop) (hX : X (g + 1)) :
    ExtX s4 (popAny n (s5.patch (g + 1) s5.cp)).here X ∧ (popAny n (s5.patch (g + 1) s5.cp)).here.tent = none ∧ (popAny n (s5.patch (g + 1) s5.cp)).here.fz = (popAny n (s5.patch (g + 1) s5.cp)).cp ∧
      (popAny n (s5.patch (g + 1) s5.cp)).here.pending = s5.pending ∧ s5.fz ≤ (popAny n (s5.patch (g + 1) s5.cp)).cp ∧ ExtX s5 (popAny n (s5.patch (g + 1) s5.cp)) (· = g + 1) := by
  obtain ⟨w6, t6, f6, c6⟩ := patch_wf x5.wf t5 (g + 1) s5.cp
  have R : Recode s5 (s5.patch (g + 1) s5.cp) (· = g + 1) := .of x5.wf t5 rfl fun w hw => upd_other hw
  have x7 := popAny_ext w6 n
  have x8 := here_ext x7.1.wf
  have a7 := x7.1.le; have a8 := x7.1.wf.le
  have R' : ExtX s5 (s5.patch (g + 1) s5.cp) X := ⟨R.ex.wf, R.ex.le, fun w h h' => R.ex.same w h fun e => h' (e ▸ hX), R.ex.new⟩
  exact ⟨((x5.x X).trans R').trans ((x7.1.trans x8.1).x X), x8.2.1, x8.2.2, x7.2, by omega, R.ex.trans (x7.1.x _)⟩

theorem arm_out_when {s s1 s3 s4 s5 t : St} {fails ends ends' : List Nat} {e n : Nat} (x1 : TestOut s s1 [] fails) (x3 : Ext s1 s3) (a : Adds s3 (s3.br 86) 2 ∧ (s3.br 86).code s3.cp = (86 : Nat)) (x4 : Ext (s3.br 86) s4)
    (x5 : Ext s4 s5 ∧ s5.tent = none ∧ s5.fz = e + 2 ∧ s5.cp = e + 2 ∧ s5.pending = s4.pending ∧ s4.fz ≤ e)
    (x6 : WF (patches fails (popAny n (s5.patch (s3.cp + 1) s5.cp)).here.cp (popAny n (s5.patch (s3.cp + 1) s5.cp)).here) →
      ArmsOut (patches fails (popAny n (s5.patch (s3.cp + 1) s5.cp)).here.cp (popAny n (s5.patch (s3.cp + 1) s5.cp)).here) t ((e + 1) :: ends) ends') : ArmsOut s t ends ends' := by
  obtain ⟨x5, t5, f5, c5, p5, l5⟩ := x5
  have a1 := x1.ext.le; have a3 := x3.le; have a4 := x4.le; have aa := a.1.fz; have a33 := x3.wf.le; have a5 := x5.le
  obtain ⟨lf, ef, _, hf⟩ := x1.new
  rw [List.append_nil] at ef; subst ef
  obtain ⟨x7, t7, f7, p7, l7, _⟩ := whenEnd_ext (g := s3.cp) x5 t5 x5.le n (fun x => x ∈ fails ∨ x = s3.cp + 1) (.inr rfl)
  generalize hv : (popAny n (s5.patch (s3.cp + 1) s5.cp)).here = v at *
  obtain ⟨R, _⟩ := patches_ok x7.wf t7 fails v.cp
  have R' : ExtX v (patches fails v.cp v) (fun x => x ∈ fails ∨ x = s3.cp + 1) := ⟨R.ex.wf, R.ex.le, fun w h h' => R.ex.same w h fun e => h' (.inl e), R.ex.new⟩
  have x6 := x6 R.ex.wf
  obtain ⟨l, e1, nd, hr⟩ := x6.new
  have a6 := x6.ext.le; have rf := R.fz
  refine ⟨((((x1.ext.trans (x3.trans (a.1.ext.trans x4))).x _).trans x7).trans (R'.trans (x6.ext.x _))).ext fun a ha => ?_, l ++ [e + 1], by rw [e1, List.append_assoc]; rfl,
    List.nodup_append.2 ⟨nd, by simp, fun a ha b hb e => ?_⟩, fun a ha => ?_⟩
  · rcases ha with ha | ha
    · exact (hf a ha).1
    · omega
  · have := hr a ha; rw [List.mem_singleton.1 hb] at e; omega
  · rcases List.mem_append.1 ha with ha | ha
    · have := hr a ha; omega
    · rw [List.mem_singleton.1 ha]; omega

/-- In a SWITCH only what is inside the constructor is tested. -/
theorem subTest_ext {p : Pat} {s t : St} {fails : List Nat} (h : subTest Γ p s = some (t, fails)) (w : WF s)
    (g : ∀ (ps : List Pat), testAll Γ [] ps 0 (s, []) = some (t, fails) → WF s → TestOut s t [] fails) : TestOut s t [] fails := by
  cases p with
  | con c ps => exact g ps h w
  | _ => cases h; exact .refl w _

theorem loose_out {s s0 s1 s3 t : St} {fails : List Nat} {nxt : Option Nat} {l l' : Loose} {i : Nat} (x0 : Ext s s0) (x1 : TestOut s0 s1 [] fails) (x3 : Ext s1 s3) (n : Nat)
    (x6 : WF ((popAny n s3).br 84) → LooseOut ((popAny n s3).br 84) t ⟨(i, s0.cp) :: l.labels, (fails.map fun a => (nxt, a)).reverse ++ l.pend, ((popAny n s3).cp + 1) :: l.ends⟩ l') : LooseOut s t l l' := by
  have x4 := popAny_ext x3.wf n
  have a := br_adds x4.1.wf plain_br.2.1 rfl
  have x6 := x6 a.1.ext.wf
  obtain ⟨u, m, e1, e2, nd, hr⟩ := x6.new
  obtain ⟨la, e3⟩ := x6.labels
  obtain ⟨lf, ef, nf, hf⟩ := x1.new
  rw [List.append_nil] at ef; subst ef
  have a0 := x0.le; have a1 := x1.ext.le; have a3 := x3.le; have a4 := x4.1.le; have a44 := x4.1.wf.le; have a5 := a.1.fz; have a6 := x6.ext.le
  have mp : ((fails.map fun a => (nxt, a)).reverse).map (·.2) = fails.reverse := by rw [List.map_reverse, List.map_map]; simp [Function.comp_def]
  have key : ∀ a, a ∈ ((u ++ (fails.map fun a => (nxt, a)).reverse).map (·.2)) ++ (m ++ [(popAny n s3).cp + 1]) ↔ (a ∈ u.map (·.2) ++ m ∨ a ∈ fails ∨ a = (popAny n s3).cp + 1) := fun a => by
    rw [List.map_append, mp]; simp only [List.mem_append, List.mem_reverse, List.mem_singleton]; grind
  refine ⟨x0.trans (x1.ext.trans (x3.trans (x4.1.trans (a.1.ext.trans x6.ext)))), ⟨la ++ [(i, s0.cp)], by rw [e3, List.append_assoc]; rfl⟩,
    u ++ (fails.map fun a => (nxt, a)).reverse, m ++ [(popAny n s3).cp + 1], by rw [e1, List.append_assoc], by rw [e2, List.append_assoc]; rfl, ?_, fun a ha => ?_⟩
  · rw [List.map_append, mp]
    obtain ⟨nu, nm, d⟩ := List.nodup_append.1 nd
    have b1 : ∀ a, a ∈ u.map (·.2) → ((popAny n s3).br 84).fz ≤ a := fun a h => (hr a (List.mem_append_left _ h)).1
    have b2 : ∀ a, a ∈ m → ((popAny n s3).br 84).fz ≤ a := fun a h => (hr a (List.mem_append_right _ h)).1
    refine List.nodup_append.2 ⟨List.nodup_append.2 ⟨nu, List.pairwise_reverse.2 (nf.imp Ne.symm), fun a h b h' e => ?_⟩, List.nodup_append.2 ⟨nm, by simp, fun a h b h' e => ?_⟩, fun a h b h' e => ?_⟩
    · have := b1 a h; have := hf b (List.mem_reverse.1 h'); omega
    · have := b2 a h; rw [List.mem_singleton.1 h'] at e; omega
    · subst e
      rcases List.mem_append.1 h with h | h <;> rcases List.mem_append.1 h' with h' | h'
      · exact d a h a h' rfl
      · have := b1 a h; rw [List.mem_singleton.1 h'] at this; omega
      · have := b2 a h'; have := hf a (List.mem_reverse.1 h); omega
      · have := hf a (List.mem_reverse.1 h); rw [List.mem_singleton.1 h'] at this; omega
  · rcases (key a).1 ha with h | h | h
    · have := hr a h; omega
    · have := hf a h; omega
    · omega

theorem loose_out_when {s s0 s1 s3 s4 t : St} {fails : List Nat} {nxt : Option Nat} {l l' : Loose} {i : Nat} (x0 : Ext s s0) (x1 : TestOut s0 s1 [] fails) (x3 : Ext s1 s3)
    (a : Adds s3 (s3.br 86) 2 ∧ (s3.br 86).code s3.cp = (86 : Nat)) (x4 : Ext (s3.br 86) s4) (n : Nat)
    (x6 : WF ((popAny n (((popAny n s4).br 84).here.patch (s3.cp + 1) ((popAny n s4).br 84).here.cp)).br 84) → LooseOut ((popAny n (((popAny n s4).br 84).here.patch (s3.cp + 1) ((popAny n s4).br 84).here.cp)).br 84) t
      ⟨(i, s0.cp) :: l.labels, (fails.map fun a => (nxt, a)).reverse ++ (nxt, (popAny n (((popAny n s4).br 84).here.patch (s3.cp + 1) ((popAny n s4).br 84).here.cp)).cp + 1) :: l.pend, ((popAny n s4).cp + 1) :: l.ends⟩ l') : LooseOut s t l l' := by
  obtain ⟨x5, t5, f5, c5, p5, l5⟩ := armEnd_ext x4.wf n
  generalize hs5 : ((popAny n s4).br 84).here = s5 at *
  generalize he : (popAny n s4).cp = e at *
  obtain ⟨_, _, _, p7, l7, x7⟩ := whenEnd_ext (g := s3.cp) x5 t5 x5.le n (fun x => x = s3.cp + 1) rfl
  generalize hv : popAny n (s5.patch (s3.cp + 1) s5.cp) = v at *
  have b := br_adds x7.wf plain_br.2.1 rfl
  have x6 := x6 b.1.ext.wf
  obtain ⟨u, m, e1, e2, nd, hr⟩ := x6.new
  obtain ⟨la, e3⟩ := x6.labels
  obtain ⟨lf, ef, nf, hf⟩ := x1.new
  rw [List.append_nil] at ef; subst ef
  have a0 := x0.le; have a1 := x1.ext.le; have a3 := x3.le; have a33 := x3.wf.le; have a4 := x4.le; have aa := a.1.fz; have a5 := x5.le; have a7 := x7.le; have a77 := x7.wf.le; have a8 := b.1.fz; have a6 := x6.ext.le
  have mp : ((fails.map fun a => (nxt, a)).reverse).map (·.2) = fails.reverse := by rw [List.map_reverse, List.map_map]; simp [Function.comp_def]
  refine ⟨((((x0.trans (x1.ext.trans (x3.trans (a.1.ext.trans (x4.trans x5))))).x _).trans x7).trans ((b.1.ext.trans x6.ext).x _)).ext fun x hx => by omega, ⟨la ++ [(i, s0.cp)], by rw [e3, List.append_assoc]; rfl⟩,
    u ++ ((fails.map fun a => (nxt, a)).reverse ++ [(nxt, v.cp + 1)]), m ++ [e + 1], by rw [e1]; simp only [List.append_assoc]; rfl, by rw [e2, List.append_assoc]; rfl, ?_, fun x hx => ?_⟩
  · rw [List.map_append, List.map_append, mp]
    obtain ⟨nu, nm, d⟩ := List.nodup_append.1 nd
    have b1 : ∀ a, a ∈ u.map (·.2) → (v.br 84).fz ≤ a := fun a h => (hr a (List.mem_append_left _ h)).1
    have b2 : ∀ a, a ∈ m → (v.br 84).fz ≤ a := fun a h => (hr a (List.mem_append_right _ h)).1
    refine List.nodup_append.2 ⟨List.nodup_append.2 ⟨nu, List.nodup_append.2 ⟨List.pairwise_reverse.2 (nf.imp Ne.symm), by simp, fun a h b h' e => ?_⟩, fun a h b h' e => ?_⟩, List.nodup_append.2 ⟨nm, by simp, fun a h b h' e => ?_⟩, fun a h b h' e => ?_⟩
    · have := hf a (List.mem_reverse.1 h); have h' : b = v.cp + 1 := by simpa using h'
      omega
    · have := b1 a h
      rcases List.mem_append.1 h' with h' | h'
      · have := hf b (List.mem_reverse.1 h'); omega
      · have h' : b = v.cp + 1 := by simpa using h'
        omega
    · have := b2 a h; rw [List.mem_singleton.1 h'] at e; omega
    · subst e
      have h : a ∈ u.map (·.2) ∨ a ∈ fails ∨ a = v.cp + 1 := by simpa using h
      have h' : a ∈ m ∨ a = e + 1 := by simpa using h'
      rcases h with h | h | h <;> rcases h' with h' | h'
      · exact d a h a h' rfl
      · have := b1 a h; omega
      · have := b2 a h'; have := hf a h; omega
      · have := hf a h; omega
      · have := b2 a h'; omega
      · omega
  · have hx : (x ∈ u.map (·.2) ∨ x ∈ fails ∨ x = v.cp + 1) ∨ x ∈ m ∨ x = e + 1 := by
      rw [List.map_append, List.map_append, mp] at hx
      simp only [List.mem_append, List.mem_reverse, List.mem_cons, List.not_mem_nil, or_false, List.map_cons, List.map_nil] at hx
      grind
    rcases hx with (h | h | h) | h | h
    · have := hr x (List.mem_append_left _ h); omega
    · have := hf x h; omega
    · omega
    · have := hr x (List.mem_append_right _ h); omega
    · omega

mutual
theorem comp_ext : ∀ (e : Expr) {cap : List String} {tl : Bool} {env : List String} {s t : St}, comp Γ cap tl env e s = some t → WF s → Ext s t
  | .int n, cap, tl, env, s, t, h, w => by simp only [comp] at h; cases h; exact const_ext w n
  | .bool b, cap, tl, env, s, t, h, w => by
    simp only [comp] at h; cases h; cases b
    · exact const_ext w 0
    · exact const_ext w 1
  | .var x, cap, tl, env, s, t, h, w => by simp only [comp] at h; exact (compVar_ext h w).1
  | .binop o a b, cap, tl, env, s, t, h, w => by
    have go : ∀ (e1 e2 : Expr) (m : Nat), (∀ {tl : Bool} {env : List String} {s t : St}, comp Γ cap tl env e1 s = some t → WF s → Ext s t) →
        (∀ {tl : Bool} {env : List String} {s t : St}, comp Γ cap tl env e2 s = some t → WF s → Ext s t) → Plain m → nops m = 0 →
        ((comp Γ cap false env e1 s).bind fun s => (comp Γ cap false ("" :: env) e2 (s.emit 9)).bind fun s => some (s.emit m)) = some t → Ext s t := by
      intro e1 e2 m h1 h2 p n h
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨s1, c1, s2, c2, h⟩ := h; cases h
      have x1 := h1 c1 w
      have x2 := (push_ext x1.wf).1
      have x3 := h2 c2 x2.wf
      exact x1.trans (x2.trans (x3.trans (adds0 x3.wf p n).1.ext))
    have ea := fun {tl env s t} => comp_ext a (cap := cap) (tl := tl) (env := env) (s := s) (t := t)
    have eb := fun {tl env s t} => comp_ext b (cap := cap) (tl := tl) (env := env) (s := s) (t := t)
    unfold comp at h
    split at h
    · exact go a b 123 ea eb plain_br.2.2.2.1 rfl h
    · exact go a b 124 ea eb plain_br.2.2.2.2.1 rfl h
    · exact go b a (opcode o) eb ea (op_plain o).1 (op_plain o).2 h
  | .ite c a b, cap, tl, env, s, t, h, w => by
    simp only [comp, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨s1, h1, s3, h3, s6, h6, h7⟩ := h
    have x1 := comp_ext c h1 w
    have a1 := br_adds x1.wf plain_br.1 rfl
    have x3 := comp_ext a h3 a1.1.ext.wf
    have a2 := br_adds x3.wf plain_br.2.1 rfl
    have x4 := here_ext a2.1.ext.wf
    have x5 := patch_wf x4.1.wf x4.2.1 (s1.cp + 1) (s3.br 84).cp
    have x6 := comp_ext b h6 x5.1
    exact (IfParts.facts ⟨x1, ⟨a1.1, a1.2, rfl⟩, x3, ⟨a2.1, a2.2, rfl⟩, rfl, x6, (Option.some.inj h7).symm⟩ (by simp) (by simp)).2.2.2.2.1
  | .letin x a b, cap, tl, env, s, t, h, w => by
    simp only [comp, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨s1, c1, s2, c2, h⟩ := h; cases h
    have x1 := comp_ext a c1 w
    have x2 := (push_ext x1.wf).1
    have x3 := comp_ext b c2 x2.wf
    exact x1.trans (x2.trans (x3.trans (pop_ext x3.wf 1)))
  | .while c b, cap, tl, env, s, t, h, w => by
    simp only [comp, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨s2, h2, s4, h4, h5⟩ := h; cases h5
    have x1 := here_ext w
    have x2 := comp_ext c h2 x1.1.wf
    have a1 := br_adds x2.wf plain_br.1 rfl
    have x4 := comp_ext b h4 a1.1.ext.wf
    have a2 := br_adds x4.wf plain_br.2.1 rfl
    have F := WhileParts.facts w ⟨rfl, x2, ⟨a1.1, a1.2, rfl⟩, x4, a2, rfl⟩ (by simp) (by simp)
    exact F.2.2.2.2.1.trans (const_ext F.2.2.2.2.1.wf 0)
  | .for x lo hi up b, cap, tl, env, s, t, h, w => by
    simp only [comp, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨sa, h1, sb, h2, s4, h4, h5⟩ := h; cases h5
    have xa := comp_ext lo h1 w
    have xp := (push_ext xa.wf).1
    have xb := comp_ext hi h2 xp.wf
    have xq := (push_ext xb.wf).1
    have e2 := test_ext xq.wf (plain_test up).1 (plain_test up).2
    have e3 := here_ext (br_adds e2.wf plain_br.1 rfl).1.ext.wf
    have F := ((for_parts xq.wf _ (plain_test up) (if up then 1 else -1) (comp_ext b h4 e3.1.wf)).facts (by simp) (by simp)).2.2.2.2.1
    have y := pop_ext F.wf 2
    exact xa.trans (xp.trans (xb.trans (xq.trans (F.trans (y.trans (const_ext y.wf 0))))))
  | .field a f, cap, tl, env, s, t, h, w => by
    simp only [comp] at h
    split at h
    · cases h
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨s1, h1, h2⟩ := h; cases h2
      have x1 := comp_ext a h1 w
      obtain ⟨n, A, _⟩ := field_adds x1.wf (.inl ⟨rfl, rfl⟩) _
      exact x1.trans A.ext
  | .setfield a f v, cap, tl, env, s, t, h, w => by
    simp only [comp] at h
    split at h
    · cases h
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨s1, h1, s2, h2, h3⟩ := h; cases h3
      have x1 := comp_ext v h1 w
      have x2 := (push_ext x1.wf).1
      have x3 := comp_ext a h2 x2.wf
      obtain ⟨n, A, _⟩ := field_adds x3.wf (.inr ⟨rfl, rfl⟩) _
      exact x1.trans (x2.trans (x3.trans A.ext))
  | .fn ps b, cap, tl, env, s, t, h, w => by
    simp only [comp, Option.map_eq_some_iff] at h
    obtain ⟨⟨t', caps⟩, h1, rfl⟩ := h
    exact compFn_ext h1 w
  | .app f args, cap, tl, env, s, t, h, w => by
    simp only [comp] at h
    split at h
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨s2, h2, s3, h3, h4⟩ := h; cases h4
      have a1 := br_adds w plain_calls.2.1 rfl
      have x2 := compArgs_ext args h2 a1.1.ext.wf
      have x3 := comp_ext f h3 x2.wf
      exact (big_ext w x2 (x3.trans (compCall_ext x3.wf false _ _).1)).1
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨s2, h2, s3, h3, h4⟩ := h; cases h4
      have x2 := compArgs_ext args h2 w
      have x3 := comp_ext f h3 x2.wf
      exact x2.trans (x3.trans (compCall_ext x3.wf tl _ _).1)
  | .letrec bs b, cap, tl, env, s, t, h, w => by
    simp only [comp, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨made, s2⟩, h2, s3, h3, s4, h4, h5⟩ := h; cases h5
    have x1 := (dummies_ext (bs := bs) (env := env) w).1
    have x2 := build_ext h2 x1.wf
    have x3 := (patchAll_ext h3 x2.wf).1
    have x4 := comp_ext b h4 x3.wf
    exact x1.trans (x2.trans (x3.trans (x4.trans (pop_ext x4.wf _))))
  | .tuple es, cap, tl, env, s, t, h, w => by simp only [comp] at h; exact blockParts_ext (compParts_ext es) h w
  | .con c es, cap, tl, env, s, t, h, w => by
    simp only [comp] at h
    split at h
    · cases h
    next k hk =>
    split at h
    · next ha =>
      cases h
      have m := k.mine; rw [if_pos ha] at m
      have := k.small.1
      have e : (BitVec.ofNat 31 k.idx).toInt = k.idx := by rw [BitVec.toInt_eq_toNat_of_lt (by rw [BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat]; omega
      rw [← e]; exact const_ext w _
    · exact blockParts_ext (compParts_ext es) h w
  | .record fs, cap, tl, env, s, t, h, w => by
    simp only [comp, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨ps, h1, h2⟩ := h
    exact blockParts_ext (inOrder_all h1 (compFields_ext fs) (fun _ _ h => by cases h)) h2 w
  | .update a fs, cap, tl, env, s, t, h, w => by
    simp only [comp] at h
    split at h
    · cases h
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨s1, h1, ps, h2, s3, h3, h4⟩ := h; cases h4
      have x1 := comp_ext a h1 w
      have x2 := (push_ext x1.wf).1
      have x3 := blockParts_ext (inOrder_all h2 (compFields_ext fs) (fun f p hp => ?_)) h3 x2.wf
      · exact x1.trans (x2.trans (x3.trans (pop_ext x3.wf 1)))
      · obtain ⟨i, _, rfl⟩ := Option.map_eq_some_iff.1 hp
        intro d s t h w; cases h
        exact (acc_ext w d).trans (getfield_ext (acc_ext w d).wf i)
  | .match a arms, cap, tl, env, s, t, h, w => by
    simp only [comp, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨s1, h1, h2⟩ := h
    have x1 := comp_ext a h1 w
    have x2 := (push_ext x1.wf).1
    split at h2
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h2
      obtain ⟨⟨s3, ends⟩, h3, h4⟩ := h2; cases h4
      have x3 := compChain_ext arms h3 x2.wf
      obtain ⟨l, e, _, hr⟩ := x3.new
      rw [List.append_nil] at e; subst e
      have y := (chainEnd_facts x3.ext hr).1
      exact x1.trans (x2.trans (y.trans (pop_ext y.wf 1)))
    next c b hs =>
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h2
      obtain ⟨⟨s3, l⟩, h3, h4⟩ := h2; cases h4
      have hc := (shape_ok hs (fun _ _ h => by cases h)).1.1
      obtain ⟨A, _⟩ := switch_ok x2.wf c b hc
      have x3 := compSwitch_ext arms h3 A.ext.wf
      obtain ⟨n, m, e1, e2, nd, hr⟩ := x3.new
      simp only [List.append_nil] at e1 e2
      have y := (SwitchEnd.facts x2.wf hc (l := l) (s2 := s3) (first := fun j => firstArm Γ j 0 (arms.map (·.1))) (isOpen := (List.range (c + b)).any (fun j => (firstArm Γ j 0 (arms.map (·.1))).isNone) || l.pend.any (·.1.isNone)) ⟨x3.ext, (by rw [A.cp]; omega : (switch c b (s1.emit 9)).cp - (c + b) = (s1.emit 9).cp + 2), rfl, fun _ => rfl, rfl⟩ (by rw [e1, e2]; exact nd) (by rw [e1, e2]; exact hr)).1
      exact x1.trans (x2.trans (y.trans (pop_ext y.wf 1)))
  | .exn k, cap, tl, env, s, t, h, w => by simp only [comp] at h; cases h; exact global_ext w k
  | .raise a, cap, tl, env, s, t, h, w => by
    simp only [comp, Option.map_eq_some_iff] at h
    obtain ⟨s1, h1, rfl⟩ := h
    have x1 := comp_ext a h1 w
    exact x1.trans (adds0 x1.wf plain_exn.2.2 rfl).1.ext
  | .tryw a x h', cap, tl, env, s, t, h, w => by
    simp only [comp, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨s2, h2, h⟩ := h
    have a1 := br_adds w plain_exn.1 rfl
    have x2 := comp_ext a h2 a1.1.ext.wf
    have x3 := x2.trans (adds0 x2.wf plain_exn.2.1 rfl).1.ext
    have a2 := br_adds x3.wf plain_br.2.1 rfl
    have x4 := here_ext a2.1.ext.wf
    have x5 := patch_wf x4.1.wf x4.2.1 (s.cp + 1) ((s2.emit 90).br 84).cp
    split at h <;> simp only [Option.bind_eq_some_iff] at h
    · obtain ⟨s5, h5, h6⟩ := h
      have x6 := comp_ext h' h5 x5.1
      exact (IfParts.facts ⟨.refl w, ⟨a1.1, a1.2, rfl⟩, x3, ⟨a2.1, a2.2, rfl⟩, rfl, x6, (Option.some.inj h6).symm⟩ (by simp) (by simp)).2.2.2.2.1
    · obtain ⟨s5, h5, h6⟩ := h
      have y := (push_ext x5.1).1
      have x6 := comp_ext h' h5 y.wf
      exact (IfParts.facts ⟨.refl w, ⟨a1.1, a1.2, rfl⟩, x3, ⟨a2.1, a2.2, rfl⟩, rfl, y.trans (x6.trans (pop_ext x6.wf 1)), (Option.some.inj h6).symm⟩ (by simp) (by simp)).2.2.2.2.1
  | .exnIs k a, cap, tl, env, s, t, h, w => by
    simp only [comp, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨s1, h1, h2⟩ := h; cases h2
    have x1 := comp_ext a h1 w
    have x2 : Ext s1 (if exnHasArg k then (s1.emit 71).emit 0 else s1) := by
      split
      · exact getfield_ext x1.wf 0
      · exact .refl x1.wf
    have x3 := (push_ext x2.wf).1
    have x4 := global_ext x3.wf k
    exact x1.trans (x2.trans (x3.trans (x4.trans (adds0 x4.wf (op_plain (.cmp .eq)).1 rfl).1.ext)))
  | .exnArg a, cap, tl, env, s, t, h, w => by
    simp only [comp, Option.map_eq_some_iff] at h
    obtain ⟨s1, h1, rfl⟩ := h
    have x1 := comp_ext a h1 w
    exact x1.trans (getfield_ext x1.wf 1)
  | .str v, cap, tl, env, s, t, h, w => by
    simp only [comp, Option.map_eq_some_iff] at h
    obtain ⟨k, _, rfl⟩ := h; exact global_ext w k
  | .arr es, cap, tl, env, s, t, h, w => by
    simp only [comp] at h
    split at h
    · cases h; exact (adds0 w plain_prim.1 rfl).1.ext
    · exact blockParts_ext (compParts_ext es) h w
  | .prim p es, cap, tl, env, s, t, h, w => by
    simp only [comp] at h
    split at h
    · exact primParts_ext (compParts_ext es) h w
    · cases h
theorem compParts_ext : ∀ (es : List Expr) {cap env : List String}, ∀ p, p ∈ compParts Γ cap env es → PartExt p
  | [], cap, env, p, h => by simp only [compParts] at h; cases h
  | e :: r, cap, env, p, h => by
    simp only [compParts] at h
    rcases List.mem_cons.1 h with rfl | h
    · exact fun i s t h w => comp_ext e h w
    · exact compParts_ext r p h
theorem compFields_ext : ∀ (fs : List (String × Expr)) {cap env : List String}, ∀ f p, (f, p) ∈ compFields Γ cap env fs → PartExt p
  | [], cap, env, f, p, h => by simp only [compFields] at h; cases h
  | (g, e) :: r, cap, env, f, p, h => by
    simp only [compFields] at h
    rcases List.mem_cons.1 h with h | h
    · cases h; exact fun i s t h w => comp_ext e h w
    · exact compFields_ext r f p h
theorem compChain_ext : ∀ (arms : List (Pat × Option Expr × Expr)) {cap : List String} {tl : Bool} {env : List String} {ends ends' : List Nat} {s t : St},
    compChain Γ cap tl env arms ends s = some (t, ends') → WF s → ArmsOut s t ends ends'
  | [], cap, tl, env, ends, ends', s, t, h, w => by
    simp only [compChain] at h; cases h
    exact ⟨(matchFailure_ext w).1, [], rfl, List.nodup_nil, fun _ h => by cases h⟩
  | (p, none, b) :: r, cap, tl, env, ends, ends', s, t, h, w => by
    simp only [compChain, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨s1, fails⟩, h1, ⟨env2, n, s2⟩, h2, s3, h3, h4⟩ := h
    have x1 := compTest_ext p h1 w
    have x2 := compBind_ext p h2 x1.ext.wf
    have x3 := comp_ext b h3 x2.1.wf
    exact arm_out x1 (x2.1.trans x3) (armEnd_ext x3.wf n) (compChain_ext r h4)
  | (p, some g, b) :: r, cap, tl, env, ends, ends', s, t, h, w => by
    simp only [compChain, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨s1, fails⟩, h1, ⟨env2, n, s2⟩, h2, s3, h3, s4, h4, h5⟩ := h
    have x1 := compTest_ext p h1 w
    have x2 := compBind_ext p h2 x1.ext.wf
    have x3 := comp_ext g h3 x2.1.wf
    have a := br_adds x3.wf plain_br.1 rfl
    have x4 := comp_ext b h4 a.1.ext.wf
    exact arm_out_when x1 (x2.1.trans x3) a (x4) (armEnd_ext x4.wf n) (compChain_ext r h5)
theorem compSwitch_ext : ∀ (arms : List (Pat × Option Expr × Expr)) {cap : List String} {tl : Bool} {env : List String} {pats : List Pat} {i : Nat} {l l' : Loose} {s t : St},
    compSwitch Γ cap tl env pats arms i l s = some (t, l') → WF s → LooseOut s t l l'
  | [], cap, tl, env, pats, i, l, l', s, t, h, w => by
    simp only [compSwitch] at h; cases h
    exact ⟨.refl w, ⟨[], rfl⟩, [], [], rfl, rfl, List.nodup_nil, fun _ h => by cases h⟩
  | (p, none, b) :: r, cap, tl, env, pats, i, l, l', s, t, h, w => by
    simp only [compSwitch, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨s1, fails⟩, h1, ⟨env2, n, s2⟩, h2, s3, h3, h4⟩ := h
    have x0 := here_ext w
    have x1 : TestOut s.here s1 [] fails := subTest_ext (p := p) h1 x0.1.wf (fun ps h => testAll_ext ps h)
    have x2 := compBind_ext p h2 x1.ext.wf
    have x3 := comp_ext b h3 x2.1.wf
    exact loose_out (nxt := nextArm Γ i (armSlot Γ p) 0 pats) x0.1 x1 (x2.1.trans x3) n (compSwitch_ext r h4)
  | (p, some g, b) :: r, cap, tl, env, pats, i, l, l', s, t, h, w => by
    simp only [compSwitch, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨s1, fails⟩, h1, ⟨env2, n, s2⟩, h2, s3, h3, s4, h4, h5⟩ := h
    have x0 := here_ext w
    have x1 : TestOut s.here s1 [] fails := subTest_ext (p := p) h1 x0.1.wf (fun ps h => testAll_ext ps h)
    have x2 := compBind_ext p h2 x1.ext.wf
    have x3 := comp_ext g h3 x2.1.wf
    have a := br_adds x3.wf plain_br.1 rfl
    have x4 := comp_ext b h4 a.1.ext.wf
    exact loose_out_when (nxt := nextArm Γ i (armSlot Γ p) 0 pats) x0.1 x1 (x2.1.trans x3) a x4 n (compSwitch_ext r h5)
theorem compArgs_ext : ∀ (args : List Expr) {cap env : List String} {s t : St}, compArgs Γ cap env args s = some t → WF s → Ext s t
  | [], cap, env, s, t, h, w => by simp only [compArgs] at h; cases h; exact ⟨w, Nat.le_refl _, fun _ _ => rfl, no_new rfl⟩
  | a :: r, cap, env, s, t, h, w => by
    simp only [compArgs, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨s1, h1, s2, h2, h3⟩ := h; cases h3
    have x1 := compArgs_ext r h1 w
    have x2 := comp_ext a h2 x1.wf
    exact x1.trans (x2.trans (push_ext x2.wf).1)
end

end Ml
