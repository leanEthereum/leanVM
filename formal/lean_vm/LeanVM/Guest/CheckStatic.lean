/-
  LeanVM.Guest.CheckStatic

  A window's static checks: the parts of `checkWin` that do not run its code.
-/

module

public import LeanVM.Guest.CheckSound

/-!
# The windows' static checks

What the completeness and frame proofs read off a function's windows' checks is static: each
window's cells consecutive (`Cert.contOk`), its insertions (`Cert.insOk`), and at the first window
the parameters at cells `2, 3, …` (`runAt`). `StaticOk` is that part of every window's `checkWin`
(`winStatic_of`), decided on its own (`staticAll`) without running the windows' code.
-/

namespace LeanVM.Guest.Check

open LeanVM.Guest.Exec

@[expose] public section

/-- Window `i`'s static checks: its cells follow the window before's, its insertions, and at the
first window the parameters at the cells from `2`. -/
noncomputable def winStatic (cf : Core.Fn) (C : Cert) (i : ℕ) : Bool :=
  C.contOk i && C.insOk (listElementOrDefault C.ins i []) &&
    (bif i == 0 then (C.locAt i).seq fun loc ↦ runAt loc 2 cf.params else true)

/-- Every window's static checks, as one test. -/
noncomputable def staticAll (cf : Core.Fn) (C : Cert) : Bool :=
  (List.range (C.cuts.length + 1)).all (winStatic cf C)

/-- Every window of a function passes its static checks. -/
def StaticOk (cf : Core.Fn) (C : Cert) : Prop := ∀ i ≤ C.cuts.length, winStatic cf C i = true

theorem staticOk_of_all {cf : Core.Fn} {C : Cert} (h : staticAll cf C = true) : StaticOk cf C :=
  fun i hi ↦ List.all_eq_true.mp h i (List.mem_range.mpr (Nat.lt_succ_of_le hi))

variable {G : Glob} {f : CompiledFunction} {cf : Core.Fn} {C : Cert}

/-- A window's check passes its static checks. -/
theorem winStatic_of {main : Bool} {i : ℕ} (hc : checkWin G f cf C main i = true) : winStatic cf C i = true := by
  unfold checkWin at hc
  rcases hR : execWinS C.facts f (C.cutAt i).J (C.cutAt i).env ((C.succAt i).drop 1) (C.endAt f i) with
    ⟨segs, dead⟩
  rw [hR] at hc
  simp only [listSeq_eq, Trie.seq_eq, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, -⟩, -⟩, h0⟩, -⟩ := hc
  simp only [winStatic, Trie.seq_eq, Bool.and_eq_true]
  refine ⟨⟨h1, h2⟩, ?_⟩
  cases hi : (i == 0)
  · rfl
  · rw [hi] at h0
    simp only [Bool.cond_true, Bool.and_eq_true] at h0
    simpa [Trie.seq_eq] using h0.1

theorem winStatic_parts {i : ℕ} (h : winStatic cf C i = true) :
    C.contOk i = true ∧ C.insOk (listElementOrDefault C.ins i []) = true := by
  simp only [winStatic, Trie.seq_eq, Bool.and_eq_true] at h
  exact h.1

/-- The windows' cells are consecutive. -/
theorem StaticOk.cont (hs : StaticOk cf C) : Cont C C.cuts.length := by
  refine ⟨?_, fun i hi ↦ ?_⟩
  · have := (winStatic_parts (hs 0 (Nat.zero_le _))).1
    simp only [Cert.contOk, beq_self_eq_true, Bool.cond_true, Bool.and_eq_true, beq_iff_eq] at this
    exact this.1
  · have := (winStatic_parts (hs i (by omega))).1
    simp only [Cert.contOk, Nat.blt_eq.mpr hi, Bool.cond_true, Bool.and_eq_true, beq_iff_eq] at this
    exact this.2

/-- A window's insertions. -/
theorem StaticOk.ins (hs : StaticOk cf C) {i : ℕ} (hi : i ≤ C.cuts.length) :
    C.insOk (listElementOrDefault C.ins i []) = true :=
  (winStatic_parts (hs i hi)).2

/-- The first window places the parameters at cells `2, 3, …`. -/
theorem StaticOk.params (hs : StaticOk cf C) :
    ∀ m (hm : m < cf.params.length), C.locs.getD cf.params[m].idx 0 = 2 + m := by
  have hcont := hs.cont
  have h := hs 0 (Nat.zero_le _)
  have hins := (winStatic_parts h).2
  simp only [winStatic, Trie.seq_eq, Bool.and_eq_true, beq_self_eq_true, Bool.cond_true] at h
  intro m hm
  have := runAt_sound h.2 m hm
  unfold cellOf at this
  rcases hg : getF (C.locAt 0) cf.params[m].idx with _ | c
  · rw [hg, Option.getD_none] at this; omega
  · rw [hg, Option.getD_some] at this
    rw [locAt_val hcont (Nat.zero_le _) hins rfl hg, this]

end

end LeanVM.Guest.Check
