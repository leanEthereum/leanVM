module

public import LeanVM.Ram.SimPrim.Basic

/-!
# The copy loop

`copyLoopI p rS rE rD` copies the cells `[σ, σ + n)` to `[δ, δ + n)`, the sources below the
destination: by induction on the entries left (`copyLoop_runsTo`), at `5a + 2` per entry.
-/

namespace LeanVM.Ram

open LeanVM.Cost (MachineValue MachineProgram Term PrimitiveOperation limbs_mono one_le_limbs)

open LeanVM.Machine (Instruction Program State Op limbs)

@[expose] public section

/-- The copy loop: `[σ, σ + n)` to `δ`, `rS` and `rD` advanced past them, the other cells but the
scratch registers `rV`, `rC`, `rT` and the copies unchanged. -/
theorem copyLoop_runsTo {Q : Program} {s : State} {p σ n δ H a : ℕ}
    (hc : CodeAt Q p (copyLoopI p rS rE rD)) (hpc : s.pc = p) (hS : s.m rS = σ)
    (hE : s.m rE = σ + n) (hD : s.m rD = δ) (h1 : s.m rOne = 1) (hεδ : σ + n ≤ δ)
    (hreg : regEnd ≤ σ) (hH : δ + n ≤ H) (ha : limbs H ≤ a) :
    RunsTo Q s (n * (5 * a + 2) + a + 4) fun s' ↦ s'.pc = p + 9 ∧ s'.m rS = σ + n ∧
      s'.m rD = δ + n ∧ (∀ k, k < n → s'.m (δ + k) = s.m (σ + k)) ∧
      ∀ x, x ≠ rS → x ≠ rD → x ≠ rV → x ≠ rC → x ≠ rT → x < δ ∨ δ + n ≤ x →
        s'.m x = s.m x := by
  have ha1 : 1 ≤ a := (one_le_limbs _).trans ha
  set ε := σ + n with hε
  -- the loop's head at `p + 6`, `j` entries copied
  let I : ℕ → State → Prop := fun r s₁ ↦ ∃ j, j + r = n ∧ s₁.pc = p + 6 ∧ s₁.m rS = σ + j ∧
    s₁.m rD = δ + j ∧ s₁.m rE = ε ∧ s₁.m rOne = 1 ∧
    (∀ k, k < j → s₁.m (δ + k) = s.m (σ + k)) ∧
    (∀ x, x ≠ rS → x ≠ rD → x ≠ rV → x ≠ rC → x ≠ rT → x < δ ∨ δ + j ≤ x → s₁.m x = s.m x) ∧
    s₁.cost ≤ s.cost + 2 + j * (5 * a + 2)
  have hround : ∀ r s₁, I (r + 1) s₁ → Reaches Q s₁ (I r) := by
    rintro r s₁ ⟨j, hj, hpc₁, hS₁, hD₁, hE₁, h1₁, hcp, hkeep, hcost⟩
    have hlt : σ + j < ε := by omega
    have hsrc : s₁.m (σ + j) = s.m (σ + j) := hkeep _ (by simp only [rS, regEnd] at *; omega)
      (by simp only [rD, regEnd] at *; omega) (by simp only [rV, regEnd] at *; omega)
      (by simp only [rC, regEnd] at *; omega) (by simp only [rT, regEnd] at *; omega)
      (.inl (by omega))
    have hrun : RunsTo Q s₁ (5 * a + 2) fun s₂ ↦ s₂.pc = p + 6 ∧ s₂.m rS = σ + (j + 1) ∧
        s₂.m rD = δ + (j + 1) ∧ s₂.m rE = ε ∧ s₂.m rOne = 1 ∧
        (∀ k, k < j + 1 → s₂.m (δ + k) = s.m (σ + k)) ∧
        (∀ x, x ≠ rS → x ≠ rD → x ≠ rV → x ≠ rC → x ≠ rT → x < δ ∨ δ + (j + 1) ≤ x →
          s₂.m x = s.m x) := by
      rstep hc 6 a [hpc₁, hS₁, hD₁, hE₁, h1₁]
      rstep hc 7 1 [hS₁, hD₁, hE₁, h1₁, hlt]
      rstep hc 8 1 [hS₁, hD₁, hE₁, h1₁, hlt]
      rstep hc 2 a [hS₁, hD₁, hE₁, h1₁, hlt]
      rstep hc 3 a [hS₁, hD₁, hE₁, h1₁, hlt]
      rstep hc 4 a [hS₁, hD₁, hE₁, h1₁, hlt]
      rstep hc 5 a [hS₁, hD₁, hE₁, h1₁, hlt]
      refine RunsTo.stop ⟨by step_close [], by step_close [hS₁],
        by step_close [hD₁],
        by step_simp [hE₁], by step_simp [h1₁], fun k hk ↦ ?_, fun x h₁ h₂ h₃ h₄ h₅ h₆ ↦ ?_⟩
      · by_cases hkj : k = j
        · subst hkj; step_simp [hS₁, hD₁, hsrc]
        · step_simp [hS₁, hD₁]
          exact hcp k (by omega)
      · step_simp [hS₁, hD₁]
        exact hkeep x h₁ h₂ h₃ h₄ h₅ (by omega)
    exact Reaches.mono hrun fun s₂ ⟨hc₂, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ ↦
      ⟨j + 1, by omega, h₁, h₂, h₃, h₄, h₅, h₆, h₇, by
        have : (j + 1) * (5 * a + 2) = j * (5 * a + 2) + (5 * a + 2) := Nat.succ_mul _ _
        omega⟩
  have hexit : ∀ s₁, I 0 s₁ → Reaches Q s₁ fun s' ↦
      s'.cost ≤ s.cost + (n * (5 * a + 2) + a + 4) ∧ s'.pc = p + 9 ∧ s'.m rS = ε ∧
      s'.m rD = δ + n ∧ (∀ k, k < n → s'.m (δ + k) = s.m (σ + k)) ∧
      ∀ x, x ≠ rS → x ≠ rD → x ≠ rV → x ≠ rC → x ≠ rT → x < δ ∨ δ + n ≤ x →
        s'.m x = s.m x := by
    rintro s₁ ⟨j, hj, hpc₁, hS₁, hD₁, hE₁, h1₁, hcp, hkeep, hcost⟩
    have hjn : j = n := by omega
    subst j
    have hge : ¬ σ + n < ε := by omega
    have hrun : RunsTo Q s₁ (a + 2) fun s₂ ↦ s₂.pc = p + 9 ∧ s₂.m rS = ε ∧ s₂.m rD = δ + n ∧
        (∀ k, k < n → s₂.m (δ + k) = s.m (σ + k)) ∧
        ∀ x, x ≠ rS → x ≠ rD → x ≠ rV → x ≠ rC → x ≠ rT → x < δ ∨ δ + n ≤ x →
          s₂.m x = s.m x := by
      rstep hc 6 a [hpc₁, hS₁, hD₁, hE₁, h1₁]
      rstep hc 7 1 [hS₁, hD₁, hE₁, h1₁, hge]
      rstep hc 8 1 [hS₁, hD₁, hE₁, h1₁, hge]
      refine RunsTo.stop ⟨by step_close [], by step_close [hS₁],
        by step_close [hD₁], fun k hk ↦ ?_, fun x h₁ h₂ h₃ h₄ h₅ h₆ ↦ ?_⟩
      · step_simp []
        exact hcp k hk
      · step_simp []
        exact hkeep x h₁ h₂ h₃ h₄ h₅ h₆
    exact Reaches.mono hrun fun s₂ ⟨hc₂, h⟩ ↦ ⟨by
      have : n * (5 * a + 2) + (a + 2) + 2 = n * (5 * a + 2) + a + 4 := by omega
      omega, h⟩
  have hentry : RunsTo Q s 2 (I n) := by
    rstep hc 0 1 [hpc]
    rstep hc 1 1 [hpc, h1]
    exact RunsTo.stop ⟨0, by omega, by simp, by step_simp [hS], by step_simp [hD],
      by step_simp [hE], by step_simp [h1], fun k hk ↦ absurd hk (Nat.not_lt_zero _),
      fun x _ _ _ _ h₅ _ ↦ by step_simp [], by simp⟩
  exact Reaches.trans (Reaches.mono hentry fun s₁ h ↦
    (Reaches.loop I hround hexit n s₁ h.2).mono fun s₂ h₂ ↦ ⟨by omega, h₂.2⟩)

/-- Rewrites a cell the copy loop left (`copyLoop_runsTo`'s last fact `h`) to its value before. -/
macro "keep_rw " h:term:max x:term:max : tactic => `(tactic|
  rw [$h $x (by reg_omega) (by reg_omega) (by reg_omega) (by reg_omega) (by reg_omega)
    (by reg_omega)])

end

end LeanVM.Ram
