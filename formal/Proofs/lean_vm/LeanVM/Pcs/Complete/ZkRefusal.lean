module

public import LeanVM.Pcs.Complete.ZkExperiment

/-!
# The refusals of the honest prover in the zero-knowledge layout are rare

`zkRefusal_le`: in the random-permutation model, against an adversary of `Q` calls, the honest
prover of the zero-knowledge layout refuses (every commitment it tries has an out-of-domain
coordinate in `K`, or the opening it makes has a fold challenge of level `0` in `K`) on an
admitted layout and a point that hides the data with probability at most
`2^-120 + (Q + 2^51) / 2^189`.
-/

-- WORK IN PROGRESS: remove this option with the last `sorry` of the file.
set_option warningAsError false

@[expose] public section

namespace LeanPcs.Complete

/-- **The refusals have probability at most `ρ Q`** against every adversary of `Q` calls of `π`
and `π⁻¹`: the layout admitted, the point hiding the data, and the honest prover refusing. -/
def ZkRefusalAtMost (ρ : ℕ → ℚ) : Prop :=
  ∀ (adversary : ZkCompletenessAdversary) (Q : ℕ), adversary.CallsAtMost Q →
    Rpm.Pr (Rpm.run (zkRefusalExperiment adversary))
      (fun o ↦ o.1 = true ∧ o.2.1 = true ∧ o.2.2 = true) ≤ ρ Q

/-- The bound on the refusals that `LeanPcs.ZkCompleteness` leaves room for. -/
def zkRefusalBound (Q : ℕ) : ℚ := 1 / 2 ^ 120 + ((Q : ℚ) + 2 ^ 51) / 2 ^ 189

/-- **The refusals are rare.** -/
theorem zkRefusal_le : ZkRefusalAtMost zkRefusalBound := by
  sorry

end LeanPcs.Complete

end
