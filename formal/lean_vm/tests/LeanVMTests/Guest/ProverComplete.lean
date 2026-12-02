import Common.FieldBridge
import Statement.Corollaries
import Common.Probability
import Common.RandomPermutation

/-!
# The guest's prover's completeness on a fixed choice

`GuestProverComplete` at the adversary that outputs a choice without a query, at `Q = 0`: on a
choice in scope, the guest's prover makes no proof, or the verifier rejects it, with probability at
most `2^-256`.
-/

namespace LeanVMTests.Guest.ProverComplete

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Node LeanVM.Guest LeanVM.Guest.Completeness

set_option exponentiation.threshold 512 in
/-- **On a fixed choice in scope, the guest's proof is rejected with probability at most
`2^-256`.** -/
theorem fixed (h : GuestProverComplete) {c : GuestChoice} (hc : c.Valid) :
    Rpm.Pr (Rpm.run (proveAndVerify Rpm.queryPermutation guestProgram
        (PublicInput.ofDigest (statementDigest (deployedIv guestProgram) c.statement))
        (guestProve Rpm.queryPermutation guestProgram c.statement c.witness c.ρ (2 ^ 35))))
      (· = false) ≤ 1 / 2 ^ 256 := by
  have hexp : guestCompletenessExperiment (pure c) = (fun v ↦ (c, v)) <$> proveAndVerify
      Rpm.queryPermutation guestProgram
      (PublicInput.ofDigest (statementDigest (deployedIv guestProgram) c.statement))
      (guestProve Rpm.queryPermutation guestProgram c.statement c.witness c.ρ (2 ^ 35)) := by
    simp only [guestCompletenessExperiment, pure_bind, map_eq_bind_pure_comp, Function.comp_def]
  have h0 := h (pure c) 0 trivial
  rw [hexp, Rpm.Pr_run_map] at h0
  refine (Rpm.Pr_mono _ fun v hv ↦ ⟨hc, hv⟩).trans (h0.trans ?_)
  unfold completenessBound
  norm_num

end LeanVMTests.Guest.ProverComplete
