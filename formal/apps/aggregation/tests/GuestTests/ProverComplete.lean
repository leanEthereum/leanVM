import Guest.Statement.LeanVmGuestProver
import Guest.Prover.EndChild
import Zkvm.EndToEnd.Complete.Fixed

/-!
# The guest's prover's completeness on a fixed choice

`GuestProverComplete` at the adversary that outputs a choice without a query, at `Q = 0`: on a
choice in scope, the guest's prover makes no proof, or the verifier rejects it, with probability at
most `2^-256`. And the guest's prover's step, locked: a child carrying the executable prover's
proof is acceptable (`LeanVM.Guest.Budget.guest_child_complete`, `Guest/Prover/EndChild.lean`).
-/

namespace GuestTests.ProverComplete

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol Common.KeccakHash
open LeanVM.Node LeanVM.Guest LeanVM.Guest.Completeness
open Common (runWithRandomPermutation queryPermutation)
open OracleComp
open scoped ENNReal

/-- **On a fixed choice in scope, the guest's proof is rejected with probability at most
`2^-256`.** -/
theorem fixed (h : GuestProverComplete) {c : GuestChoice} (hc : c.Valid) :
    Pr{let accepted ← runWithRandomPermutation (proveAndVerify guestProgram
        (PublicInput.ofDigest (statementDigest (deployedIv guestProgram) c.statement))
        (guestProve queryPermutation guestProgram c.statement c.witness c.ρ (2 ^ 35)))}[
        accepted = false] ≤ (2 : ℝ≥0∞)⁻¹ ^ 256 := by
  have hexp : guestCompletenessExperiment (pure c) = (fun v ↦ (c, v)) <$> runWithRandomPermutation
      (proveAndVerify guestProgram
        (PublicInput.ofDigest (statementDigest (deployedIv guestProgram) c.statement))
        (guestProve queryPermutation guestProgram c.statement c.witness c.ρ (2 ^ 35))) := by
    unfold guestCompletenessExperiment runWithRandomPermutation
    rw [pure_bind, bind_pure_comp, simulateQ_map, StateT.run'_eq, StateT.run'_eq, StateT.run_map,
      Functor.map_map, Functor.map_map]
  have h0 := h (pure c) 0 trivial
  rw [hexp, prEvent_map] at h0
  refine le_trans (le_of_eq ?_) (h0.trans Rpm.completenessBound_zero_le)
  simp only [hc, true_and]

end GuestTests.ProverComplete

/--
info: 'LeanVM.Guest.Budget.guest_child_complete' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms LeanVM.Guest.Budget.guest_child_complete
