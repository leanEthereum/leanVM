module

public import LeanVM.Prover.End
public import LeanVM.Guest.Child.Deployed
public import LeanVM.Guest.WithHash
public import LeanVM.Guest.ExperimentBridge
public import LeanVM.Guest.AcceptableChild

-- LeanVM/Prover/EndChild.lean
section

@[expose] public section

/-!
# The honest prover's children

The statement's honest prover is the specification at a child's witness on every valid execution
within the cap, at a valid rate, and makes no proof elsewhere (`childSpec_prove`), so
`Child.childOk_of_spec` (`LeanVM/Guest/Child/Deployed.lean`) proves
`LeanVM.Guest.Budget.guest_child_complete : GuestChildComplete`. Where the verifier accepts the
honest proof, the deferring verifier accepts it with exactly one claim, a true one
(`LeanVM.verifyDeferred_of_leanVmVerifier`), so a child carrying it that `NodeRelation` admits has
a true fresh claim (`Completeness.freshClaim_holds_of_leanVmVerifier`, `Guest/HonestChildren.lean`).
-/

namespace LeanVM

open LeanVM.Prover

/-- **The honest prover's proofs of guest executions are children the guest accepts**:
`GuestChildComplete` for `LeanVM.Prover.prove`. -/
theorem Guest.Budget.guest_child_complete : Guest.Completeness.GuestChildComplete := by
  intro child hHonest hShape hVerifies
  obtain ⟨hHolds, execution, ρ, hSome⟩ := hHonest
  rw [Guest.Budget.honestProofWithDeployedKeccak_eq_withHash] at hSome
  exact Guest.Child.childOk_of_spec (childSpec_prove _ _ execution ρ _) hShape hHolds hSome hVerifies

end LeanVM

end

end
