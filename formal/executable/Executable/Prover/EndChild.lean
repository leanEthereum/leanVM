module

public import Executable.Prover.Executable
public import Guest.Child.Deployed
public import Guest.WithHash
public import Guest.ExperimentBridge
public import Guest.AcceptableChild
public import Executable.FiatShamir.WithHashProver
public import Zkvm.EndToEnd.Errors
public import VCVio.OracleComp.QueryTracking.RandomOracle.Basic
public import VCVio.OracleComp.QueryTracking.QueryBound.Basic

-- Executable/Prover/EndChild.lean
open Snark

section

@[expose] public section

/-!
# The honest prover's children

A child carrying an honest proof (`HonestChild`) carries the executable prover's proof, with the
deployed Keccak, of an execution of the guest program; `GuestChildComplete` says such a child is
acceptable. That proof is the two-call prover's (`honestProofWithDeployedKeccak_eq_withHash`), and
the statement's honest prover is the specification at a child's witness on every valid execution
within the cap, at a valid rate, and makes no proof elsewhere (`childSpec_prove`), so
`Child.childOk_of_spec` (`Guest/Child/Deployed.lean`) proves
`LeanVM.Guest.Budget.guest_child_complete : GuestChildComplete`. Where the verifier accepts the
honest proof, the deferring verifier accepts it with exactly one claim, a true one
(`LeanVM.verifyDeferred_of_leanVmVerifier`), so a child carrying it that `NodeRelation` admits has
a true fresh claim (`Completeness.freshClaim_holds_of_leanVmVerifier`, `Guest/FreshClaim.lean`).
-/

namespace LeanVM.Guest.Completeness

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile Iop LeanVM.Protocol.Verifier LeanVM.Node

/-- **A child carrying an honest proof**: its fresh claim on the bytecode is true, and its proof
is the honest prover's, with the deployed Keccak, of an execution of the guest program on its
statement's digest under the deployed seed. Every such child that `NodeRelation` admits is
acceptable (`acceptableChildren_of_honest`). -/
def HonestChild (child : Child) : Prop :=
  let input := PublicInput.ofDigest (statementDigest (deployedSeed guestProgram) child.statement)
  child.freshClaim.Holds (bytecodeWords guestProgram) ∧
    ∃ (execution : Execution guestProgram) (ρ : ℕ),
      LeanVM.Prover.prove (m := Id) keccakF1600 guestProgram input execution ρ (2 ^ 35) =
        some child.proof

/-- **A child carrying an honest proof is one the guest program accepts** under the deployed seed,
wherever its deferred claim has the bytecode's shape and the deferring verifier accepts its proof
with its fresh claim (`ChildrenProven`'s two conditions). Proved by
`LeanVM.Guest.Budget.guest_child_complete`. -/
def GuestChildComplete : Prop :=
  ∀ child : Child, HonestChild child →
    child.statement.deferredClaim.HasBytecodeShape (bytecodeWords guestProgram) →
    verifyDeferred (bytecodeWords guestProgram) (deployedSeed guestProgram)
      (statementDigest (deployedSeed guestProgram) child.statement) child.freshClaim child.proof =
        true →
    AcceptableChild (bytecodeWords guestProgram) (deployedSeed guestProgram) child

end LeanVM.Guest.Completeness

namespace LeanVM.Guest.Budget

open OracleComp OracleSpec
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile Iop LeanVM.Protocol.Verifier Snark.Rom

/-- The honest proof over the deployed Keccak-f[1600] is the two-call prover's with the deployed
Keccak-256 and Keccak-f[1600]. -/
theorem honestProofWithDeployedKeccak_eq_withHash (prog : LeanIsaProgram) (input : PublicInput)
    (t : Execution prog) (ρ fuel : ℕ) :
    LeanVM.Prover.prove (m := Id) keccakF1600 prog input t ρ fuel =
      honestProofWithDeployedKeccakWithHash proverWithHash prog input t ρ fuel := by
  simp only [honestProofWithDeployedKeccakWithHash,
    Prover.prove_eq_withHash, proverWithHash, simulateQ_proveWithHash]
  have h1 : implH deployedKeccakCalls = keccak256With (m := Id) keccakF1600 := by funext x; rfl
  have h2 : implF deployedKeccakCalls = keccakF1600 := by funext x; rfl
  rw [h1, h2]
  rfl

end LeanVM.Guest.Budget

namespace LeanVM.Prover

open LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanVM.Protocol
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.LeanIsa
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Complete LeanVM.Guest.Child

section Prove

/-- **Everywhere, the prover is the specification at a child's witness or makes no proof.** -/
theorem childSpec_prove (prog : LeanIsaProgram) (input : PublicInput) (t : Execution prog) (ρ
    fuel : ℕ) :
    ChildSpec oracleProver prog input t ρ fuel := by
  by_cases h : ValidExecution prog input t ∧ t.committedSize ≤ 2 ^ 30 ∧ 1 ≤ ρ ∧ ρ ≤ 4
  · exact .inr ⟨_, _, childFor_trace h.1 h.2.1 h.2.2, prove_eq_honestComp h.1 h.2.1 h.2.2 fuel⟩
  · left
    show proveWithHash callKeccak256 callKeccakF1600 prog input t ρ fuel = pure none
    unfold proveWithHash
    cases hW : witness? prog input t with
    | none => rfl
    | some W =>
      have hs := (isSome_witness?_iff prog input t).mp (by rw [hW]; rfl)
      have hρ : ¬ (1 ≤ ρ ∧ ρ ≤ 4) := fun hρ ↦ h ⟨hs.1, hs.2, hρ⟩
      simp only [hρ, ↓reduceIte]

end Prove

end LeanVM.Prover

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
