/-
  Executable.Prover.EndExec

  The executor and the guest's prover on children carrying the executable prover's proofs.
-/

module

public import Executable.Prover.EndChild
public import Guest.EndExecFinal
public import Guest.FreshClaim
public import Executable.Statement.LeanVmGuestProver

@[expose] public section

/-!
# Completeness on honest children, and the guest's prover

A child carrying an honest proof (`HonestChild`) is one the guest program accepts
(`AcceptableChild`) under the deployed IV: `NodeRelation`'s `ChildrenProven` gives its deferred
claim's shape and the deferring verifier's acceptance with its fresh claim, and
`guest_child_complete` the rest (`acceptableChildren_of_honest`). So the executor runs the guest
program to completion on honest children with no collision alternative
(`guestExecution_complete_on_honest_children`, and `guestExecution_complete_on_verified_honest_children`
for children the deployed verifier accepts, their fresh claims true by
`freshClaim_holds_of_leanVmVerifier`). `GuestChoice.toChoice_valid`: on a guest choice in scope,
`guestExecution` returns a valid execution within the cap, which `guestProve` proves with the
executable prover, so `LeanVM.completeness_of_choice` gives `GuestProverComplete`
(`executable/Executable.lean`).
-/

namespace LeanVM.Guest.Completeness

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakHash LeanVM.Node LeanVM.Guest

/-- Children carrying honest proofs are children the guest program accepts, under the deployed
IV. -/
theorem acceptableChildren_of_honest {statement : NodeStatement} {witness : NodeWitness}
    (hRelation : NodeRelation (bytecodeWords guestProgram) (deployedIv guestProgram) statement
      witness)
    (hHonest : ∀ child ∈ witness.children, HonestChild child) :
    ∀ child ∈ witness.children,
      AcceptableChild (bytecodeWords guestProgram) (deployedIv guestProgram) child :=
  fun child hc ↦
    Budget.guest_child_complete child (hHonest child hc) (hRelation.child_shapes child hc).2
      (childrenProven_of_nodeRelation hRelation child hc)

end LeanVM.Guest.Completeness

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Node Common
open LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Guest.Completeness
open LeanVM.Prover.Exec

/-- **The executor runs the guest program to completion on the statement's advice on honest
children**, with no collision alternative: a node within the deployed limits whose children carry
honest proofs (`HonestChild`) has acceptable children (`acceptableChildren_of_honest`). -/
theorem guestExecution_complete_on_honest_children (s : NodeStatement) (w : NodeWitness)
    (hrel : NodeRelation (bytecodeWords guestProgram) (deployedIv guestProgram) s w)
    (hlim : DeployedLimits s w) (hon : ∀ child ∈ w.children, HonestChild child) :
    ∃ execution, guestExecution guestProgram s w = .ok execution ∧
      ValidExecution guestProgram
        (PublicInput.ofDigest (statementDigest (deployedIv guestProgram) s)) execution ∧
      WithinLimits execution ∧ execution.committedSize ≤ 2 ^ 30 :=
  let ⟨t, he, hv, hl, hsz⟩ := honestExecution_complete_of_childrenOk execGaps s w hrel hlim
    (acceptableChildren_of_honest hrel hon)
  ⟨t, (prover_guestExecution_eq s w).trans he, hv, hl, hsz⟩

/-- **The executor runs the guest program to completion on the statement's advice on children
carrying the honest prover's proofs that the deployed verifier accepts**, with no collision
alternative: each child's fresh claim is true (`freshClaim_holds_of_leanVmVerifier`), so it is a
`HonestChild`. -/
theorem guestExecution_complete_on_verified_honest_children (s : NodeStatement) (w : NodeWitness)
    (hrel : NodeRelation (bytecodeWords guestProgram) (deployedIv guestProgram) s w)
    (hlim : DeployedLimits s w)
    (hon : ∀ child ∈ w.children,
      let input := PublicInput.ofDigest (statementDigest (deployedIv guestProgram) child.statement)
      (∃ (execution : Execution guestProgram) (ρ : ℕ),
        LeanVM.Prover.prove (m := Id) keccakF1600 guestProgram input execution ρ (2 ^ 35) =
          some child.proof) ∧
      leanVmVerifier (m := Id) keccakF1600 guestProgram input child.proof = true) :
    ∃ execution, guestExecution guestProgram s w = .ok execution ∧
      ValidExecution guestProgram
        (PublicInput.ofDigest (statementDigest (deployedIv guestProgram) s)) execution ∧
      WithinLimits execution ∧ execution.committedSize ≤ 2 ^ 30 :=
  guestExecution_complete_on_honest_children s w hrel hlim fun child hc ↦
    ⟨freshClaim_holds_of_leanVmVerifier hrel hc (hon child hc).2, (hon child hc).1⟩

end LeanVM.Guest.EndExec

namespace LeanVM.Guest.Completeness

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Node

/-- The execution the guest's prover proves on a choice: `guestExecution`'s, or any where the
executor stops. -/
def GuestChoice.execution (c : GuestChoice) : Execution guestProgram :=
  (guestExecution guestProgram c.statement c.witness).toOption.getD ⟨0, fun _ ↦ 0, 0⟩

/-- The completeness choice of a guest choice: the guest program on the statement's digest, at
the choice's execution and rate. -/
def GuestChoice.toChoice (c : GuestChoice) : CompletenessChoice :=
  ⟨guestProgram, PublicInput.ofDigest (statementDigest (deployedIv guestProgram) c.statement),
    c.execution, c.ρ⟩

/-- **A guest choice in scope is a completeness choice in scope, its prover the honest one**: the
executor's run is a valid execution within the cap (`GuestExecutionComplete`, no child's openings
colliding), which `guestProve` proves with the honest prover. -/
theorem GuestChoice.toChoice_valid (hE : GuestExecutionComplete) {c : GuestChoice} (hc : c.Valid) :
    c.toChoice.Valid ∧
      guestProve Common.queryPermutation guestProgram c.statement c.witness c.ρ (2 ^ 35) =
        Prover.prove Common.queryPermutation c.toChoice.program c.toChoice.input
          c.toChoice.execution c.toChoice.ρ (2 ^ 35) := by
  obtain ⟨hrel, hlim, hρ1, hρ4, hnc⟩ := hc
  obtain ⟨t, he, hv, -, hsz⟩ := (hE c.statement c.witness hrel hlim).resolve_right
    fun ⟨child, hchild, hcol⟩ ↦ hnc child hchild hcol
  have hx : c.execution = t := by
    rw [GuestChoice.execution, he]
    rfl
  rw [GuestChoice.toChoice, hx]
  exact ⟨⟨hv, hsz, hρ1, hρ4⟩, by rw [guestProve, he]⟩

end LeanVM.Guest.Completeness

end
