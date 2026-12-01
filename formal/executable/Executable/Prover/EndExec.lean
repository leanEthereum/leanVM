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
(`AcceptableChild`) under the deployed seed: `NodeRelation`'s `ChildrenProven` gives its deferred
claim's shape and the deferring verifier's acceptance with its fresh claim, and
`guest_child_complete` the rest (`acceptableChildren_of_honest`). So the executor runs the guest
program to completion on honest children with no collision alternative
(`guestExecution_complete_on_honest_children`, and `guestExecution_complete_on_verified_honest_children`
for children the deployed verifier accepts, their fresh claims true by
`freshClaim_holds_of_leanVmVerifier`). `guestProve_complete`: where `guestExecution` returns an
execution, `guestProve` proves it with the executable prover, its honest script compiled.
-/

namespace LeanVM.Guest.Completeness

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakHash LeanVM.Node LeanVM.Guest

/-- Children carrying honest proofs are children the guest program accepts, under the deployed
seed. -/
theorem acceptableChildren_of_honest {statement : NodeStatement} {witness : NodeWitness}
    (hRelation : NodeRelation (bytecodeWords guestProgram) (deployedSeed guestProgram) statement
      witness)
    (hHonest : ∀ child ∈ witness.children, HonestChild child) :
    ∀ child ∈ witness.children,
      AcceptableChild (bytecodeWords guestProgram) (deployedSeed guestProgram) child :=
  fun child hc ↦
    Budget.guest_child_complete child (hHonest child hc) (hRelation.child_shapes child hc).2
      (childrenProven_of_nodeRelation hRelation child hc)

end LeanVM.Guest.Completeness

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Node
open LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Guest.Completeness
open LeanVM.Prover.Exec
open scoped ENNReal

/-- **The executor runs the guest program to completion on the statement's advice on honest
children**, with no collision alternative: a node within the deployed limits whose children carry
honest proofs (`HonestChild`) has acceptable children (`acceptableChildren_of_honest`). -/
theorem guestExecution_complete_on_honest_children (s : NodeStatement) (w : NodeWitness)
    (hrel : NodeRelation (bytecodeWords guestProgram) (deployedSeed guestProgram) s w)
    (hlim : DeployedLimits s w) (hon : ∀ child ∈ w.children, HonestChild child) :
    ∃ execution, guestExecution guestProgram s w = .ok execution ∧
      ValidExecution guestProgram
        (PublicInput.ofDigest (statementDigest (deployedSeed guestProgram) s)) execution ∧
      WithinLimits execution ∧ execution.committedSize ≤ 2 ^ 30 :=
  let ⟨t, he, hv, hl, hsz⟩ := honestExecution_complete_of_childrenOk execGaps s w hrel hlim
    (acceptableChildren_of_honest hrel hon)
  ⟨t, (prover_guestExecution_eq s w).trans he, hv, hl, hsz⟩

/-- **The executor runs the guest program to completion on the statement's advice on children
carrying the honest prover's proofs that the deployed verifier accepts**, with no collision
alternative: each child's fresh claim is true (`freshClaim_holds_of_leanVmVerifier`), so it is a
`HonestChild`. -/
theorem guestExecution_complete_on_verified_honest_children (s : NodeStatement) (w : NodeWitness)
    (hrel : NodeRelation (bytecodeWords guestProgram) (deployedSeed guestProgram) s w)
    (hlim : DeployedLimits s w)
    (hon : ∀ child ∈ w.children,
      let input := PublicInput.ofDigest (statementDigest (deployedSeed guestProgram) child.statement)
      (∃ (execution : Execution guestProgram) (ρ : ℕ),
        LeanVM.Prover.prove (m := Id) keccakF1600 guestProgram input execution ρ (2 ^ 35) =
          some child.proof) ∧
      leanVmVerifier (m := Id) keccakF1600 guestProgram input child.proof = true) :
    ∃ execution, guestExecution guestProgram s w = .ok execution ∧
      ValidExecution guestProgram
        (PublicInput.ofDigest (statementDigest (deployedSeed guestProgram) s)) execution ∧
      WithinLimits execution ∧ execution.committedSize ≤ 2 ^ 30 :=
  guestExecution_complete_on_honest_children s w hrel hlim fun child hc ↦
    ⟨freshClaim_holds_of_leanVmVerifier hrel hc (hon child hc).2, (hon child hc).1⟩

open OracleComp OracleSpec in
/-- **The guest's prover makes the honest prover's proof of its execution**: where `guestExecution`
returns `t`, `guestProve`'s proof is rejected or not made exactly as the executable prover's proof
of `t`, which is its honest script compiled (`ProveRunsExecutableScript`, `IsHonest`), so
`Completeness` bounds it, for any program `guest`. -/
theorem guestProve_complete {guest : LeanIsaProgram} {s : NodeStatement} {w : NodeWitness}
    {t : Execution guest} (he : guestExecution guest s w = .ok t)
    (hv : ValidExecution guest (PublicInput.ofDigest (statementDigest (deployedSeed guest) s)) t)
    (hl : WithinLimits t) (hsz : t.committedSize ≤ 2 ^ 30) {ρ : ℕ} (hρ : 1 ≤ ρ ∧ ρ ≤ 4)
    (hC : LeanVM.Completeness) (hH : LeanVM.IsHonest LeanVM.Prover.executableScript)
    (hR : LeanVM.ProveRunsExecutableScript) :
    let input := PublicInput.ofDigest (statementDigest (deployedSeed guest) s)
    Pr{let accepted ← completenessExperiment guest input
        (guestProve Common.queryPermutation guest s w ρ (2 ^ 35))}[accepted = false] ≤
      (2 : ℝ≥0∞)⁻¹ ^ 256 := by
  have hp : guestProve Common.queryPermutation guest s w ρ (2 ^ 35) =
      LeanVM.Prover.prove Common.queryPermutation guest
        (PublicInput.ofDigest (statementDigest (deployedSeed guest) s)) t ρ (2 ^ 35) := by
    simp only [guestProve, he]
  intro input
  rw [hp, hR Common.queryPermutation guest _ t ρ (2 ^ 35) hv hsz hρ]
  exact hC _ hH _ _ t ρ hv hl hsz hρ

end LeanVM.Guest.EndExec

end
