/-
  LeanVM.Guest.ExecBackendGuest

  The executor runs the guest program to completion on the statement's advice: `Statement/`'s
  `GuestExecutionComplete`, at the guest's world `W0`, through the back end.
-/

module

public import LeanVM.Guest.ExecBackend
public import LeanVM.Guest.Compiled.Cpl.ExecW0
public import LeanVM.Guest.Compiled.Cpl.WholeChecked
public import LeanVM.Guest.Compiled.K.TAll
public import LeanVM.Guest.CoreMode.Gen.All

/-!
# The executor on the guest

* `moded_guest`: every reference run of the guest is moded (`CoreMode.moded_ref`, from the heap
  certificates and the families, kernel-checked per function).
* `backendOk_W0`: the back end compiles the guest's traced program to `guestAssembled`, its
  constant parameters already found (`KEval.guest_compileTraced_ok`, `KEval.withConstTable_guest`),
  the checked back end accepts `W0` (`Cpl.guest_compileChecked`), and the assembled program's main
  frame and hints are the statement's advice (`KEval.guestAssembled_mainFrame_ok`,
  `KEval.guestAssembled_hints_ok`), each kernel-checked function by function (`Guest/Compiled/K/`).
* `guestExecution_complete_holds : GuestExecutionComplete`, by `guestExecution_complete_of` at
  `W0` (`Cpl.runOk_W0 moded_guest`); on children carrying honest proofs, with no collision
  alternative, `guestExecution_complete_on_honest_children` and
  `guestExecution_complete_on_verified_honest_children`.
* `Budget.guest_complete`: the guest is complete within the deployed budget; `guest_complete_numeric`
  at `deployedBvAt`; `guest_complete_on_acceptable_children : GuestCompleteOnAcceptableChildren`,
  at any seed.
-/

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Core LeanVM.Node
open LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Guest.Completeness
open LeanVM.Guest.Compiled.Cpl (W0 keyedG guestAssembled)

@[expose] public section

/-- **Every reference run of the guest is moded.** -/
theorem moded_guest : Compiled.Cpl.ModedGuest := fun _ hr ↦ CoreMode.moded_ref hr

/-- **The guest through the back end at `W0`.** -/
theorem backendOk_W0 : BackendOk W0 guestAssembled :=
  Compiled.Cpl.backendOk_W0_of Compiled.KEval.guest_compileTraced_ok Compiled.KEval.withConstTable_guest
    Compiled.Cpl.guest_compileChecked Compiled.KEval.guestAssembled_mainFrame_ok
    Compiled.KEval.guestAssembled_hints_ok

/-- **The executor runs the guest program to completion on the statement's advice**, unless a
child's proof exhibits a Keccak-256 collision: `Statement/`'s `GuestExecutionComplete`, the field
`guestExecutionComplete` of `Statement.Theorems`. -/
theorem guestExecution_complete_holds : GuestExecutionComplete :=
  guestExecution_complete_of backendOk_W0 (Compiled.Cpl.runOk_W0 moded_guest)

/-- **The executor runs the guest program to completion on the statement's advice on honest
children**, with no collision alternative: a node within the deployed limits whose children carry
honest proofs (`HonestChild`) has acceptable children (`acceptableChildren_of_honest`). -/
theorem guestExecution_complete_on_honest_children (s : NodeStatement) (w : NodeWitness)
    (hrel : NodeRelation (bytecodeWords guestProgram) (deployedSeed guestProgram) s w)
    (hlim : DeployedLimits s w) (hon : ∀ child ∈ w.children, HonestChild child) :
    ∃ execution, guestExecution guestProgram s w = .ok execution ∧
      ValidExecution guestProgram
        (PublicInput.ofDigest (statementDigest (deployedSeed guestProgram) s)) execution ∧
      execution.committedSize ≤ 2 ^ 30 :=
  guestExecution_complete_on_honest_children_of backendOk_W0 (Compiled.Cpl.runOk_W0 moded_guest)
    s w hrel hlim hon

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
      execution.committedSize ≤ 2 ^ 30 :=
  guestExecution_complete_on_verified_honest_children_of backendOk_W0
    (Compiled.Cpl.runOk_W0 moded_guest) s w hrel hlim hon

end
end LeanVM.Guest.EndExec

namespace LeanVM.Guest.Budget

open LeanVM.Guest LeanVM.Node
open LeanVM.Guest.Completeness
open LeanVM.Guest.End (GuestCompleteWithin bytecode)
open LeanVM.Guest.B1.VerifySub (vsBoundAt vkBound)

@[expose] public section

/-- **The aggregation guest is complete within the deployed budget**: for every seed, statement
and witness with `NodeRelation`, within `GuestLimits`, its children accepted, and the node's
committed size at the budget at most `2^30`, there is a valid execution of the guest on the
statement's digest within the verifier's size cap; each child's `verify_sub` charged
`vsBoundAt Count.vsWordsOs vkBound` words at its announced stack log and rate. -/
theorem guest_complete :
    GuestCompleteWithin (deployedBudget (vsBoundAt Count.vsWordsOs vkBound)) :=
  EndExec.guestComplete_of EndExec.backendOk_W0 (Compiled.Cpl.runOk_W0 EndExec.moded_guest)

/-- **The aggregation guest is complete within the deployed budget**, `verify_sub`'s words for a
child of announced stack log `μ` and rate `r` `deployedBvAt μ r`: the budget's words
`Count.deployedWords deployedBvAt`, its instructions `Count.deployedInstrs op`. -/
theorem guest_complete_numeric : GuestCompleteWithin (deployedBudget deployedBvAt) :=
  guestComplete_mono guest_complete fun _ _ w _ _ hok => deployedBudget_size_mono _
    fun p hp => by
      obtain ⟨ch, hch, rfl⟩ :=
        List.mem_map.mp (show p ∈ w.children.map (childShape bytecode) from hp)
      obtain ⟨h1, h2, h3, h4⟩ := B1.Main.childShape_bounds End.bytecode_length hok hch
      exact (vsBoundAt_eq_deployedBvAt h1 h2 h3 h4).le

/-- **Every node within the deployed limits has a valid execution of the guest**, at any seed
(`GuestCompleteOnAcceptableChildren`). -/
theorem guest_complete_on_acceptable_children : GuestCompleteOnAcceptableChildren :=
  fun seed s w hrel hlim hok ↦
    guest_complete_numeric seed s w hrel (GuestLimits.of_limits (hlim.toB hrel) hrel.1) hok
      (size_le (hlim.toB hrel) hrel.1)

end
end LeanVM.Guest.Budget

/-- info: 'LeanVM.Guest.EndExec.guestExecution_complete_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Guest.EndExec.guestExecution_complete_holds
