/-
  LeanVM.Aggregate.Complete

  `aggregate` is complete: `Security/`'s `AggregateCompleteness`.
-/

module

public import Security.AggregateCompleteness
import LeanVM.Aggregate.Assemble
import LeanVM.Aggregate.Experiment
import LeanVM.Guest.ExecBackendGuest
import LeanVM.Protocol.EndToEnd.Complete.Rpm

/-!
# `aggregate` is complete

On a valid request `assemble` makes a node of `NodeRelation` within the deployed limits
(`assemble_complete`), the guest program runs on it to a valid execution
(`guestExecution_complete_holds`), and leanVM's honest prover proves that execution
(`completeness_holds_vcv`); the aggregate verifier's two other checks, the sorted claims and the
deferred claim, hold of the node. `aggregateCompleteness_of` composes them in the experiment.
-/

namespace LeanVM.Aggregate

set_option linter.concreteInstances false

variable [Guest.Compiled.Cpl.GuestChecks]

/-- **The aggregate verifier accepts what `aggregate` makes**: `Security/`'s `AggregateCompleteness`,
the field `aggregateCompleteness` of `Security.Theorems`. -/
public theorem aggregateCompleteness_holds : AggregateCompleteness :=
  aggregateCompleteness_of LeanVM.completeness_holds_vcv fun _ h ↦
    let ⟨statement, witness, hA⟩ := assemble_complete h
    let ⟨execution, he, hv, hsz⟩ :=
      Guest.EndExec.guestExecution_complete_holds statement witness hA.relation hA.limits
    ⟨statement, witness, execution, {
      assemble_eq := hA.assemble_eq
      claims_eq := hA.claims_eq
      sorted := hA.sorted
      holds := hA.holds
      execution_eq := he
      valid := hv
      cap := hsz }⟩

end LeanVM.Aggregate
