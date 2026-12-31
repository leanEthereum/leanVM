module

public import Security.AggregateCompleteness
public import LeanVM.Protocol.ExperimentVcv
import LeanVM.Aggregate.Verifier
import LeanVM.Protocol.ExperimentRpm
import LeanVM.Protocol.EndToEnd.Complete.Fixed

/-!
# The aggregation experiment from leanVM's completeness

`aggregateCompleteness_of`: `AggregateCompleteness` from leanVM's completeness (`CompletenessVcv`)
and a hypothesis on `assemble` and the guest's execution on every valid request. The verdict on a
request is, where `assemble` makes a node, the honest prover's proof of the guest's run on it, then
leanVM's verifier (`verdict_eq_proveAndVerify`); `aggregateCompleteness_iff_vcv` reads the statement
in VCVio.
-/

public section

open OracleComp OracleSpec
open scoped ENNReal

namespace LeanVM.Aggregate

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Node LeanVM.Guest
open Common (RandomPermutationOracles queryPermutation runWithRandomPermutation)

/-! ## The experiment in VCVio -/

/-- `aggregateCompletenessExperiment` in VCVio, run against VCVio's lazily sampled permutation. -/
noncomputable def aggregateCompletenessExperimentVcv
    (adversary : OracleComp RandomPermutationOracles Request) :
    ProbComp (Request × Bool) :=
  runWithRandomPermutation do
    let request ← adversary
    let some (_, proof) ← aggregateWith queryPermutation request
      | return (request, false)
    return (request, ← proof.verifyWith queryPermutation request.claims)

/-- `AggregateCompleteness` in VCVio. -/
def AggregateCompletenessVcv : Prop :=
  ∀ (adversary : OracleComp RandomPermutationOracles Request) (Q : ℕ),
    Common.QueryCostAtMost adversary Common.permutationCallCost Q →
    Pr{let (request, accepted) ← aggregateCompletenessExperimentVcv adversary}[
        request.Valid ∧ accepted = false] ≤
      completenessBoundVcv Q

/-! ## The verdict on a request -/

/-- The verdict on a request: `false` where `assemble` or the guest's prover makes nothing, else
the aggregate verifier's on its proof for the request's claims. -/
private def verdict {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)
    (request : Request) : m Bool :=
  match assemble request with
  | none => pure false
  | some (_, statement, witness) => do
    match ← guestProve π guestProgram statement witness request.logInvRate with
    | none => pure false
    | some proof => AggregateProof.verifyWith π ⟨statement.deferredClaim, proof⟩ request.claims

/-- **The experiment's game is the verdict.** -/
private theorem game_eq {m : Type → Type} [Monad m] [LawfulMonad m]
    (π : KeccakState → m KeccakState) (request : Request) :
    (do
      let some (_, proof) ← aggregateWith π request | return (request, false)
      return (request, ← proof.verifyWith π request.claims)) =
      (fun b ↦ (request, b)) <$> verdict π request := by
  unfold verdict aggregateWith
  cases assemble request with
  | none => simp
  | some p =>
    obtain ⟨claims, statement, witness⟩ := p
    simp only [map_bind, bind_assoc]
    refine bind_congr fun r ↦ ?_
    cases r <;> simp

/-! ## The statement's experiment is VCVio's -/

/-- The guest's prover over the statement's `π`, read in VCVio, is the one over VCVio's. -/
private theorem toOracleComp_guestProve (guest : LeanIsaProgram) (s : NodeStatement)
    (w : NodeWitness) (ρ : ℕ) :
    Rpm.toOracleComp (guestProve Rpm.queryPermutation guest s w ρ) =
      guestProve queryPermutation guest s w ρ := by
  unfold guestProve
  generalize guestExecution guest s w = r
  cases r with
  | ok t => exact toOracleComp_prove _ _ _ _
  | error _ => rfl

/-- **The verdict over the statement's `π`, read in VCVio, is the verdict over VCVio's.** -/
private theorem toOracleComp_verdict (request : Request) :
    Rpm.toOracleComp (verdict Rpm.queryPermutation request) =
      verdict queryPermutation request := by
  unfold verdict
  cases assemble request with
  | none => rfl
  | some p =>
    obtain ⟨claims, statement, witness⟩ := p
    simp only [Rpm.toOracleComp_bind, toOracleComp_guestProve]
    refine bind_congr fun r ↦ ?_
    cases r with
    | none => rfl
    | some proof => exact AggregateProof.toOracleComp_verifyWith _ _

/-- **The statement's experiment, read in VCVio and run, is VCVio's.** -/
private theorem aggregateCompletenessExperiment_eq (adversary : Rpm.Comp Request) :
    runWithRandomPermutation (Rpm.toOracleComp (aggregateCompletenessExperiment adversary)) =
      aggregateCompletenessExperimentVcv (Rpm.toOracleComp adversary) := by
  rw [aggregateCompletenessExperimentVcv]
  refine congrArg runWithRandomPermutation ?_
  rw [aggregateCompletenessExperiment, Rpm.toOracleComp_bind]
  refine bind_congr fun request ↦ ?_
  refine (congrArg Rpm.toOracleComp (game_eq (m := Rpm.Comp) Rpm.queryPermutation request)).trans ?_
  refine Eq.trans ?_
    (game_eq (m := OracleComp RandomPermutationOracles) queryPermutation request).symm
  rw [Rpm.toOracleComp_map, toOracleComp_verdict]

/-- **`AggregateCompleteness` is its VCVio form.** -/
theorem aggregateCompleteness_iff_vcv : AggregateCompleteness ↔ AggregateCompletenessVcv := by
  rw [AggregateCompletenessVcv, ← Rpm.forall_toOracleComp]
  refine forall_congr' fun A ↦ forall_congr' fun Q ↦ ?_
  rw [Rpm.queryCostAtMost_permutationCallCost_iff,
    Rpm.Pr_run_le_iff _ _ (completenessBound_nonneg Q), aggregateCompletenessExperiment_eq,
    ← completenessBound_eq]

/-! ## Completeness -/

/-- **The verdict on a request whose node is made and executed is leanVM's**: the honest prover's
proof of the guest's execution on the statement's digest, then leanVM's verifier. -/
private theorem verdict_eq_proveAndVerify {m : Type → Type} [Monad m] [LawfulMonad m]
    (π : KeccakState → m KeccakState) {request : Request} {statement : NodeStatement}
    {witness : NodeWitness} {execution : Execution guestProgram} {claims : AggregateClaims}
    (hassemble : assemble request = some (claims, statement, witness))
    (hclaims : claims = request.claims) (hstatement : statement.claims = claims.nodeClaims)
    (hsorted : claims.Sorted = true) (hholds : statement.deferredClaim.Holds guestBytecode)
    (hexec : guestExecution guestProgram statement witness = .ok execution) :
    verdict π request = proveAndVerify π guestProgram
      (PublicInput.ofDigest (statementDigest (deployedIv guestProgram) statement))
      (Prover.prove π guestProgram
        (PublicInput.ofDigest (statementDigest (deployedIv guestProgram) statement)) execution
        request.logInvRate) := by
  have hprove : guestProve π guestProgram statement witness request.logInvRate =
      Prover.prove π guestProgram
        (PublicInput.ofDigest (statementDigest (deployedIv guestProgram) statement)) execution
        request.logInvRate := by
    unfold guestProve
    rw [hexec]
  unfold verdict proveAndVerify
  rw [hassemble]
  simp only [hprove]
  refine bind_congr fun r ↦ ?_
  cases r with
  | none => rfl
  | some proof =>
    have hs : statement = ⟨claims.nodeClaims, statement.deferredClaim⟩ := by
      cases statement
      simp only at hstatement
      rw [hstatement]
    have hst : Aggregate.statement request.claims ⟨statement.deferredClaim, proof⟩ = statement := by
      rw [← hclaims]
      exact hs.symm
    subst hclaims
    dsimp only
    rw [AggregateProof.verifyWith_eq, hst, decide_eq_true hholds.1, decide_eq_true hholds.2]
    simp only [hsorted, ↓reduceIte, Bool.and_true, id_map']

/-- **The node of a valid request, run**: `assemble` makes the node (its claims the request's, sorted,
its deferred claim holding) whose guest execution is valid and within the verifier's cap. -/
structure Executed (request : Request) (statement : NodeStatement) (witness : NodeWitness)
    (execution : Execution Guest.guestProgram) : Prop where
  assemble_eq : assemble request = some (request.claims, statement, witness)
  claims_eq : statement.claims = request.claims.nodeClaims
  sorted : request.claims.Sorted = true
  holds : statement.deferredClaim.Holds guestBytecode
  execution_eq : Guest.guestExecution Guest.guestProgram statement witness = .ok execution
  valid : ValidExecution Guest.guestProgram
    (PublicInput.ofDigest (statementDigest (deployedIv Guest.guestProgram) statement)) execution
  cap : execution.committedSize ≤ Prover.maxCommitted

/-- **Aggregation is complete, from leanVM's completeness**: leanVM's completeness (the honest prover
on a statement and execution of an adversary's choice) and, for every valid request, that `assemble`
makes the node (its claims the request's, sorted, its deferred claim holding) whose guest execution
is valid and within the verifier's cap. -/
theorem aggregateCompleteness_of (hC : CompletenessVcv)
    (hN : ∀ request : Request, request.Valid →
      ∃ statement witness execution, Executed request statement witness execution) :
    AggregateCompleteness := by
  rw [aggregateCompleteness_iff_vcv]
  have hchoice : ∀ request : Request, ∃ c : CompletenessChoice, request.Valid →
      c.Valid ∧ ∀ {m : Type → Type} [Monad m] [LawfulMonad m] (π : KeccakState → m KeccakState),
        verdict π request = proveAndVerify π c.program c.input
          (Prover.prove π c.program c.input c.execution c.ρ) := by
    intro request
    by_cases hv : request.Valid
    · obtain ⟨statement, witness, execution, hx⟩ := hN request hv
      refine ⟨⟨guestProgram, PublicInput.ofDigest
        (statementDigest (deployedIv guestProgram) statement), execution, request.logInvRate⟩,
        fun _ ↦ ⟨⟨hx.valid, hx.cap, hv.rate⟩, fun π ↦ ?_⟩⟩
      exact verdict_eq_proveAndVerify π hx.assemble_eq rfl hx.claims_eq hx.sorted hx.holds
        hx.execution_eq
    · exact ⟨⟨guestProgram, ⟨fun _ ↦ 0⟩,
        { logMemorySize := 0, memory := fun _ ↦ 0, stepCount := 0 }, 0⟩, fun h ↦ absurd h hv⟩
  choose choice hchoice using hchoice
  intro adversary Q hQ
  have hexp : aggregateCompletenessExperimentVcv adversary = runWithRandomPermutation (do
      let a ← adversary
      let accepted ← verdict queryPermutation a
      return (a, accepted)) := by
    rw [aggregateCompletenessExperimentVcv]
    refine congrArg runWithRandomPermutation (bind_congr fun request ↦ ?_)
    refine (game_eq (m := OracleComp RandomPermutationOracles) queryPermutation request).trans ?_
    simp only [map_eq_bind_pure_comp]
    rfl
  rw [hexp]
  exact LeanVM.completeness_of_game hC hQ choice (fun a ↦ verdict queryPermutation a)
    Request.Valid fun a ha ↦ ⟨(hchoice a ha).1, (hchoice a ha).2 queryPermutation⟩

end LeanVM.Aggregate

end
