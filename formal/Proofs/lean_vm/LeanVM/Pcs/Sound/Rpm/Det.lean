module

public import LeanVM.Pcs.Sound.Rpm.Experiment
public import LeanVM.Protocol.Rpm.Game
import LeanVM.Protocol.ExperimentBridge
import Common.QueryCost
import VCVio.EvalDist.Monad.Basic

/-!
# The extraction experiment against a deterministic adversary

leanVM bounds its experiment against an adversary with coins by one against a deterministic
adversary (`LeanVM.RpmVcv.rpmExperiment_le_det`) and runs the proofs on the latter, written
`detRun A V` (`LeanVM.RpmVcv.detRun`): the adversary against the lazily sampled permutation, then a
computation `V` over the two calls `KeccakCalls`. leanPCS's adversary has two phases, and the
extractor reads the queries of the first. Derandomized as one computation, the second phase could
choose what the first returned, the commitment included. So the coins are removed phase by phase
(`exists_det_twoPhase`): the deterministic adversary's first phase returns the commitment and a
deterministic second phase (`ExtractionAdversaryDet`). Its two phases, the first recorded
(`recordPerm`), are one deterministic computation (`twoPhase`), and the experiment is
`detRun (twoPhase logInvRate A) pcsV`, `pcsV` the verifier over the two calls:

* `callsAtMost_isTotalQueryBound`: a budget of `Q` calls over both phases is `Q` queries of
  `twoPhase`, as `detRun_le_rom` asks;
* `extractionExperimentVcv_le_det`: for an extractor that reads the commit log's permutation
  queries only, the break event of `extractionExperimentVcv` has at most the probability of a
  break in `detRun (twoPhase logInvRate A) pcsV`, for some deterministic `A` of the same budget.
-/

@[expose] public section

set_option warningAsError false -- TEMP while statements carry sorry

open OracleComp OracleSpec
open scoped ENNReal

namespace LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.RpmVcv
open Common (RandomPermutationOracles OracleQueryLog PermutationEdges)

/-- `π` and `π⁻¹` alone. -/
abbrev PermSpec := Common.permutationOracleSpec KeccakState

/-! ## The deterministic adversary -/

/-- **A deterministic adversary's commitment**: `n`, the commitment and the opening phase, a
computation of `π` and `π⁻¹` alone. -/
structure CommitmentAndOpeningDet where
  n : Nat
  commitment : Commitment
  opening : OracleComp PermSpec (PcsClaim n × Proof)

/-- **A deterministic adversary against extraction**: no coins. -/
abbrev ExtractionAdversaryDet : Type := OracleComp PermSpec CommitmentAndOpeningDet

/-- The deterministic adversary makes at most `Q` queries over both phases. -/
def ExtractionAdversaryDet.CallsAtMost (adversary : ExtractionAdversaryDet) (Q : Nat) : Prop :=
  (adversary >>= fun output ↦ (fun _ ↦ ()) <$> output.opening).IsTotalQueryBound Q

/-- **What the verifier and the extractor read**: the shape, the commitment, the queries before the
commitment, the claim and the proof. -/
structure ExtractionInput where
  shape : Shape
  commitment : Commitment
  commitTranscript : PermutationTranscript
  claim : PcsClaim shape.n
  proof : Proof

/-- A query of `π` or `π⁻¹`, recorded. -/
def recordPerm : QueryImpl PermSpec (StateT PermutationTranscript (OracleComp PermSpec)) :=
  fun q ↦ StateT.mk fun T ↦
    (fun a ↦ (a, T ++ [(q, a)])) <$> (liftM (PermSpec.query q) : OracleComp PermSpec KeccakState)

/-- **The two phases as one computation**: the first, recorded, then the opening. -/
def twoPhase (logInvRate : Nat) (adversary : ExtractionAdversaryDet) :
    OracleComp PermSpec ExtractionInput := do
  let (output, commitTranscript) ← (simulateQ recordPerm adversary).run []
  let (claim, proof) ← output.opening
  return ⟨⟨output.n, logInvRate⟩, output.commitment, commitTranscript, claim, proof⟩

/-- The verifier over the two calls, on what the adversary output. -/
def pcsV (z : ExtractionInput) : OracleComp KeccakCalls Bool :=
  pcsVerifierWithHash z.shape z.commitment z.claim z.proof

/-- An extractor on a transcript of permutation queries. -/
abbrev TranscriptExtractor : Type :=
  (shape : Shape) → Commitment → PermutationTranscript → Option (Vector K (2 ^ shape.n))

/-- The adversary breaks extraction, in `detRun`'s outcome. -/
def BreaksDet (extractor : TranscriptExtractor) (z : ExtractionInput × Bool) : Prop :=
  z.2 = true ∧ ¬ ∃ words, extractor z.1.shape z.1.commitment z.1.commitTranscript = some words ∧
    z.1.claim.Holds words

/-! ## Budgets -/

theorem isTotalQueryBound_map_iff {ι α β : Type} {spec : OracleSpec.{0, 0} ι}
    (oa : OracleComp spec α) (f : α → β) (n : Nat) :
    (f <$> oa).IsTotalQueryBound n ↔ oa.IsTotalQueryBound n :=
  isQueryBound_map_iff oa f n _ _

theorem queryCostAtMost_map_iff {ι α β : Type} {spec : OracleSpec.{0, 0} ι}
    (oa : OracleComp spec α) (f : α → β) (w : ι → Nat) (n : Nat) :
    Common.QueryCostAtMost (f <$> oa) w n ↔ Common.QueryCostAtMost oa w n :=
  isQueryBound_map_iff oa f n _ _

/-- A recorded computation, then a continuation of its output, makes as many queries as the
computation then the continuation. -/
theorem isTotalQueryBound_recordPerm {α β : Type} (f : α → OracleComp PermSpec β) :
    ∀ (A : OracleComp PermSpec α) (T : PermutationTranscript) (Q : Nat),
      (A >>= f).IsTotalQueryBound Q →
        ((simulateQ recordPerm A).run T >>= fun p ↦ f p.1).IsTotalQueryBound Q := by
  intro A
  induction A using OracleComp.inductionOn with
  | pure a => intro T Q h; simpa using h
  | query_bind q k ih =>
    intro T Q h
    rw [bind_assoc, isTotalQueryBound_query_bind_iff] at h
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, StateT.run_bind, recordPerm, StateT.run_mk, bind_map_left, bind_assoc]
    exact isTotalQueryBound_query_bind_iff.mpr ⟨h.1, fun u ↦ ih u _ _ (h.2 u)⟩

/-- **The budget over both phases bounds the queries of `twoPhase`**, as the transfer asks. -/
theorem callsAtMost_isTotalQueryBound (logInvRate : Nat) {adversary : ExtractionAdversaryDet}
    {Q : Nat} (h : adversary.CallsAtMost Q) : (twoPhase logInvRate adversary).IsTotalQueryBound Q := by
  have h' := isTotalQueryBound_recordPerm
    (fun output : CommitmentAndOpeningDet ↦ (fun _ ↦ ()) <$> output.opening) adversary [] Q h
  rw [← isTotalQueryBound_map_iff _ (fun _ ↦ ())]
  unfold twoPhase
  simpa [map_eq_bind_pure_comp] using h'

/-! ## Coins removed phase by phase -/

/-- **Derandomization of a two-phase adversary**: against `loggedRandomPermutationOracles`, an
adversary with coins whose two phases make at most `Q` calls of `π` and `π⁻¹` does no better than
some deterministic two-phase adversary of the same budget, for any continuation `h` of the
commitment, the state at the commitment, the opening and the state after it, and any event. -/
theorem exists_det_twoPhase {γ : Type}
    (h : (n : Nat) → Commitment → PermutationEdges KeccakState × PermutationTranscript →
      PcsClaim n × Proof → PermutationEdges KeccakState × PermutationTranscript → ProbComp γ)
    (E : γ → Prop) :
    ∀ (X : ExtractionAdversaryVcv) (Q : Nat), X.CallsAtMost Q →
      ∀ s : PermutationEdges KeccakState × PermutationTranscript,
        ∃ A : ExtractionAdversaryDet, A.CallsAtMost Q ∧
          Pr{let y ← (simulateQ loggedRandomPermutationOracles X).run s >>= fun p ↦
              (simulateQ loggedRandomPermutationOracles p.1.opening).run p.2 >>= fun q ↦
                h p.1.n p.1.commitment p.2 q.1 q.2}[E y] ≤
            Pr{let y ← (simulateQ loggedPermDet A).run s >>= fun p ↦
              (simulateQ loggedPermDet p.1.opening).run p.2 >>= fun q ↦
                h p.1.n p.1.commitment p.2 q.1 q.2}[E y] := by
  sorry

/-! ## The experiment -/

/-- **The extraction experiment against an adversary with coins is bounded by `detRun` against a
deterministic two-phase adversary** of the same budget, for an extractor that reads the commit
log's permutation queries only. -/
theorem extractionExperimentVcv_le_det (logInvRate : Nat) (extractor : TranscriptExtractor)
    {adversary : ExtractionAdversaryVcv} {Q : Nat} (h : adversary.CallsAtMost Q) :
    ∃ A : ExtractionAdversaryDet, A.CallsAtMost Q ∧
      Pr{let z ← extractionExperimentVcv logInvRate adversary}[BreaksExtractionVcv
          (fun shape commitment log ↦ extractor shape commitment (permutationQueriesVcv log)) z] ≤
        Pr{let z ← detRun (twoPhase logInvRate A) pcsV}[BreaksDet extractor z] := by
  sorry

end LeanPcs

end
