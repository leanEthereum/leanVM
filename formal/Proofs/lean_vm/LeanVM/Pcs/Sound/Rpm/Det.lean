module

public import LeanVM.Pcs.Sound.Rpm.Experiment
public import LeanVM.Pcs.RpmCalls
import LeanVM.Protocol.ExperimentBridge
import Common.QueryCost
import VCVio.EvalDist.Monad.Basic

/-!
# The extraction experiment against a deterministic adversary

leanVM bounds its experiment against an adversary with coins by one against a deterministic
adversary (`LeanVM.RpmVcv.rpmExperiment_le_det`) and runs the proofs on the latter. leanPCS's
adversary has two phases, and the extractor reads the queries of the first. Derandomized as one
computation, the second phase could choose what the first returned, the commitment included. So
the coins are removed phase by phase (`exists_det_twoPhase`): the deterministic adversary's first
phase returns the commitment and a deterministic second phase (`ExtractionAdversaryDet`). Its two
phases, the first recorded (`recordPerm`), are one deterministic computation (`twoPhase`), and the
experiment is `pcsDetRun (twoPhase logInvRate A) W.V`, for a verifier `W` over leanPCS's calls
(`PcsVerifier`: a computation over `PcsCalls` that is the statement's verifier over the lazily
sampled permutation, follows the duplex discipline and makes at most `QV` permutation calls):

* `callsAtMost_isTotalQueryBound`: a budget of `Q` calls over both phases is `Q` queries of
  `twoPhase`, as the transfer asks;
* `extractionExperimentVcv_le_det`: for an extractor that reads the commit log's permutation
  queries only, the break event of `extractionExperimentVcv` has at most the probability of a
  break in `pcsDetRun (twoPhase logInvRate A) W.V`, for some deterministic `A` of the same budget.
-/

@[expose] public section

open OracleComp OracleSpec
open scoped ENNReal

namespace LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.RpmVcv
open Common (RandomPermutationOracles OracleQueryLog PermutationEdges lazyRandomPermutationOracles)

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

/-- **A verifier over leanPCS's calls**, with what the transfer asks of it: over the calls in the
random-permutation model it is the statement's verifier over the lazily sampled permutation, it
follows the duplex discipline, and it makes at most `QV` permutation calls. -/
structure PcsVerifier (QV : Nat) where
  /-- The verifier, on what the adversary output. -/
  V : ExtractionInput → OracleComp PcsCalls Bool
  real : ∀ z, simulateQ pcsCallsOverRandomPermutation (V z) =
    simulateQ lazyRandomPermutationOracles
      (verifyWith Common.queryPermutation z.shape z.commitment z.claim z.proof)
  duplex : ∀ z, DuplexVm (V z) []
  cost : ∀ z, Common.QueryCostAtMost (V z) pcsBlocks QV

/-- An extractor on a transcript of permutation queries. -/
abbrev TranscriptExtractor : Type :=
  (shape : Shape) → Commitment → PermutationTranscript → Option (Vector K (2 ^ shape.n))

/-- The adversary breaks extraction, in `pcsDetRun`'s outcome. -/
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
    {Q : Nat} (h : adversary.CallsAtMost Q) :
    (twoPhase logInvRate adversary).IsTotalQueryBound Q := by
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
  have hcoin : ∀ (n : Nat) (s : PermutationEdges KeccakState × PermutationTranscript),
      ∀ z ∈ support ((loggedRandomPermutationOracles (.inl n)).run s), z.2 = s := by
    intro n s z hz
    simp only [loggedRandomPermutationOracles, liftM, monadLift, MonadLift.monadLift,
      StateT.run_lift, support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hz
    obtain ⟨u, -, rfl⟩ := hz
    rfl
  intro X
  induction X using OracleComp.inductionOn with
  | pure o =>
    intro Q hX s
    rw [ExtractionAdversaryVcv.CallsAtMost, pure_bind, queryCostAtMost_map_iff] at hX
    obtain ⟨O, hO, hle⟩ := exists_det_of loggedRandomPermutationOracles
      (fun s q a ↦ (stepLog s.1 q a, s.2 ++ [(q, a)])) hcoin (fun _ _ _ hz ↦ snd_eq_stepLog hz)
      Common.permutationCallCost (fun _ ↦ rfl) (fun _ ↦ rfl)
      (fun q ↦ h o.n o.commitment s q.1 q.2) E o.opening Q hX s
    refine ⟨pure ⟨o.n, o.commitment, O⟩, ?_, ?_⟩
    · rw [ExtractionAdversaryDet.CallsAtMost, pure_bind, isTotalQueryBound_map_iff]
      exact hO
    · simp only [simulateQ_pure, StateT.run_pure, pure_bind]
      exact hle
  | query_bind t k ih =>
    intro Q hX s
    rw [ExtractionAdversaryVcv.CallsAtMost, bind_assoc, Common.isWeightBound_query_bind_iff] at hX
    obtain ⟨ht, hk⟩ := hX
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, StateT.run_bind, bind_assoc]
    rcases t with n | t
    · have hk' : ∀ u, ExtractionAdversaryVcv.CallsAtMost (k u) Q := fun u ↦ by
        simpa [ExtractionAdversaryVcv.CallsAtMost, Common.permutationCallCost] using hk u
      choose A hA hle using fun u ↦ ih u Q (hk' u) s
      let f : Fin (n + 1) → ℝ≥0∞ := fun u ↦
        Pr{let y ← (simulateQ loggedPermDet (A u)).run s >>= fun p ↦
          (simulateQ loggedPermDet p.1.opening).run p.2 >>= fun q ↦
            h p.1.n p.1.commitment p.2 q.1 q.2}[E y]
      obtain ⟨u₀, hu₀⟩ := Finite.exists_max f
      refine ⟨A u₀, hA u₀, ?_⟩
      refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun z hz ↦ ?_
      rw [hcoin n s z hz]
      exact (hle z.1).trans (hu₀ z.1)
    · have hQ : 1 ≤ Q := ht
      have hk' : ∀ u, ExtractionAdversaryVcv.CallsAtMost (k u) (Q - 1) := fun u ↦ hk u
      choose A hA hle using fun u ↦ ih u (Q - 1) (hk' u)
        ((fun s q a ↦ (stepLog s.1 q a, s.2 ++ [(q, a)])) s t u)
      refine ⟨liftM (PermSpec.query t) >>= A, ?_, ?_⟩
      · rw [ExtractionAdversaryDet.CallsAtMost, bind_assoc]
        exact isTotalQueryBound_query_bind_iff.mpr ⟨by omega, hA⟩
      · simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
          OracleQuery.cont_query, id_map, StateT.run_bind, bind_assoc]
        refine prEvent_bind_mono_of_forall_le_of_support _ _ _ _ _ fun z hz ↦ ?_
        rw [snd_eq_stepLog hz]
        exact hle z.1

/-! ## The experiment -/

variable {QV : Nat} (W : PcsVerifier QV)

/-- What follows the opening, from the commit transcript `T`, the opening's output and the
permutation's edges: the verifier, the two calls answered by the model. -/
noncomputable def afterOpening (logInvRate n : Nat) (commitment : Commitment)
    (T : PermutationTranscript) (opened : PcsClaim n × Proof) (E : PermutationEdges KeccakState) :
    ProbComp (ExtractionInput × Bool) :=
  (fun v ↦ (⟨⟨n, logInvRate⟩, commitment, T, opened.1, opened.2⟩, v)) <$>
    (simulateQ pcsCallsOverRandomPermutation
      (W.V ⟨⟨n, logInvRate⟩, commitment, T, opened.1, opened.2⟩)).run' E

/-- What the extractor and the verifier read of an outcome, its commit log's coins left out. -/
def ExtractionOutcomeVcv.toInput (z : ExtractionOutcomeVcv) : ExtractionInput × Bool :=
  (⟨z.shape, z.commitment, permutationQueriesVcv z.commitLog, z.claim, z.proof⟩, z.accepted)

/-- The experiment in the lazy permutation's form: the adversary, its queries recorded, then the
opening and `afterOpening`, the commit log's coins left out. -/
noncomputable def lazyExperiment (logInvRate : Nat) (adversary : ExtractionAdversaryVcv) :
    ProbComp (ExtractionInput × Bool) :=
  (simulateQ lazyRandomPermutationOracles ((simulateQ Common.loggedOracles adversary).run [])).run
    [] >>= fun p ↦ (simulateQ lazyRandomPermutationOracles p.1.1.opening).run p.2 >>= fun q ↦
      afterOpening W logInvRate p.1.1.n p.1.1.commitment (permutationQueriesVcv p.1.2) q.1 q.2

/-- **The experiment, its commit log's coins left out**, in the lazy permutation's form. -/
theorem map_extractionExperimentVcv (logInvRate : Nat) (adversary : ExtractionAdversaryVcv) :
    ExtractionOutcomeVcv.toInput <$> extractionExperimentVcv logInvRate adversary =
      lazyExperiment W logInvRate adversary := by
  simp only [extractionExperimentVcv, Common.runWithRandomPermutation, StateT.run'_eq,
    simulateQ_bind, StateT.run_bind, map_bind, simulateQ_pure, StateT.run_pure, map_pure,
    afterOpening, W.real, Functor.map_map, ExtractionOutcomeVcv.toInput, lazyExperiment]
  refine bind_congr fun p ↦ bind_congr fun q ↦ ?_
  rw [map_eq_bind_pure_comp]
  rfl

/-- **The run with the queries recorded by the model** is the lazy permutation's form. -/
theorem logged_eq_lazy (logInvRate : Nat) (adversary : ExtractionAdversaryVcv) :
    ((simulateQ loggedRandomPermutationOracles adversary).run ([], []) >>= fun p ↦
      (simulateQ loggedRandomPermutationOracles p.1.opening).run p.2 >>= fun q ↦
        afterOpening W logInvRate p.1.n p.1.commitment p.2.2 q.1 q.2.1) =
      lazyExperiment W logInvRate adversary := by
  have hB := logged_run adversary [] []
  rw [permutationQueriesVcv_nil] at hB
  have hB' : (simulateQ loggedRandomPermutationOracles adversary).run ([], []) =
      (fun p ↦ (p.1.1, p.2, permutationQueriesVcv p.1.2)) <$>
        (simulateQ lazyRandomPermutationOracles ((simulateQ Common.loggedOracles adversary).run
          [])).run [] := by
    rw [hB]
    simp
  rw [lazyExperiment, hB', bind_map_left]
  refine bind_congr fun p ↦ ?_
  rw [← logged_run_forget p.1.1.opening p.2 (permutationQueriesVcv p.1.2), bind_map_left]

theorem twoPhase_eq (logInvRate : Nat) (A : ExtractionAdversaryDet) :
    twoPhase logInvRate A = (simulateQ recordPerm A).run [] >>= fun x ↦
      x.1.opening >>= fun r ↦ pure ⟨⟨x.1.n, logInvRate⟩, x.1.commitment, x.2, r.1, r.2⟩ := rfl

/-- Recording a transcript inside the model's recording records the same transcript. -/
theorem loggedPermDet_recordPerm {α : Type} (A : OracleComp PermSpec α) :
    ∀ (E : PermutationEdges KeccakState) (T : PermutationTranscript),
      (simulateQ loggedPermDet ((simulateQ recordPerm A).run T)).run (E, T) =
        (fun p ↦ ((p.1, p.2.2), p.2)) <$> (simulateQ loggedPermDet A).run (E, T) := by
  induction A using OracleComp.inductionOn with
  | pure a => intro E T; simp
  | query_bind q k ih =>
    intro E T
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, StateT.run_bind, recordPerm, StateT.run_mk, bind_map_left, map_bind, loggedPermDet,
      loggedRandomPermutationOracles]
    exact bind_congr fun a ↦ ih a.1 a.2 _

/-- **`pcsDetRun` of `twoPhase`** is the two phases run against the model, then the verifier. -/
theorem detRun_twoPhase (logInvRate : Nat) (A : ExtractionAdversaryDet) :
    pcsDetRun (twoPhase logInvRate A) W.V =
      (simulateQ loggedPermDet A).run ([], []) >>= fun p ↦
        (simulateQ loggedPermDet p.1.opening).run p.2 >>= fun q ↦
          afterOpening W logInvRate p.1.n p.1.commitment p.2.2 q.1 q.2.1 := by
  rw [pcsDetRun, twoPhase_eq, simulateQ_bind, StateT.run_bind, loggedPermDet_recordPerm,
    bind_map_left]
  simp only [simulateQ_bind, StateT.run_bind, bind_assoc, simulateQ_pure, StateT.run_pure,
    pure_bind, afterOpening, map_eq_bind_pure_comp, StateT.run'_eq]
  rfl

/-- **The extraction experiment against an adversary with coins is bounded by `pcsDetRun` against a
deterministic two-phase adversary** of the same budget, for an extractor that reads the commit
log's permutation queries only. -/
theorem extractionExperimentVcv_le_det (logInvRate : Nat) (extractor : TranscriptExtractor)
    {adversary : ExtractionAdversaryVcv} {Q : Nat} (h : adversary.CallsAtMost Q) :
    ∃ A : ExtractionAdversaryDet, A.CallsAtMost Q ∧
      Pr{let z ← extractionExperimentVcv logInvRate adversary}[BreaksExtractionVcv
          (fun shape commitment log ↦ extractor shape commitment (permutationQueriesVcv log)) z] ≤
        Pr{let z ← pcsDetRun (twoPhase logInvRate A) W.V}[BreaksDet extractor z] := by
  obtain ⟨A, hA, hle⟩ := exists_det_twoPhase
    (fun n commitment s1 opened s2 ↦ afterOpening W logInvRate n commitment s1.2 opened s2.1)
    (BreaksDet extractor) adversary Q h ([], [])
  refine ⟨A, hA, ?_⟩
  have e : Pr{let z ← extractionExperimentVcv logInvRate adversary}[BreaksExtractionVcv
      (fun shape commitment log ↦ extractor shape commitment (permutationQueriesVcv log)) z] =
      Pr{let z ← ExtractionOutcomeVcv.toInput <$> extractionExperimentVcv logInvRate adversary}[
        BreaksDet extractor z] := by
    rw [prEvent_map]
    rfl
  rw [e, map_extractionExperimentVcv W, ← logged_eq_lazy, detRun_twoPhase]
  exact hle

end LeanPcs

end
