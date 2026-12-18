module

public import LeanVM.Pcs.Sound.EngineBound
public import LeanVM.Pcs.Sound.PcsExtractor
public import LeanVM.Pcs.Sound.Rpm.Rom
import VCVio.EvalDist.Monad.Basic

/-!
# A break in the random-oracle experiment

`prEvent_breaksDet_le`: in the random-oracle experiment split at the commitment
(`commitExperiment`), for a deterministic commit phase and its opening of at most `Q` queries
together, the verifier accepts an opening whose claim does not hold of the words the extractor
reads off the log's prefix at the commitment with probability at most
`N · 2^-160 + N (N + 1) / 2^319 + N / 2^320`, `N = Q + verifierCallBound`.

A break is one of three events (`pcsExtractor_of_static`'s hypotheses fail otherwise):

* the engine's: the verifier accepts while the final log fails or is not good for the opening
  (`GoodLog`);
* a root hit after the commitment (`RootHit`), of probability at most `N / 2^320`
  (`prEvent_rootHit_commitExperiment_le`);
* an out-of-domain collision or a non-constant fit (`OodColl`, `NonConstFit`), of probability at
  most `2^-160` times the expected number of out-of-domain entries of the final log
  (`prEvent_ood_commitExperiment_le`).

The engine's bound leaves `2^-160` for each out-of-domain entry (`lintegral_engine_le`): it draws
no answer there. So the engine's event and the out-of-domain events together cost `2^-160` for
each query and the engine's failure term, not twice `2^-160`.
-/

@[expose] public section

open OracleComp OracleSpec MeasureTheory
open scoped ENNReal

namespace LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier LeanVM.RpmVcv LeanVM.Protocol.EndToEnd
open LeanVM.Protocol.Compile LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Rom

/-! ## The opening phase -/

/-- An opening phase makes at most `Q` queries. -/
theorem romOpening_queries (logInvRate : ℕ) {Q : ℕ} (c : RomCommit Q) :
    IsTotalQueryBound (romOpening logInvRate c) Q :=
  (isTotalQueryBound_map_iff _ _ _).mpr c.bound

/-- **The verifier's input in the commit experiment is the commit phase's**: its `n`, its
commitment and its transcript, at the rate exponent; and the log at the commitment is no longer
than the final log. -/
theorem input_of_mem_support (logInvRate : ℕ) {Q : ℕ} (A₁ : OracleComp PcsCalls (RomCommit Q))
    {z : (RomCommit Q × ExtractionInput × Bool) × ℕ × PcsLog}
    (hz : z ∈ support (commitExperiment A₁ (romOpening logInvRate) pcsV)) :
    (∃ r : PcsClaim z.1.1.n × Proof, z.1.2.1 =
      ⟨⟨z.1.1.n, logInvRate⟩, z.1.1.commitment, z.1.1.transcript, r.1, r.2⟩) ∧
      z.2.1 ≤ z.2.2.length := by
  unfold commitExperiment at hz
  rw [mem_support_bind_iff] at hz
  obtain ⟨p, -, hz⟩ := hz
  have e : (romOpening logInvRate p.1 >>= fun a ↦ (a, ·) <$> pcsV a) =
      (fun v : (PcsClaim p.1.n × Proof) × Bool ↦
        ((⟨⟨p.1.n, logInvRate⟩, p.1.commitment, p.1.transcript, v.1.1, v.1.2⟩ : ExtractionInput),
          v.2)) <$> (p.1.opening >>= fun r ↦ (r, ·) <$>
            pcsV ⟨⟨p.1.n, logInvRate⟩, p.1.commitment, p.1.transcript, r.1, r.2⟩) := by
    simp only [romOpening, map_bind, bind_map_left, Functor.map_map]
  rw [support_map] at hz
  obtain ⟨r, hr, rfl⟩ := hz
  refine ⟨?_, (prefix_of_mem_support_loggedRO _ p.2 r hr).length_le⟩
  rw [e, simulateQ_map, StateT.run_map, support_map] at hr
  obtain ⟨v, -, rfl⟩ := hr
  exact ⟨v.1.1, rfl⟩

/-- The verifier reads an opening phase's output at its own rate exponent, as a statement and a
proof. -/
theorem logExperiment_atRate (logInvRate : ℕ) {Q : ℕ} (A₁ : OracleComp PcsCalls (RomCommit Q)) :
    logExperiment (A₁ >>= romOpening logInvRate) pcsV =
      logExperiment (A₁ >>= romOpening logInvRate) fun a ↦
        pcsV (PcsStatement.input logInvRate a.statement) := by
  have e : ((A₁ >>= romOpening logInvRate) >>= fun a ↦ (a, ·) <$> pcsV a) =
      ((A₁ >>= romOpening logInvRate) >>= fun a ↦
        (a, ·) <$> pcsV (PcsStatement.input logInvRate a.statement)) := by
    simp only [romOpening, bind_assoc, bind_map_left]
    rfl
  rw [logExperiment, logExperiment, e]

/-! ## The engine's event in the commit experiment -/

/-- The probability of an event is the expectation of its indicator. -/
theorem prEvent_eq_lintegral_ind {α : Type} [MeasurableSpace α] [DiscreteMeasurableSpace α]
    (mx : ProbComp α) (p : α → Prop) : Pr{let z ← mx}[p z] = ∫⁻ z, ind (p z) ∂𝒟[mx] := by
  classical
  rw [prEvent_eq_evalDist_of_discrete _ p, ← lintegral_indicator_one MeasurableSet.of_discrete]
  refine lintegral_congr fun z ↦ ?_
  by_cases h : p z
  · rw [ind_of h, Set.indicator_of_mem (show z ∈ {z | p z} from h)]
    rfl
  · rw [ind_of_not h, Set.indicator_of_notMem (show z ∉ {z | p z} from h)]

/-- **The engine's bound in the commit experiment**: the probability that the verifier accepts
while the final log fails or is not good for the opening, plus `pcsEps` times the expected number
of out-of-domain entries of the final log, is at most `N · pcsEps + N (N + 1) / 2^319`,
`N = Q + verifierCallBound`. -/
theorem lintegral_engine_commitExperiment_le (logInvRate : ℕ) {Q : ℕ}
    (A₁ : OracleComp PcsCalls (RomCommit Q))
    (hA : (A₁ >>= romOpening logInvRate).IsTotalQueryBound Q)
    [MeasurableSpace ((RomCommit Q × ExtractionInput × Bool) × ℕ × PcsLog)]
    [DiscreteMeasurableSpace ((RomCommit Q × ExtractionInput × Bool) × ℕ × PcsLog)] :
    ∫⁻ z, (ind (z.1.2.2 = true ∧
            (Fail pcsRefs z.2.2 ∨ ¬ GoodLog logInvRate z.1.2.1.statement.1 z.2.2)) +
          pcsEps * (oodEntries z.2.2 : ℝ≥0∞))
        ∂𝒟[commitExperiment A₁ (romOpening logInvRate) pcsV] ≤
      ((Q + verifierCallBound : ℕ) : ℝ≥0∞) * pcsEps +
        (((Q + verifierCallBound) * (Q + verifierCallBound + 1) : ℕ) : ℝ≥0∞) / 2 ^ 319 := by
  let _ : MeasurableSpace ((ExtractionInput × Bool) × PcsLog) := ⊤
  have e := lintegral_evalDist_map_of_discrete
    (commitExperiment A₁ (romOpening logInvRate) pcsV) (fun z ↦ ((z.1.2.1, z.1.2.2), z.2.2))
    (fun y ↦ ind (y.1.2 = true ∧
        (Fail pcsRefs y.2 ∨ ¬ GoodLog logInvRate y.1.1.statement.1 y.2)) +
      pcsEps * (oodEntries y.2 : ℝ≥0∞))
  rw [map_commitExperiment, logExperiment_atRate] at e
  exact e.symm.trans_le
    (lintegral_engine_le logInvRate _ ExtractionInput.statement Q hA)

/-! ## A break -/

/-- **A break in the commit experiment** of a deterministic commit phase of at most `Q` queries
with its opening: the verifier accepts an opening whose claim does not hold of the words the
extractor reads off the log's prefix at the commitment, with probability at most
`N · 2^-160 + N (N + 1) / 2^319 + N / 2^320`, `N = Q + verifierCallBound`. It is the engine's
event, a root hit, an out-of-domain collision or a non-constant fit. -/
theorem prEvent_breaksDet_le (logInvRate : ℕ) {Q : ℕ} (A₁ : OracleComp PcsCalls (RomCommit Q))
    (hA : (A₁ >>= romOpening logInvRate).IsTotalQueryBound Q) :
    Pr{let z ← commitExperiment A₁ (romOpening logInvRate) pcsV}[
        BreaksDet (fun shape commitment T ↦
            extractOn wordUnder shape commitment (lookupEval (pcsEvaluations T)))
          (z.1.2.1, z.1.2.2) ∧ CommitPrefix z.1.1 z.2.1 z.2.2] ≤
      ((Q + verifierCallBound : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 160 +
        (((Q + verifierCallBound) * (Q + verifierCallBound + 1) : ℕ) : ℝ≥0∞) / 2 ^ 319 +
        ((Q + verifierCallBound : ℕ) : ℝ≥0∞) / 2 ^ 320 := by
  let _ : MeasurableSpace ((RomCommit Q × ExtractionInput × Bool) × ℕ × PcsLog) := ⊤
  -- the engine's event, with the share of the out-of-domain entries
  have h1 := lintegral_engine_commitExperiment_le logInvRate A₁ hA
  rw [lintegral_add_left Measurable.of_discrete, lintegral_const_mul _ Measurable.of_discrete,
    ← prEvent_eq_lintegral_ind] at h1
  -- (iii), then (iv) and (v)
  have h2 := prEvent_rootHit_commitExperiment_le A₁ (romOpening logInvRate) pcsV
    (fun c ↦ c.commitment.root) Q verifierCallBound (romOpening_queries logInvRate) pcsV_queries
  have h3 := prEvent_ood_commitExperiment_le wordUnder A₁ (romOpening logInvRate) pcsV
    logInvRate (fun c ↦ c.n) (fun c ↦ c.commitment)
  refine (prEvent_mono_of_support _ _ (fun z ↦
    ((z.1.2.2 = true ∧ (Fail pcsRefs z.2.2 ∨ ¬ GoodLog logInvRate z.1.2.1.statement.1 z.2.2)) ∨
      RootHit z.1.1.commitment.root z.2.1 z.2.2) ∨
      (OodColl wordUnder logInvRate z.2.2 ∨
        NonConstFit wordUnder ⟨z.1.1.n, logInvRate⟩ z.1.1.commitment z.2.1 z.2.2)) ?_).trans
    (((prEvent_or_le _ _ _).trans (add_le_add ((prEvent_or_le _ _ _).trans
      (add_le_add le_rfl h2)) h3)).trans ?_)
  · rintro ⟨⟨c, a, b⟩, k, ℓ⟩ hz ⟨⟨hacc, hno⟩, hpre⟩
    obtain ⟨⟨r, hr⟩, hk⟩ : (∃ r : PcsClaim c.n × Proof, a =
        ⟨⟨c.n, logInvRate⟩, c.commitment, c.transcript, r.1, r.2⟩) ∧ k ≤ ℓ.length :=
      input_of_mem_support logInvRate A₁ hz
    clear hz
    dsimp only at hacc hno hpre ⊢
    subst hr
    by_contra hne
    have hfail : ¬ Fail pcsRefs ℓ := fun h ↦ hne (Or.inl (Or.inl ⟨hacc, Or.inl h⟩))
    have hgood : GoodLog logInvRate ⟨c.n, c.commitment, r.1⟩ ℓ := by
      by_contra h
      exact hne (Or.inl (Or.inl ⟨hacc, Or.inr h⟩))
    obtain ⟨hv, o, hp, hst⟩ := hgood
    refine hno ?_
    show ∃ words, extractOn wordUnder ⟨c.n, logInvRate⟩ c.commitment
      (lookupEval (pcsEvaluations c.transcript)) = some words ∧ r.1.Holds words
    rw [show lookupEval (pcsEvaluations c.transcript) = Rom.lookL (ℓ.take k) from hpre]
    exact extract_of_static mem_offsOf_oodInput hv hk hfail
      (fun h ↦ hne (Or.inl (Or.inr h))) (fun h ↦ hne (Or.inr (Or.inl h)))
      (fun h ↦ hne (Or.inr (Or.inr h))) hp hst
  · rw [add_right_comm]
    exact add_le_add h1 le_rfl

end LeanPcs

end
