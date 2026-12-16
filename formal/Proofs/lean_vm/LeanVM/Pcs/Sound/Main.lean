module

public import LeanVM.Pcs.Sound.EngineBound
import VCVio.EvalDist.Monad.Basic
import Common.Linear

/-!
# leanPCS's extraction

`extraction_holds : LeanPcs.Extraction pcsExtractor` (`Security/LeanPcsSoundness.lean`), assembled:

1. the statement is VCVio's (`extraction_iff_vcv`), for the extractor on the commit log's
   permutation queries (`pcsTranscriptExtractor`, `pcsExtractor_transcriptOfVcv`);
2. coins are removed phase by phase and the experiment moved to the random-oracle model, in the
   form split at the commitment (`extractionExperimentVcv_le_det`, `detRun_le_commitExperiment`,
   at the cost `rpmError (Q + 2^14)`);
3. there a break is one of four events (`prEvent_break_le`): the engine's, "the verifier accepts
   while the log fails or is not good" (`prEvent_engine_le`), a root hit, an out-of-domain
   collision or a non-constant fit (`Pcs/Sound/OodBind.lean`); outside them the extractor returns
   words of which the claim holds (`extract_of_static_deployed`);
4. the bounds add up to the statement's (`linear_le`, `quadratic_le`): per query
   `pcsTau + 2^-131 = 2^-128`, the three events of the out-of-domain points within `2^-131`.
-/

@[expose] public section

open OracleComp OracleSpec
open scoped ENNReal

namespace LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier LeanVM.RpmVcv
open LeanVM.Protocol.Compile LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Rom

/-! ## The extractor on the permutation queries -/

/-- **The extractor on a transcript of permutation queries**: `pcsExtract` on its Keccak-256
evaluations. -/
noncomputable def pcsTranscriptExtractor : TranscriptExtractor :=
  fun shape commitment T ↦ pcsExtract shape commitment (keccakEvaluationsOfTranscript T)

/-- **The extractor on the statement's commit log, read in VCVio**, is the extractor on its
permutation queries. -/
theorem pcsExtractor_transcriptOfVcv (shape : Shape) (commitment : Commitment)
    (log : Common.OracleQueryLog) :
    pcsExtractor shape commitment (transcriptOfVcv log) =
      pcsTranscriptExtractor shape commitment (permutationQueriesVcv log) := by
  show pcsExtract shape commitment (commitEvals (transcriptOfVcv log)) = _
  rw [commitEvals_transcriptOfVcv]
  rfl

/-! ## Queries -/

/-- A computation of cost at most `Q`, each query costing at least one, makes at most `Q`
queries. -/
theorem isTotalQueryBound_of_cost {ι α : Type} {spec : OracleSpec.{0, 0} ι} {w : ι → ℕ}
    (hw : ∀ t, 1 ≤ w t) {oa : OracleComp spec α} {Q : ℕ} (h : Common.QueryCostAtMost oa w Q) :
    IsTotalQueryBound oa Q := by
  induction oa using OracleComp.inductionOn generalizing Q with
  | pure a => trivial
  | query_bind t k ih =>
    rw [Common.isWeightBound_query_bind_iff] at h
    have := hw t
    exact isTotalQueryBound_query_bind_iff.mpr
      ⟨by omega, fun u ↦ (ih u (h.2 u)).mono (by omega)⟩

/-- The verifier makes at most `2^14` queries to the two random oracles. -/
theorem pcsV_queries (a : ExtractionInput) : IsTotalQueryBound (pcsV a) verifierCallBound :=
  isTotalQueryBound_of_cost (fun t ↦ by
    rcases t with x | s
    · exact Nat.le_add_left 1 _
    · exact le_rfl) (pcsV_calls a)

/-- An opening phase makes at most `Q` queries. -/
theorem romOpening_queries (logInvRate : ℕ) {Q : ℕ} (c : RomCommit Q) :
    IsTotalQueryBound (romOpening logInvRate c) Q :=
  (isTotalQueryBound_map_iff _ _ _).mpr c.bound

/-! ## The opening's input -/

/-- **The verifier's input in the commit experiment is the commit phase's**: its `n`, its
commitment and its transcript, at the rate exponent. -/
theorem input_of_mem_support (logInvRate : ℕ) {Q : ℕ} (A₁ : OracleComp KeccakCalls (RomCommit Q))
    {z : (RomCommit Q × ExtractionInput × Bool) × ℕ × Log}
    (hz : z ∈ support (commitExperiment A₁ (romOpening logInvRate) pcsV)) :
    ∃ r : PcsClaim z.1.1.n × Proof, z.1.2.1 =
      ⟨⟨z.1.1.n, logInvRate⟩, z.1.1.commitment, z.1.1.transcript, r.1, r.2⟩ := by
  unfold commitExperiment at hz
  rw [mem_support_bind_iff] at hz
  obtain ⟨p, -, hz⟩ := hz
  have e : (romOpening logInvRate p.1 >>= fun a ↦ (a, ·) <$> pcsV a) =
      (fun v : (PcsClaim p.1.n × Proof) × Bool ↦
        ((⟨⟨p.1.n, logInvRate⟩, p.1.commitment, p.1.transcript, v.1.1, v.1.2⟩ : ExtractionInput),
          v.2)) <$> (p.1.opening >>= fun r ↦ (r, ·) <$>
            pcsV ⟨⟨p.1.n, logInvRate⟩, p.1.commitment, p.1.transcript, r.1, r.2⟩) := by
    simp only [romOpening, map_bind, bind_map_left, Functor.map_map]
  rw [e, simulateQ_map, StateT.run_map, Functor.map_map, support_map] at hz
  obtain ⟨v, -, rfl⟩ := hz
  exact ⟨v.1.1, rfl⟩

/-- The verifier reads an opening phase's output at its own rate exponent. -/
theorem logExperiment_atRate (logInvRate : ℕ) {Q : ℕ} (A₁ : OracleComp KeccakCalls (RomCommit Q)) :
    logExperiment (A₁ >>= romOpening logInvRate) pcsV =
      logExperiment (A₁ >>= romOpening logInvRate) fun a ↦ pcsV (a.atRate logInvRate) := by
  have e : ((A₁ >>= romOpening logInvRate) >>= fun a ↦ (a, ·) <$> pcsV a) =
      ((A₁ >>= romOpening logInvRate) >>= fun a ↦ (a, ·) <$> pcsV (a.atRate logInvRate)) := by
    simp only [romOpening, bind_assoc, bind_map_left]
    rfl
  rw [logExperiment, logExperiment, e]

/-! ## The bound's arithmetic -/

/-- **The linear terms fit**: with `pcsTau` a query for the engine, the root hit, the
out-of-domain collision (`C` pairs) and the non-constant fit (`L` members), for lists of at most
`2^12` members, cost at most `2^-128` a query. -/
theorem linear_le (Q V C L : ℕ) (hC : C ≤ 2 ^ 23) (hL : L ≤ 2 ^ 12) (B : ℝ≥0∞) :
    ((Q + V : ℕ) : ℝ≥0∞) * pcsTau + B + ((Q + V : ℕ) : ℝ≥0∞) / 2 ^ 256 +
        ((Q + Q + V : ℕ) : ℝ≥0∞) * (C : ℝ≥0∞) / 2 ^ 192 +
        ((Q + V : ℕ) : ℝ≥0∞) * (L : ℝ≥0∞) / 2 ^ 192 ≤
      ((Q + V : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 128 + B := by
  set N : ℕ := Q + V with hN
  set x : ℝ≥0∞ := (N : ℝ≥0∞) * 2⁻¹ ^ 133 with hx
  have t1 : (N : ℝ≥0∞) / 2 ^ 256 ≤ x := by
    rw [div_eq_mul_inv, ENNReal.inv_pow]
    exact mul_le_mul' le_rfl (Common.inv_two_pow_le_of_le (by norm_num))
  have t2 : ((Q + Q + V : ℕ) : ℝ≥0∞) * (C : ℝ≥0∞) / 2 ^ 192 ≤ x := by
    rw [← Nat.cast_mul, div_eq_mul_inv, ENNReal.inv_pow]
    refine natMul_le ?_
    calc (Q + Q + V) * C * 2 ^ 133 ≤ 2 * N * 2 ^ 23 * 2 ^ 133 :=
          Nat.mul_le_mul (Nat.mul_le_mul (by omega) hC) le_rfl
      _ = N * 2 ^ (1 + 23 + 133) := by ring
      _ ≤ N * 2 ^ 192 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by norm_num))
  have t3 : (N : ℝ≥0∞) * (L : ℝ≥0∞) / 2 ^ 192 ≤ x := by
    rw [← Nat.cast_mul, div_eq_mul_inv, ENNReal.inv_pow]
    refine natMul_le ?_
    calc N * L * 2 ^ 133 ≤ N * 2 ^ 12 * 2 ^ 133 :=
          Nat.mul_le_mul (Nat.mul_le_mul le_rfl hL) le_rfl
      _ = N * 2 ^ (12 + 133) := by ring
      _ ≤ N * 2 ^ 192 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by norm_num))
  have h4 : x + x + x ≤ (N : ℝ≥0∞) * 2⁻¹ ^ 131 :=
    calc x + x + x ≤ x + x + x + x := le_self_add
      _ = (N : ℝ≥0∞) * (2 ^ 2 * 2⁻¹ ^ (2 + 131)) := by rw [hx]; ring
      _ = (N : ℝ≥0∞) * 2⁻¹ ^ 131 := by rw [Common.two_pow_mul_inv_pow]
  calc (N : ℝ≥0∞) * pcsTau + B + (N : ℝ≥0∞) / 2 ^ 256 +
        ((Q + Q + V : ℕ) : ℝ≥0∞) * (C : ℝ≥0∞) / 2 ^ 192 + (N : ℝ≥0∞) * (L : ℝ≥0∞) / 2 ^ 192
      ≤ (N : ℝ≥0∞) * pcsTau + B + x + x + x :=
        add_le_add (add_le_add (add_le_add le_rfl t1) t2) t3
    _ = (N : ℝ≥0∞) * pcsTau + B + (x + x + x) := by ring
    _ ≤ (N : ℝ≥0∞) * pcsTau + B + (N : ℝ≥0∞) * 2⁻¹ ^ 131 := add_le_add le_rfl h4
    _ = (N : ℝ≥0∞) * (pcsTau + 2⁻¹ ^ 131) + B := by ring
    _ = (N : ℝ≥0∞) * 2⁻¹ ^ 128 + B := by rw [pcsTau_add]

/-- Past `2^128` queries the statement's bound is at least one. -/
theorem one_le_extractionBoundVcv {Q : ℕ} (hQ : 2 ^ 128 < Q) : 1 ≤ extractionBoundVcv Q := by
  have h : (2 : ℝ≥0∞) ^ 128 ≤ (Q : ℝ≥0∞) := by exact_mod_cast hQ.le
  calc (1 : ℝ≥0∞) = 2 ^ 128 * 2⁻¹ ^ 128 := (inv_two_pow_cancel 128).symm
    _ ≤ (Q + 2 ^ 15 : ℝ≥0∞) * 2⁻¹ ^ 128 := mul_le_mul' (h.trans le_self_add) le_rfl
    _ ≤ extractionBoundVcv Q := le_self_add

/-! ## A break in the commit experiment -/

/-- **A break in the commit experiment** of a deterministic commit phase of at most `Q` queries
with its opening: the verifier accepts an opening whose claim does not hold of the words the
extractor reads off the log's prefix at the commitment, with probability at most
`N · 2^-128 + N (N + 1) / 2^255`, `N = Q + 2^14`. It is the engine's event, a root hit, an
out-of-domain collision or a non-constant fit. -/
theorem prEvent_break_le (logInvRate : ℕ) {Q : ℕ} (A₁ : OracleComp KeccakCalls (RomCommit Q))
    (hA : (A₁ >>= romOpening logInvRate).IsTotalQueryBound Q) :
    Pr{let z ← commitExperiment A₁ (romOpening logInvRate) pcsV}[
        BreaksDet pcsTranscriptExtractor (z.1.2.1, z.1.2.2) ∧ CommitPrefix z.1.1 z.2.1 z.2.2] ≤
      ((Q + verifierCallBound : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 128 +
        (((Q + verifierCallBound) * (Q + verifierCallBound + 1) : ℕ) : ℝ≥0∞) / 2 ^ 255 := by
  let A₀ : Shape → ℕ := fun s ↦ (pcsCodes s 0).A
  let D₀ : Shape → ℕ := fun s ↦ (pcsCodes s 0).D
  have hL : ∀ (shape : Shape) (level : Level) (word : ℕ → List K),
      levelZero shape = some level → (list0 level (A₀ shape) (D₀ shape) word).card ≤ 2 ^ 12 :=
    fun shape level word h0 ↦ (card_list0_le h0 word).trans (L0_le (valid_of_levelZero h0))
  have hC : (2 ^ 12).choose 2 ≤ 2 ^ 23 := by
    rw [Nat.choose_two_right]
    norm_num
  -- the engine's event
  have h1 : Pr{let z ← commitExperiment A₁ (romOpening logInvRate) pcsV}[
      z.1.2.2 = true ∧ (Fail pcsRefs z.2.2 ∨ ¬ GoodLog (z.1.2.1.atRate logInvRate) z.2.2)] ≤
      ((Q + verifierCallBound : ℕ) : ℝ≥0∞) * pcsTau +
        (((Q + verifierCallBound) * (Q + verifierCallBound + 1) : ℕ) : ℝ≥0∞) / 2 ^ 255 := by
    have e := prEvent_map (commitExperiment A₁ (romOpening logInvRate) pcsV)
      (fun z ↦ ((z.1.2.1, z.1.2.2), z.2.2))
      (fun z ↦ z.1.2 = true ∧ (Fail pcsRefs z.2 ∨ ¬ GoodLog (z.1.1.atRate logInvRate) z.2))
    rw [map_commitExperiment, logExperiment_atRate] at e
    exact e.symm.trans_le (prEvent_engine_le logInvRate _ Q hA)
  -- (iii), (iv), (v)
  have h2 := prEvent_rootHit_le A₁ (romOpening logInvRate) pcsV (fun c ↦ c.commitment.root) Q
    verifierCallBound (romOpening_queries logInvRate) pcsV_queries
  have h3 := prEvent_oodColl_le A₁ (romOpening logInvRate) pcsV logInvRate A₀ D₀ (2 ^ 12)
    (fun n level word h0 ↦ hL ⟨n, logInvRate⟩ level word h0) Q Q verifierCallBound
    hA.of_bind_left (romOpening_queries logInvRate) pcsV_queries
  have h4 := prEvent_nonConstFit_le A₁ (romOpening logInvRate) pcsV A₀ D₀ (2 ^ 12) hL
    (fun c ↦ ⟨c.n, logInvRate⟩) (fun c ↦ c.commitment) Q verifierCallBound
    (romOpening_queries logInvRate) pcsV_queries
  refine (prEvent_mono_of_support _ _ (fun z ↦
    (((z.1.2.2 = true ∧ (Fail pcsRefs z.2.2 ∨ ¬ GoodLog (z.1.2.1.atRate logInvRate) z.2.2)) ∨
      RootHit z.1.1.commitment.root z.2.1 z.2.2) ∨ OodColl logInvRate A₀ D₀ z.2.2) ∨
      NonConstFit A₀ D₀ ⟨z.1.1.n, logInvRate⟩ z.1.1.commitment z.2.1 z.2.2) ?_).trans
    (((prEvent_or_le _ _ _).trans (add_le_add ((prEvent_or_le _ _ _).trans (add_le_add
      ((prEvent_or_le _ _ _).trans (add_le_add h1 h2)) h3)) h4)).trans
        (linear_le Q verifierCallBound _ _ hC le_rfl _))
  rintro ⟨⟨c, a, b⟩, k, ℓ⟩ hz ⟨⟨hacc, hno⟩, hpre⟩
  obtain ⟨r, hr⟩ : ∃ r : PcsClaim c.n × Proof, a =
      ⟨⟨c.n, logInvRate⟩, c.commitment, c.transcript, r.1, r.2⟩ :=
    input_of_mem_support logInvRate A₁ hz
  clear hz
  dsimp only at hacc hno hpre ⊢
  subst hr
  by_contra hne
  have hfail : ¬ Fail pcsRefs ℓ := fun h ↦ hne (Or.inl (Or.inl (Or.inl ⟨hacc, Or.inl h⟩)))
  have hgood : GoodLog ⟨⟨c.n, logInvRate⟩, c.commitment, c.transcript, r.1, r.2⟩ ℓ := by
    by_contra h
    exact hne (Or.inl (Or.inl (Or.inl ⟨hacc, Or.inr h⟩)))
  obtain ⟨level, o₀, o₁, h0, hp₀, hp₁, hst⟩ := hgood
  exact hno (extract_of_static_deployed pcsRefs_spec (fun _ h ↦ h) h0 hpre hfail
    (fun h ↦ hne (Or.inl (Or.inl (Or.inr h)))) (fun h ↦ hne (Or.inl (Or.inr h)))
    (fun h ↦ hne (Or.inr h)) hp₀ hp₁ hst)

/-! ## Extraction -/

/-- **Extraction in the random-permutation model, in VCVio**, for the extractor on the commit
log's permutation queries. -/
theorem extraction_holds_vcv :
    ExtractionVcv fun shape commitment log ↦
      pcsTranscriptExtractor shape commitment (permutationQueriesVcv log) := by
  intro logInvRate adversary Q hQ
  rcases le_or_gt Q (2 ^ 128) with hcap | hcap
  · obtain ⟨A, hA, hle⟩ := extractionExperimentVcv_le_det logInvRate pcsTranscriptExtractor hQ
    obtain ⟨A₁, hA₁, hle'⟩ := detRun_le_commitExperiment logInvRate hA
      (BreaksDet pcsTranscriptExtractor)
    have hN : ((Q + verifierCallBound : ℕ) : ℝ≥0∞) ≤ (Q + 2 ^ 15 : ℝ≥0∞) := by
      have : Q + verifierCallBound ≤ Q + 2 ^ 15 := by
        simp only [verifierCallBound]
        omega
      exact_mod_cast this
    calc _ ≤ _ := hle.trans hle'
      _ ≤ ((Q + verifierCallBound : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 128 +
            (((Q + verifierCallBound) * (Q + verifierCallBound + 1) : ℕ) : ℝ≥0∞) / 2 ^ 255 +
          rpmError (Q + verifierCallBound) :=
        add_le_add (prEvent_break_le logInvRate A₁ hA₁) le_rfl
      _ = ((Q + verifierCallBound : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 128 +
          ((((Q + verifierCallBound) * (Q + verifierCallBound + 1) : ℕ) : ℝ≥0∞) / 2 ^ 255 +
            rpmError (Q + verifierCallBound)) := add_assoc _ _ _
      _ ≤ extractionBoundVcv Q := add_le_add (mul_le_mul' hN le_rfl) (quadratic_le hcap)
  · exact (prEvent_le_one _).trans (one_le_extractionBoundVcv hcap)

/-- **leanPCS's extraction** (`LeanPcs.Extraction`, `Security/LeanPcsSoundness.lean`), for the
commit-time extractor `pcsExtractor`. -/
theorem extraction_holds : Extraction pcsExtractor := by
  rw [extraction_iff_vcv, show (fun shape commitment (log : Common.OracleQueryLog) ↦
      pcsExtractor shape commitment (transcriptOfVcv log)) =
    (fun shape commitment log ↦
      pcsTranscriptExtractor shape commitment (permutationQueriesVcv log)) from
    funext fun shape ↦ funext fun commitment ↦ funext fun log ↦
      pcsExtractor_transcriptOfVcv shape commitment log]
  exact extraction_holds_vcv

end LeanPcs

end
