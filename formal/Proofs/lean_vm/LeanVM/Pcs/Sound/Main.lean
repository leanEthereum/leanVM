module

public import LeanVM.Pcs.Sound.VerifierPack
public import LeanVM.Pcs.Sound.PcsExtractor
public import LeanVM.Pcs.Sound.Rpm.Rom
public import LeanVM.Pcs.Sound.Rpm.Experiment
public import LeanVM.Pcs.Sound.Bound
import VCVio.EvalDist.Monad.Basic

/-!
# leanPCS's extraction

`extraction_holds : LeanPcs.Extraction pcsExtractor` (`Security/LeanPcsSoundness.lean`), assembled:

1. the statement is VCVio's (`extraction_iff_vcv`), for the extractor on the commit log's
   permutation queries (`pcsTranscriptExtractor`, `pcsExtractor_transcriptOfVcv`);
2. coins are removed phase by phase and the experiment moved to the random-oracle model, in the
   form split at the commitment (`extractionExperimentVcv_le_det`, `detRun_le_commitExperiment`,
   at the cost `rpmError (Q + verifierCallBound)`);
3. there a break is the engine's event, a root hit, an out-of-domain collision or a non-constant
   fit (`prEvent_break_le`); outside them the extractor returns words of which the claim holds
   (`pcsExtractor_of_static`);
4. the bounds add up to the statement's (`linear_le`, `quadratic_le`).
-/

@[expose] public section

set_option warningAsError false -- TODO(A2): remove with the `sorry`

open OracleComp OracleSpec
open scoped ENNReal

namespace LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier LeanVM.RpmVcv
open LeanVM.Protocol.Compile LeanVM.Protocol.Compile.Rom

/-! ## The extractor on the permutation queries -/

/-- **The extractor on a transcript of permutation queries**: on its hash evaluations. -/
noncomputable def pcsTranscriptExtractor : TranscriptExtractor :=
  fun shape commitment T ↦ extractOn wordUnder shape commitment (lookupEval (pcsEvaluations T))

/-- **The extractor on the statement's commit log, read in VCVio**, is the extractor on its
permutation queries. -/
theorem pcsExtractor_transcriptOfVcv (shape : Shape) (commitment : Commitment)
    (log : Common.OracleQueryLog) :
    pcsExtractor shape commitment (transcriptOfVcv log) =
      pcsTranscriptExtractor shape commitment (permutationQueriesVcv log) := by
  show extractOn wordUnder shape commitment (lookupEval (commitEvals (transcriptOfVcv log))) = _
  rw [commitEvals, commitQueries_transcriptOfVcv]
  rfl

/-! ## A break in the commit experiment -/

/-- **A break in the commit experiment** of a deterministic commit phase of at most `Q` queries
with its opening: the verifier accepts an opening whose claim does not hold of the words the
extractor reads off the log's prefix at the commitment, with probability at most
`N · 2^-160 + N (N + 1) / 2^319 + N / 2^320`, `N = Q + verifierCallBound`. It is the engine's
event, a root hit, an out-of-domain collision or a non-constant fit. -/
theorem prEvent_break_le (logInvRate : ℕ) {Q : ℕ} (A₁ : OracleComp PcsCalls (RomCommit Q))
    (hA : (A₁ >>= romOpening logInvRate).IsTotalQueryBound Q) :
    Pr{let z ← commitExperiment A₁ (romOpening logInvRate) pcsV}[
        BreaksDet pcsTranscriptExtractor (z.1.2.1, z.1.2.2) ∧ CommitPrefix z.1.1 z.2.1 z.2.2] ≤
      ((Q + verifierCallBound : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 160 +
        (((Q + verifierCallBound) * (Q + verifierCallBound + 1) : ℕ) : ℝ≥0∞) / 2 ^ 319 +
        ((Q + verifierCallBound : ℕ) : ℝ≥0∞) / 2 ^ 320 := by
  sorry -- TODO(A2)

/-! ## Extraction -/

/-- Past `2^160` queries the statement's bound is at least one. -/
theorem one_le_extractionBoundVcv {Q : ℕ} (hQ : 2 ^ 160 < Q) : 1 ≤ extractionBoundVcv Q := by
  have h : (2 : ℝ≥0∞) ^ 160 ≤ (Q : ℝ≥0∞) := by exact_mod_cast hQ.le
  calc (1 : ℝ≥0∞) = 2 ^ 160 * 2⁻¹ ^ 160 := by
        rw [← mul_pow, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_pow]
    _ ≤ (Q + 2 ^ 15 : ℝ≥0∞) * 2⁻¹ ^ 160 := mul_le_mul' (h.trans le_self_add) le_rfl
    _ ≤ extractionBoundVcv Q := le_self_add

/-- **Extraction in the random-permutation model, in VCVio**, for the extractor on the commit
log's permutation queries. -/
theorem extraction_holds_vcv :
    ExtractionVcv fun shape commitment log ↦
      pcsTranscriptExtractor shape commitment (permutationQueriesVcv log) := by
  intro logInvRate adversary Q hQ
  have hV : verifierCallBound + 2 ≤ 2 ^ 15 := by decide
  rcases le_or_gt Q (2 ^ 160) with hcap | hcap
  · obtain ⟨A, hA, hle⟩ :=
      extractionExperimentVcv_le_det pcsVerifier logInvRate pcsTranscriptExtractor hQ
    obtain ⟨A₁, hA₁, hle'⟩ := detRun_le_commitExperiment pcsVerifier logInvRate hA
      (BreaksDet pcsTranscriptExtractor)
    calc _ ≤ _ := hle.trans hle'
      _ ≤ ((Q + verifierCallBound : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 160 +
            (((Q + verifierCallBound) * (Q + verifierCallBound + 1) : ℕ) : ℝ≥0∞) / 2 ^ 319 +
            ((Q + verifierCallBound : ℕ) : ℝ≥0∞) / 2 ^ 320 +
          rpmError (Q + verifierCallBound) :=
        add_le_add (prEvent_break_le logInvRate A₁ hA₁) le_rfl
      _ = ((Q + verifierCallBound : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 160 +
          ((((Q + verifierCallBound) * (Q + verifierCallBound + 1) : ℕ) : ℝ≥0∞) / 2 ^ 319 +
            rpmError (Q + verifierCallBound) +
            ((Q + verifierCallBound : ℕ) : ℝ≥0∞) / 2 ^ 320) := by ring
      _ ≤ extractionBoundVcv Q :=
        add_le_add (linear_le (by omega)) (quadratic_le hV hcap)
  · exact (prEvent_le_one _).trans (one_le_extractionBoundVcv hcap)

/-- **leanPCS's extraction** (`LeanPcs.Extraction`, `Security/LeanPcsSoundness.lean`), for the
commit-time extractor `pcsExtractor`. -/
theorem extraction_holds : Extraction pcsExtractor := by
  rw [extraction_iff_vcv verifierReadsInVcv, show (fun shape commitment
      (log : Common.OracleQueryLog) ↦ pcsExtractor shape commitment (transcriptOfVcv log)) =
    (fun shape commitment log ↦
      pcsTranscriptExtractor shape commitment (permutationQueriesVcv log)) from
    funext fun shape ↦ funext fun commitment ↦ funext fun log ↦
      pcsExtractor_transcriptOfVcv shape commitment log]
  exact extraction_holds_vcv

end LeanPcs

end
