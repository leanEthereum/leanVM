module

public import XmssSecurity.Proof.FirstRequestCredits
import all XmssSecurity.Proof.ChosenMessage

/-!
# Selected matches at the first request with the signer's actual randomizer

Conditioning on an observed first request leaves the randomizer row at its
leaf and message uniform. Summing these joint probabilities over every
possible request and cache recovers the private table used by the signer.
-/

public section
namespace LeanXmss.DerivationTable
open HashSig OracleComp OracleSpec Common Common.SufCma RandomizerSelection
open scoped ENNReal BigOperators

private noncomputable abbrev uniformMean {α : Type} [Fintype α] (f : α → ℝ≥0∞) : ℝ≥0∞ :=
  (∑ a, f a) / Fintype.card α

private theorem uniformMean_real {α : Type} [Fintype α] [Nonempty α] (f : α → ℝ≥0∞) (fin : ∀ a, f a ≠ ⊤) :
    uniformMean f = ENNReal.ofReal (𝔼 a, (f a).toReal) := by
  rw [Fintype.expect_eq_sum_div_card,ENNReal.ofReal_div_of_pos (by exact_mod_cast Fintype.card_pos),
    ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg),ENNReal.ofReal_natCast]
  unfold uniformMean
  simp only [ENNReal.ofReal_toReal (fin _)]

private theorem uniformMean_tsum {α β : Type} [Fintype α] (f : α → β → ℝ≥0∞) :
    uniformMean (fun a ↦ ∑' b, f a b) = ∑' b, uniformMean (fun a ↦ f a b) := by
  unfold uniformMean
  simp only [div_eq_mul_inv]
  rw [ENNReal.tsum_mul_right]
  congr 1
  calc
    _ = ∑' a, ∑' b, f a b := (tsum_fintype _).symm
    _ = ∑' b, ∑' a, f a b := tsum_comm
    _ = _ := tsum_congr fun b ↦ tsum_fintype _

private theorem uniformMean_sum {α β : Type} [Fintype α] [Fintype β] (f : α → β → ℝ≥0∞) :
    uniformMean (fun a ↦ ∑ b, f a b) = ∑ b, uniformMean (fun a ↦ f a b) := by
  simpa only [tsum_fintype] using uniformMean_tsum f

private theorem uniformMean_le {α : Type} [Fintype α] [Nonempty α] (f : α → ℝ≥0∞) (b : ℝ≥0∞)
    (le : ∀ a, f a ≤ b) : uniformMean f ≤ b := by
  have total := Finset.sum_le_sum (s := (Finset.univ : Finset α)) (fun a _ ↦ le a)
  refine (ENNReal.div_le_div total (le_refl (Fintype.card α : ℝ≥0∞))).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,div_eq_mul_inv,mul_right_comm,
    ENNReal.mul_inv_cancel (by exact_mod_cast Fintype.card_ne_zero) (by simp),one_mul]

private abbrev T := PrivateAddress → Digest

private noncomputable abbrev point (p : PublicParameter) (k : LeafIndex) (a : HashAdversary)
    (t : T) (z : Except Message Forgery × HashSpec.QueryCache) :=
  Pr{let u ← firstRequestHistory (tableValues p t) k a}[u = z]

private noncomputable def selected (p : PublicParameter) (k : LeafIndex) (z : Except Message Forgery × HashSpec.QueryCache)
    (base : Message → Randomizer) : ℝ≥0∞ :=
  match z.1 with
  | .error m => selectedMatchProbability p k m (base m) z.2
  | .ok _ => 0

private theorem rebase_point (p : PublicParameter) (k : LeafIndex) (a : HashAdversary) (z : Except Message Forgery × HashSpec.QueryCache) :
    uniformMean (fun t ↦ point p k a t z * selected p k z (fun m ↦ t (randomizerAddress k m))) =
      uniformMean (fun t ↦ uniformMean (fun b ↦ point p k a t z * selected p k z (fun _ ↦ b))) := by
  rcases z with ⟨m | f,c⟩
  · let score (t : T) (b : Digest) := point p k a t (.error m,c) * selectedMatchProbability p k m b c
    have fin (t : T) (b : Digest) : score t b ≠ ⊤ :=
      ENNReal.mul_ne_top ((prEvent_le_one _).trans_lt ENNReal.one_lt_top).ne
        ((prEvent_le_one _).trans_lt ENNReal.one_lt_top).ne
    change uniformMean (fun t ↦ score t (t (randomizerAddress k m))) = uniformMean (fun t ↦ uniformMean (score t))
    have inner (t : T) := uniformMean_real (score t) (fin t)
    simp_rw [inner]
    rw [uniformMean_real _ (fun t ↦ fin t _),uniformMean_real _ (fun _ ↦ ENNReal.ofReal_ne_top)]
    apply congrArg ENNReal.ofReal
    have nn (t : T) : 0 ≤ 𝔼 b, (score t b).toReal := Finset.expect_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg)
    simp only [ENNReal.toReal_ofReal,nn]
    exact mean_firstRequest_match p k a m c
  · simp [selected,uniformMean]

/-- Total joint mass, averaged over the private table, of reaching each
leaf's first request and selecting a partnered digest by the end of that
request. The seed for the search is the actual row of the table. -/
noncomputable def firstSelectionMass (p : PublicParameter) (a : HashAdversary) : ℝ≥0∞ :=
  uniformMean (fun t ↦ ∑ k, ∑' z, point p k a t z * selected p k z (fun m ↦ t (randomizerAddress k m)))

/-- Across the entire signing history, selecting an already partnered digest
at a first request costs at most two digest units per direct hash query. -/
theorem firstSelectionMass_le (p : PublicParameter) (a : HashAdversary) (q : Nat)
    (small : q ≤ 2^143) (direct : ∀ pk, QueryCostAtMost (a pk) advHashCalls q) :
    firstSelectionMass p a ≤ (2*q : ℝ≥0∞)/2^144 := by
  let w (t : T) (k : LeafIndex) (z : Except Message Forgery × HashSpec.QueryCache) :=
    uniformMean (fun b : Digest ↦ point p k a t z * selected p k z (fun _ ↦ b))
  have swap : firstSelectionMass p a = uniformMean (fun t : T ↦ ∑ k, ∑' z, w t k z) := by
    unfold firstSelectionMass
    rw [uniformMean_sum,uniformMean_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [uniformMean_tsum,uniformMean_tsum]
    exact tsum_congr fun z ↦ rebase_point p k a z
  rw [swap]
  have row (t : T) : ∑ k, ∑' z, w t k z ≤ (2*q : ℝ≥0∞)/2^144 := by
    refine le_trans (le_of_eq ?_) (first_request_selected_matches_le (tableValues p t) a q small direct)
    simp only [div_eq_mul_inv, Finset.sum_mul, ← ENNReal.tsum_mul_right]
    apply Finset.sum_congr rfl
    intro k _
    apply tsum_congr
    rintro ⟨m | f,c⟩
    · simp only [w,uniformMean,selected,← Finset.mul_sum,Fintype.card_bitVec,Nat.cast_pow,Nat.cast_ofNat,div_eq_mul_inv]
      rfl
    · simp [w,uniformMean,selected]
  exact uniformMean_le _ _ row

end LeanXmss.DerivationTable
end
