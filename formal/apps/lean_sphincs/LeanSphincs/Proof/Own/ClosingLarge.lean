module

public import LeanSphincs.Proof.Own.Covers
public import LeanSphincs.Proof.Own.RouteLarge
public import LeanSphincs.Proof.Own.RouteHeavy

@[expose] public section

/-! The large routes at a level `x` of charged hash calls (the adversary's own and those of the final
verification), in a game of at most `Q` hash calls in all: the weighted baseline (`det_largeW`), one heavy
message (`det_largeH`), and both from a chain of covers checked with the cushion 1 (`det_large_caseD`). The
count `Q` enters only through the guesses of the seed and of `SK.prf`: the bound is `(x + 1) / 2^(D - 1)` plus
`2 (Q - (x + 1)) / 2^256`. -/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.Security.ForsPotential

variable [Params]

open Concrete HiddenGraph HiddenCost HiddenDebt GraphView Domination ForsPrice ForsSigner HiddenReveal
  leanSphincs.Base.Domination
open HiddenBridge PotentialA

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
attribute [local instance] Classical.propDecidable

/-- The guesses of the seed and of `SK.prf` among `Q` hash calls: those among `q` of them, and the others. -/
theorem seedTerm_split (Q q : ℕ) :
    2 * ((Q : ℝ≥0∞) / 2 ^ 256) ≤ 2 * ((q : ℝ≥0∞) / 2 ^ 256) + 2 * (((Q - q : ℕ) : ℝ≥0∞) / 2 ^ 256) := by
  rw [← mul_add, ← ENNReal.add_div]
  have h : (Q : ℝ≥0∞) ≤ (q : ℝ≥0∞) + ((Q - q : ℕ) : ℝ≥0∞) := by
    have : Q ≤ q + (Q - q) := by omega
    exact_mod_cast this
  gcongr

section ChainW

open Completeness SeedModel _root_.leanSphincs.Security.Graph Assembly Reduce Internalize

attribute [local instance] sampleCellFintypeInst sampleCellDecEq hiddenTableSampleable highsSampleable
  remainingSampleable

set_option maxRecDepth 100000 in
/-- Large levels, deterministic signer, weighted baseline: if the large-route inequality `hH0` holds at the
level `x`, with a cushion of 1 and a slack term `(x + 1 + N) 2^-G`, `G ≤ 254`, the advantage is at most
`(x + 1) / 2^(digestBits - 1)` plus the guesses of the seed among the other hash calls. -/
theorem det_largeW (hb : 0 < keptHeight topLayer) (G : ℕ) (hG : G ≤ 254) (adversary : Game.Adversary) (Q : ℕ)
    (hbound : Game.HasHashQueryBound adversary Q) (hQ : Q < 2 ^ 256)
    (a x : ℕ) (hown : Game.HasOwnQueryBound adversary a) (hx : a + verifierHashCalls ≤ x)
    (hxD : x + 1 ≤ 2 ^ (digestBits - 1))
    (hfairq : x + 2 ^ 32 + (H0.scanM - 1) * H0.LmaxOf x + (2 * H0.scanM - 1) ≤ 2 ^ digestBits)
    (hH0 : (1 - budget 0 x) + (x : ℝ≥0∞) * startExcessO (H0.wbarOf x) (baselineW x) x +
        ((x + 1 + signatureLimit : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ G ≤
      ((x + 1 : ℕ) : ℝ≥0∞) / 2 ^ (digestBits - 1)) :
    Game.forgeAdvantage adversary ≤
      ((x + 1 : ℕ) : ℝ≥0∞) / 2 ^ (digestBits - 1) + 2 * (((Q - (x + 1) : ℕ) : ℝ≥0∞) / 2 ^ 256) := by
  have h2D := two_pow_digestBits
  have htotal : 2 * ((x : ℕ) : ℝ) + 2 ≤ spaceReal := by
    unfold spaceReal
    have : (2 * x + 2 : ℕ) ≤ 2 ^ digestBits := by omega
    exact_mod_cast this
  have hmain := fun (gs : Absorb.STab) => large_seedFree_boundW hb (Memo.memoAdv (Absorb.absorb gs adversary))
    (Memo.memoAdv_noRepeat _) Q hQ a x (ownBound_memo_absorb gs adversary a hown) hx
    targetingAll
    (fun _ _ _ _ _ hprep => prepared_clean _ _ _ _ _ hprep) (H0.wbarOf x) (H0.LmaxOf x) (H0.fair_of x hfairq) htotal
  refine le_trans (Det.forgeAdvantage_le_seedFree adversary Q hbound _ hmain) ?_
  have hslack := large_slack_le x (x + 1) G hG le_rfl (lam (H0.LmaxOf x) 0 x)
    (H0.lam_start_le_pow x (G + 1) (by omega))
  calc _ ≤ (((1 - budget 0 x) + (x : ℝ≥0∞) * startExcessO (H0.wbarOf x) (baselineW x) x +
            lam (H0.LmaxOf x) 0 x) +
          ((x : ℕ) + signatureLimit) * expectedFail) +
          (2 * (((x + 1 : ℕ) : ℝ≥0∞) / 2 ^ 256) + 2 * (((Q - (x + 1) : ℕ) : ℝ≥0∞) / 2 ^ 256)) :=
        add_le_add le_rfl (seedTerm_split Q (x + 1))
    _ = ((1 - budget 0 x) + (x : ℝ≥0∞) * startExcessO (H0.wbarOf x) (baselineW x) x) +
          (((x : ℝ≥0∞) + signatureLimit) * expectedFail + 2 * (((x + 1 : ℕ) : ℝ≥0∞) / 2 ^ 256) +
            lam (H0.LmaxOf x) 0 x) + 2 * (((Q - (x + 1) : ℕ) : ℝ≥0∞) / 2 ^ 256) := by
        ring
    _ ≤ ((1 - budget 0 x) + (x : ℝ≥0∞) * startExcessO (H0.wbarOf x) (baselineW x) x) +
          ((x + 1 + signatureLimit : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ G +
          2 * (((Q - (x + 1) : ℕ) : ℝ≥0∞) / 2 ^ 256) := add_le_add (add_le_add le_rfl hslack) le_rfl
    _ ≤ _ := add_le_add hH0 le_rfl

set_option maxRecDepth 100000 in
/-- Large levels, deterministic signer, one heavy message. For a coin `wbar` that pays the rate at `x / 2`
cached digests and `Lmax` landed pairs, with a negligible cap term: if the large-route inequality `hH0` holds
at the level `x`, with a cushion of 1 and a slack term `(x + 1 + N) 2^-G`, `G ≤ 254`, the advantage is at most
`(x + 1) / 2^(digestBits - 1)` plus the guesses of the seed among the other hash calls. -/
theorem det_largeH (hb : 0 < keptHeight topLayer) (G : ℕ) (hG : G ≤ 254) (adversary : Game.Adversary) (Q : ℕ)
    (hbound : Game.HasHashQueryBound adversary Q) (hQ : Q < 2 ^ 256)
    (a x : ℕ) (hown : Game.HasOwnQueryBound adversary a) (hx : a + verifierHashCalls ≤ x)
    (hxD : x + 1 ≤ 2 ^ (digestBits - 1))
    (wbar : ℝ≥0∞) (Lmax : ℕ) (hfair : FairS wbar (x / 2) Lmax)
    (hlam : lam Lmax 0 x ≤ (2 : ℝ≥0∞)⁻¹ ^ (G + 1))
    (hH0 : (1 - budget 0 x) + (x : ℝ≥0∞) * startExcessH wbar (baselineW x) x +
        ((x + 1 + signatureLimit : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ G ≤
      ((x + 1 : ℕ) : ℝ≥0∞) / 2 ^ (digestBits - 1)) :
    Game.forgeAdvantage adversary ≤
      ((x + 1 : ℕ) : ℝ≥0∞) / 2 ^ (digestBits - 1) + 2 * (((Q - (x + 1) : ℕ) : ℝ≥0∞) / 2 ^ 256) := by
  have h2D := two_pow_digestBits
  have htotal : 2 * ((x : ℕ) : ℝ) + 2 ≤ spaceReal := by
    unfold spaceReal
    have : (2 * x + 2 : ℕ) ≤ 2 ^ digestBits := by omega
    exact_mod_cast this
  have hmain := fun (gs : Absorb.STab) => large_seedFree_boundH hb (Memo.memoAdv (Absorb.absorb gs adversary))
    (Memo.memoAdv_noRepeat _) Q hQ a x (ownBound_memo_absorb gs adversary a hown) hx
    targetingAll
    (fun _ _ _ _ _ hprep => prepared_clean _ _ _ _ _ hprep) wbar Lmax hfair htotal
  refine le_trans (Det.forgeAdvantage_le_seedFree adversary Q hbound _ hmain) ?_
  have hslack := large_slack_le x (x + 1) G hG le_rfl (lam Lmax 0 x) hlam
  calc _ ≤ (((1 - budget 0 x) + (x : ℝ≥0∞) * startExcessH wbar (baselineW x) x +
            lam Lmax 0 x) +
          ((x : ℕ) + signatureLimit) * expectedFail) +
          (2 * (((x + 1 : ℕ) : ℝ≥0∞) / 2 ^ 256) + 2 * (((Q - (x + 1) : ℕ) : ℝ≥0∞) / 2 ^ 256)) :=
        add_le_add le_rfl (seedTerm_split Q (x + 1))
    _ = ((1 - budget 0 x) + (x : ℝ≥0∞) * startExcessH wbar (baselineW x) x) +
          (((x : ℝ≥0∞) + signatureLimit) * expectedFail + 2 * (((x + 1 : ℕ) : ℝ≥0∞) / 2 ^ 256) +
            lam Lmax 0 x) + 2 * (((Q - (x + 1) : ℕ) : ℝ≥0∞) / 2 ^ 256) := by
        ring
    _ ≤ ((1 - budget 0 x) + (x : ℝ≥0∞) * startExcessH wbar (baselineW x) x) +
          ((x + 1 + signatureLimit : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ G +
          2 * (((Q - (x + 1) : ℕ) : ℝ≥0∞) / 2 ^ 256) := add_le_add (add_le_add le_rfl hslack) le_rfl
    _ ≤ _ := add_le_add hH0 le_rfl

end ChainW

set_option maxRecDepth 100000 in
/-- The bound at every level `x` with `x + 1 < 2^(D - 1)` and `qs ≤ x`, `qs` the start of a chain of light
covers, then heavy covers, checked with the cushion 1. -/
theorem det_large_caseD (hb0 : 0 < keptHeight topLayer) (D H b k a N : ℕ) (hD : digestBits = D)
    (hH : totalHeight = H) (hb : subtreeHeight = b) (hk : forsTrees = k) (ha : forsHeight = a)
    (hN : signatureLimit = N)
    (qs : ℕ) (covers heavy : List H0.CoverW) (hcov : checkCoversHD D H b k a 1 N qs covers heavy = true)
    (Q : ℕ) (hQ : Q < 2 ^ 256) (adversary : Game.Adversary) (hbound : Game.HasHashQueryBound adversary Q)
    (own x : ℕ) (hown : Game.HasOwnQueryBound adversary own) (hx : own + verifierHashCalls ≤ x)
    (hxD : x + 1 < 2 ^ (D - 1)) (hs : qs ≤ x) :
    Game.forgeAdvantage adversary ≤
      ((x + 1 : ℕ) : ℝ≥0∞) / ((2 ^ (D - 1) : ℕ) : ℝ≥0∞) + 2 * (((Q - (x + 1) : ℕ) : ℝ≥0∞) / 2 ^ 256) := by
  subst hD
  have hG : H0.slackOf digestBits ≤ 254 := Nat.min_le_right _ _
  rw [Nat.cast_pow, Nat.cast_ofNat]
  rcases checkCoversHD_sound digestBits H b k a 1 N heavy covers qs hcov x hs hxD with
    ⟨cover, -, qs', hcv, hqs, hqt⟩ | ⟨cover, -, qs', hcv, hqs, hqt⟩
  · have hcovb := H0.h0W_bound_of_coverD H b k a 1 N qs' cover hcv hH hb hk ha hN x hqs hqt
    have hfairq := H0.fair_of_coverD H b k a 1 N qs' cover hcv hH hb x hqt
    exact det_largeW hb0 (H0.slackOf digestBits) hG adversary Q hbound hQ own x hown hx hxD.le hfairq hcovb
  · have hcovb := H0.h0H_bound_of_coverD H b k a 1 N qs' cover hcv hH hb hk ha hN x hqs hqt
    have hfairq := H0.fair_of_coverHD H b k a 1 N qs' cover hcv hH hb x hqt
    exact det_largeH hb0 (H0.slackOf digestBits) hG adversary Q hbound hQ own x hown hx hxD.le (H0.wbarH x)
      (H0.LmaxOf x) (H0.fair_ofH x hfairq) (H0.lam_start_le_pow x _ (by omega)) hcovb

end leanSphincs.Security.ForsPotential
