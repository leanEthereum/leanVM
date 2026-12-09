module

public import XmssSecurity.Proof.TranscriptOccupancy
public import XmssSecurity.SigningRequests
import all XmssSecurity.Proof.TranscriptAllocation
import all XmssSecurity.Proof.TranscriptRisk
import all XmssSecurity.Proof.TranscriptOccupancy
import all XmssSecurity.Proof.TableSelection
import all XmssSecurity.Proof.CleanReplay

/-!
# A numerical security bound with unrestricted signing requests

The cached first-request and post-signature costs share the physical direct
query budget. Averaging over the hidden chain data and adding the concealed
predecessor term bounds strong forgery in the byte-level permutation game.
-/

public section
namespace LeanXmss.ProgrammedChains
open HashSig HashSig.OverPermutation OracleSpec OracleComp Common Common.SufCma
open DerivationTable VerifierWitness
open scoped ENNReal BigOperators

private theorem uniform_mono {I : Type} [Fintype I] {f g : I → ℝ≥0∞} (le : ∀ i, f i ≤ g i) :
    uniformMean f ≤ uniformMean g := ENNReal.div_le_div (Finset.sum_le_sum (fun i _ ↦ le i)) le_rfl

private theorem exchange {I J : Type} [Fintype I] (draw : ProbComp J) (f : I → J → ℝ≥0∞) :
    uniformMean (fun t ↦ mean draw (f t)) = mean draw (fun u ↦ uniformMean (fun t ↦ f t u)) := by
  unfold mean
  rw [uniformMean_tsum]
  apply tsum_congr
  intro j
  unfold uniformMean
  rw [← Finset.mul_sum]
  simp only [div_eq_mul_inv,mul_assoc]

attribute [local irreducible] cleanWitnessPr setupRisk jointRisk

private theorem expect_le_const {I : Type} [Fintype I] [Nonempty I] (f : I → ℝ) (v : ℝ) (le : ∀ i, f i ≤ v) : (𝔼 i, f i) ≤ v :=
  (Finset.expect_le_expect (fun i _ ↦ le i)).trans_eq (Fintype.expect_const _)

private theorem mean_cleanWitness (p : PublicParameter) (ends : Ends) (high : Position → BitVec 112)
    (a : HashAdversary) (q : Nat) (small : q+103 ≤ 2^143) (direct : ∀ pk, QueryCostAtMost (a pk) advHashCalls q) :
    (𝔼 base : BaseTable, (cleanWitnessPr p ends high (fun j m ↦ base (j,m)) a).toReal) ≤
      ((2*q+104 : Nat) : ℝ)/2^144 := by
  let w (t : BaseTable) := cleanWitnessPr p ends high (fun j m ↦ t (j,m)) a
  let U : ℝ≥0∞ := ((2*q+104 : Nat) : ℝ≥0∞)/2^144
  have total : uniformMean w ≤ U := by
    refine (uniform_mono (I := BaseTable) (f := w) (g := fun t ↦ jointRisk p ends high (fun j m ↦ t (j,m)) a) (fun t ↦ cleanWitnessPr_le_jointRisk p ends high (fun j m ↦ t (j,m)) a)).trans ?_
    have expand (t : BaseTable) : jointRisk p ends high (fun j m ↦ t (j,m)) a = mean ($ᵗ (Position → Digest)) (fun u ↦ setupRisk p u ends high (fun j m ↦ t (j,m)) a) := by unfold jointRisk setupRisk; rfl
    simp_rw [expand]
    change uniformMean (fun t : BaseTable ↦ mean ($ᵗ (Position → Digest)) (fun u ↦ setupRisk p u ends high (fun j m ↦ t (j,m)) a)) ≤ U
    rw [exchange]
    exact mean_le_const _ _ _ fun u ↦ setupRisk_numerical p u ends high a q small direct
  have finite (t : BaseTable) : w t ≠ ⊤ := by
    unfold w cleanWitnessPr
    exact ((prEvent_le_one _).trans_lt ENNReal.one_lt_top).ne
  rw [uniformMean_real w finite] at total
  have pos : 0 ≤ 𝔼 t, (w t).toReal := Finset.expect_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg)
  have realBound := ENNReal.toReal_mono (show U ≠ ⊤ by unfold U; finiteness) total
  simpa only [ENNReal.toReal_ofReal pos,U,ENNReal.toReal_div,ENNReal.toReal_natCast,ENNReal.toReal_pow,
    ENNReal.toReal_ofNat] using realBound

/-- In the complete contact-free game both surviving witnesses together cost
at most two digest units per adversary query and 104 verifier units. -/
theorem averageCleanWitness_numerical (a : HashAdversary) (q : Nat) (small : q+103 ≤ 2^143)
    (direct : ∀ pk, QueryCostAtMost (a pk) advHashCalls q) :
    averageCleanWitness a ≤ (2*(q : ℝ)+104)/2^144 := by
  unfold averageCleanWitness
  apply expect_le_const
  intro p
  rw [Finset.expect_comm]
  apply expect_le_const
  intro r
  simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using
    mean_cleanWitness p (chainEndpoints r) (chainHigh r) a q small direct

/-- The averaged hash-oracle win obeys a numerical bound without any witness
or game-comparison assumptions. -/
theorem rom_estimate_three (q : Nat) (small : q+103 ≤ 2^143) :
    RomEstimate q ((3*(q : ℝ)+173)/2^144) := by
  intro a direct _
  have clean := (averageMaskedCleanWin_le_cleanWitness a).trans (averageCleanWitness_numerical a q small direct)
  refine (averageRomWin_le_masked_clean a q direct).trans ((add_le_add clean le_rfl).trans_eq ?_)
  ring

/-- Every signing budget satisfies the shared 142-exponent security statement
with slack 52, for the actual 144-bit byte scheme and its permutation game. -/
theorem stronglyUnforgeable_142 (n : Nat) :
    Rpm.SufCma.StronglyUnforgeable RandomPermutationModel.sufCmaScheme n 52 142 := by
  apply stronglyUnforgeable_of_romEstimate
  intro q small a hd hr
  have bound := rom_estimate_three q (by omega) a hd hr
  apply bound.trans
  have nonnegative : 0 ≤ (q : ℝ) := Nat.cast_nonneg _
  norm_num
  linarith

/-- The real byte-level forgery probability under a budget on direct permutation
calls alone. The signing transcript may contain arbitrarily many requests. -/
theorem forgery_probability_le_three (q : Nat) (a : MasterSeed.Adversary)
    (direct : ∀ pk, (a pk).QueryCostAtMost Rpm.SufCma.adversaryPermutationCost q) :
    Rpm.Pr (Rpm.run (Rpm.SufCma.forgeryGame RandomPermutationModel.sufCmaScheme a)) (· = true) ≤
      (3*(q : Rat)+175)/2^144 + q/2^254 := by
  by_cases small : q+103 ≤ 2^143
  · obtain ⟨b, hd, hr, win⟩ := RequestLimit.exists_capped a q direct
    let v : Rat := (3*(q : Rat)+173)/2^144
    have transferred := forgery_probability_le_rom_estimate b q v hd hr (by omega) (by
      dsimp [v]
      push_cast
      exact rom_estimate_three q small (hashAdversary b)
        (fun pk ↦ (hashAdversary_cost b q lifetime hd hr pk).1)
        (fun pk ↦ (hashAdversary_cost b q lifetime hd hr pk).2))
    exact (win.trans transferred).trans_eq (by dsimp [v]; ring)
  · apply (Rpm.PermutationProgramming.prob_le_one _ _).trans
    have room : (2:Rat)^144 ≤ 3*(q:Rat)+175 := by
      exact_mod_cast (show 2^144 ≤ 3*q+175 by omega)
    exact (one_le_div (by positivity) |>.mpr room).trans (le_add_of_nonneg_right (by positivity))

/-- A single fraction with slack 44 applies at every signing budget. -/
theorem stronglyUnforgeable_142_44 (n : Nat) :
    Rpm.SufCma.StronglyUnforgeable RandomPermutationModel.sufCmaScheme n 44 142 := by
  intro q a direct _
  apply (forgery_probability_le_three q a direct).trans
  norm_num
  linarith only [Nat.cast_nonneg (α := Rat) q]

end LeanXmss.ProgrammedChains
end
