module

public import XmssSecurity.Proof.PackedCoverageBudget
public import XmssSecurity.Proof.PackedVerifierRemainder
import all XmssSecurity.Proof.PackedProbeMean
import all XmssSecurity.Proof.PackedOccupancy
import all XmssSecurity.Proof.PackedAllocation
import all XmssSecurity.Proof.PackedTranscriptRisk
import all XmssSecurity.Proof.PackedDigest
import all XmssSecurity.Proof.PackedDisclosedCache
import all XmssSecurity.Proof.PackedVerifierRemainder
import all XmssSecurity.Proof.PackedVerifierCost
import all XmssSecurity.Proof.PackedSigningTransition
import all XmssSecurity.Proof.DisclosureGame
import all XmssSecurity.Proof.PackedAdaptiveDigest
import all XmssSecurity.Proof.Bridge.Verify

/-! # Expected blind probes of the final verifier -/

public section
namespace XmssSecurity.Bridge.PackedAccounting
open OracleComp OracleSpec Common PackedSelection LeanXmss.ProgrammedChains
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

private theorem probe_cap {α : Type} (u : Position → Digest) (x : OracleComp DisclosureSpec α)
    (n : Nat) (cap : QueryCostAtMost x disclosureCost n) (c : HashSpec.QueryCache) :
    probeEval u x c (fun _ _ => 0) ≤ (n:ℝ≥0∞)/2^144 := by
  refine (probe_step_bound u x n cap c _).trans ?_
  simp [mean]

private theorem mean_bad {α : Type} (draw : ProbComp α) (bad : α → Prop) (f : α → ℝ≥0∞)
    (base loss : ℝ≥0∞) (small : ∀ a ∈ support draw, ¬bad a → f a ≤ base)
    (large : ∀ a ∈ support draw, f a ≤ base + loss) :
    mean draw f ≤ base + Pr{let a ← draw}[bad a] * loss := by
  classical
  apply (mean_mono_support draw (g := fun a => base + if bad a then loss else 0) _).trans_eq
  · rw [mean_const_add, mean,prEvent_eq_tsum_ite,← ENNReal.tsum_mul_right]
    congr 1
    apply tsum_congr
    intro a
    by_cases b : bad a <;> simp [b]
  · intro a ha
    by_cases b : bad a <;> simp [b,small a ha,large a ha]

private theorem rate_times_probes : rate * (69 / 2^144) ≤ 1 / 2^144 := by
  unfold rate
  rw [acceptance_rate]
  apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
  norm_num [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_pow]

private noncomputable abbrev verifierLoss (pk : PublicKey) (f : Forgery)
    (u : Position → Digest) (ends : Ends) (high : Position → BitVec 112)
    (depth : Depths) (c : HashSpec.QueryCache) :=
  probeEval u (simulateQ (maskedHash pk.parameter ends high depth)
    (LeanXmss.Verification.verifyWithHash (m := OracleComp LeanXmss.HashSpec)
      (toRealPk pk) f.message (toRealSig f.leafIndex f.signature))) c (fun _ _ => 0)

attribute [local irreducible] LeanXmss.Verification.afterDigest maskedHash

private theorem verifierLoss_le (pk : PublicKey) (f : Forgery) (u : Position → Digest)
    (ends : Ends) (high : Position → BitVec 112) (depth : Depths) (c : HashSpec.QueryCache) :
    verifierLoss pk f u ends high depth c ≤ 69 / 2^144 := by
  apply probe_cap _ _ 69 _ _
  exact isWeightBound_simulateQ _ _ _ (LeanXmss.Verification.masked_le_chainFee pk.parameter ends high depth)
    (LeanXmss.Verification.verify_chain_cost ..)

private theorem verifierLoss_of_covered (pk : PublicKey) (f : Forgery) (u : Position → Digest)
    (ends : Ends) (high : Position → BitVec 112) (depth : Depths) (c : HashSpec.QueryCache)
    (ok : Covered pk.parameter pk.root depth c) :
    verifierLoss pk f u ends high depth c ≤ 1 / 2^144 := by
  let sig := toRealSig f.leafIndex f.signature
  let addr := Concrete.encodingHashInput pk.parameter pk.root f.leafIndex f.message f.signature.randomness
  let tail w := simulateQ (maskedHash pk.parameter ends high depth) (LeanXmss.Verification.afterDigest (toRealPk pk) sig w)
  have cap w c' : probeEval u (tail w) c' (fun _ _ => 0) ≤ 69/2^144 :=
    probe_cap u _ 69 (LeanXmss.Verification.afterDigest_probe_cost (toRealPk pk) f.message sig ends high depth w) c'
  have cheap w c' (seen : ∀ digits, LeanXmss.Codeword.decode (truncateHash w) = some digits →
      ∀ i, depth f.leafIndex i ≤ digits i) : probeEval u (tail w) c' (fun _ _ => 0) ≤ 0 := by
    have cost : QueryCostAtMost (tail w) disclosureCost 0 :=
      LeanXmss.Verification.afterDigest_disclosed_cost (toRealPk pk) sig ends high depth w seen
    exact (probe_cap u (tail w) 0 cost c').trans_eq (by rw [Nat.cast_zero,ENNReal.zero_div])
  have disappear : decodeProbe pk.parameter addr = none := by
    cases h : decodeProbe pk.parameter addr with
    | none => rfl
    | some pair =>
      obtain ⟨a,v⟩ := pair
      have eq := (decodeProbe_eq_some ..).mp h
      exact (LeanXmss.VerifierWitness.atSite_ne_digest
        (LeanXmss.VerifierWitness.chain_atSite pk.parameter a.1 a.2.1 a.2.2 v) _ _ _ _ _
        (eq.trans (message_input pk.parameter pk.root f.leafIndex f.message f.signature.randomness).symm)).elim
  unfold verifierLoss
  rw [LeanXmss.Verification.verify_eq_afterDigest, message_input, simulateQ_bind,simulateQ_spec_query,probe_bind]
  change probeEval u (maskedHash pk.parameter ends high depth addr) c
    (fun w c' => probeEval u (tail w) c' (fun _ _ => 0)) ≤ _
  simp only [maskedHash,physicalProbe,disappear,simulateQ_pure,pure_bind]
  change mean ((HashSpec.romImpl (.inr addr)).run c) (fun z => probeEval u (tail z.1) z.2 (fun _ _ => 0)) ≤ _
  cases hx : c addr with
  | some w =>
    rw [show (HashSpec.romImpl (.inr addr)).run c = pure (w,c) from QueryImpl.withCaching_run_some _ hx,mean,tsum_prEvent_pure_mul]
    apply (cheap w c _).trans bot_le
    intro digits hd
    unfold LeanXmss.Codeword.decode at hd
    split at hd
    · next valid =>
        cases hd
        exact ok _ _ _ w hx ((mem_accepted w).mpr valid)
    · cases hd
  | none =>
    rw [show (HashSpec.romImpl (.inr addr)).run c = (fun w => (w,c.cacheQuery addr w)) <$> ($ᵗ HashOutput) from QueryImpl.withCaching_run_none _ hx]
    simp only [mean,tsum_prEvent_map_mul]
    change mean ($ᵗ HashOutput) (fun w => probeEval u (tail w) (c.cacheQuery addr w) (fun _ _ => 0)) ≤ _
    apply (mean_bad _ (· ∈ accepted) _ 0 (69/2^144) _ _).trans
    · simpa only [zero_add] using rate_times_probes
    · intro w _ reject
      apply cheap
      intro digits eq
      have invalid := mt (mem_accepted w).2 reject
      have no : LeanXmss.Codeword.decode (truncateHash w) = none := ite_eq_right invalid
      rw [no] at eq
      cases eq
    · exact fun w _ => (cap w _).trans_eq (zero_add _).symm

end XmssSecurity.Bridge.PackedAccounting
end
