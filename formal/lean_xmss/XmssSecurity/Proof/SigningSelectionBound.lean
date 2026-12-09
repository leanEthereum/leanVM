module

public import XmssSecurity.Proof.HeaderCacheMoment
import all XmssSecurity.Proof.SelectionReserve

/-!
# Matching digest already present when the signer selects a randomizer

At a leaf's first signing request, the initial randomizer is uniform. The
probability that the selected digest has a partner by the end of that signing
search is charged to the actual number of occupied inputs under this leaf's
message header.
-/

public section
namespace LeanXmss.RandomizerSelection
open HashSig OracleComp OracleSpec Common Common.SufCma randomOracle.Partners
open scoped ENNReal

private noncomputable abbrev avg {α : Type} (run : ProbComp α) (f : α → ℝ≥0∞) :=
  ∑' z, Pr{let u ← run}[u = z] * f z

private theorem avg_mul {α : Type} (run : ProbComp α) (c : ℝ≥0∞) (f : α → ℝ≥0∞) :
    avg run (fun z ↦ c * f z) = c * avg run f := by
  unfold avg
  rw [← ENNReal.tsum_mul_left]
  exact tsum_congr fun z ↦ mul_left_comm ..

private theorem avg_add {α : Type} (run : ProbComp α) (f g : α → ℝ≥0∞) :
    avg run (fun z ↦ f z + g z) = avg run f + avg run g := by
  simp only [avg,mul_add,tsum_add]

private theorem empty_match (p : PublicParameter) (k : LeafIndex) (ms : Finset Message) :
    matchedWeight p k (ms ×ˢ Finset.univ) ∅ = 0 := by
  unfold matchedWeight
  apply Finset.sum_eq_zero
  intro i _
  apply prEvent_eq_zero_of_forall_mem_support
  rintro z _ ⟨_,_,w,hit,_⟩
  cases hit

/-- For an adaptively chosen message and a uniform starting randomizer, the
sum of partnered selection probabilities over all starts is at most twice
the expected number of occupied inputs at this header. Dividing by the
`2^144` equally likely starts gives the probability for a uniform start. -/
theorem chosen_match_sum_le {α : Type} (p : PublicParameter) (k : LeafIndex) (choose : α → Message)
    (caller : OracleComp World α) (q : Nat) (small : q ≤ 2^143)
    (budget : QueryCostAtMost caller (headerCost (leafHeader p k)) q) :
    let run := (simulateQ HashSpec.romImpl caller).run ∅
    (∑' z, Pr{let u ← run}[u = z] * ∑ base, selectedMatchProbability p k (choose z.1) base z.2) ≤
      2 * ∑' z, Pr{let u ← run}[u = z] * ((occupiedAddresses (leafHeader p k) z.2).ncard : ℝ≥0∞) := by
  intro run
  let D : ℝ≥0∞ := 2^144
  let rate := ENNReal.ofReal codewordFraction
  let h := leafHeader p k
  let cost (c : HashSpec.QueryCache) : ℝ≥0∞ := (occupiedAddresses h c).ncard
  let hits (c : HashSpec.QueryCache) : ℝ≥0∞ := (acceptedAddresses h c).ncard
  let weight (c : HashSpec.QueryCache) := cachedWeight p k (Finset.univ ×ˢ Finset.univ) c
  let sel (z : α × HashSpec.QueryCache) := ∑ base, selectedMatchProbability p k (choose z.1) base z.2
  have Dcancel : D*D⁻¹ = 1 := ENNReal.mul_inv_cancel (by norm_num [D]) (by norm_num [D])
  have pcancel : rate*rate⁻¹ = 1 := ENNReal.mul_inv_cancel
    (ENNReal.ofReal_pos.mpr (by norm_num [codewordFraction])).ne' ENNReal.ofReal_ne_top
  have zero : acceptedAddresses h ∅ = ∅ := by ext x; simp [acceptedAddresses]
  have start := adaptive_chosen_match_le p k Finset.univ choose (fun _ ↦ Finset.mem_univ _) caller ∅
    (show (acceptedAddresses h ∅).Finite from zero ▸ Set.finite_empty)
  dsimp only at start
  rw [acceptance_eq,empty_match] at start
  simp only [show leafHeader p k = h from rfl, zero,Set.ncard_empty,Nat.cast_zero,zero_mul,mul_zero,add_zero,zero_add,
    Fintype.card_bitVec] at start
  have raw : avg run (fun z ↦ rate * sel z) ≤ avg run (fun z ↦ D⁻¹*(hits z.2*weight z.2) + hits z.2) := by
    refine start.trans_eq ?_
    apply tsum_congr
    intro z
    apply congrArg (_ * ·)
    change (1/D)*(hits z.2*weight z.2) + (↑(2^144 : Nat) : ℝ≥0∞)*((1/D)*hits z.2) = _
    rw [Nat.cast_pow,Nat.cast_ofNat,one_div, ← mul_assoc D D⁻¹, Dcancel,one_mul]
  have reserve := expected_cached_weight_le p k Finset.univ q small caller budget
  change avg run (fun z ↦ (hits z.2*weight z.2)/rate) ≤ D*avg run (fun z ↦ cost z.2) at reserve
  have successes := expected_accepted_eq_occupied h q caller budget
  change avg run (fun z ↦ hits z.2) = rate*avg run (fun z ↦ cost z.2) at successes
  have paid : avg run (fun z ↦ D⁻¹*(hits z.2*weight z.2)) ≤ rate * avg run (fun z ↦ cost z.2) := by
    calc
      _ = avg run (fun z ↦ (rate*D⁻¹)*((hits z.2*weight z.2)/rate)) := by
        apply tsum_congr
        intro z
        apply congrArg (_ * ·)
        dsimp only
        rw [div_eq_mul_inv,show rate*D⁻¹*(hits z.2*weight z.2*rate⁻¹) =
          (rate*rate⁻¹)*(D⁻¹*(hits z.2*weight z.2)) by ac_rfl,pcancel,one_mul]
      _ ≤ (rate*D⁻¹)*(D*avg run (fun z ↦ cost z.2)) := by rw [avg_mul]; exact mul_le_mul_right reserve _
      _ = _ := by rw [show rate*D⁻¹*(D*avg run (fun z ↦ cost z.2)) =
          (D*D⁻¹)*(rate*avg run (fun z ↦ cost z.2)) by ac_rfl,Dcancel,one_mul]
  rw [avg_mul,avg_add,successes] at raw
  have bound := raw.trans (add_le_add paid le_rfl)
  change avg run sel ≤ 2 * avg run (fun z ↦ cost z.2)
  calc
    _ = rate⁻¹*(rate*avg run sel) := by rw [← mul_assoc,mul_comm rate⁻¹,pcancel,one_mul]
    _ ≤ rate⁻¹*(rate*avg run (fun z ↦ cost z.2) + rate*avg run (fun z ↦ cost z.2)) := mul_le_mul_right bound _
    _ = _ := by rw [← two_mul,show rate⁻¹*(2*(rate*avg run (fun z ↦ cost z.2))) =
        (rate*rate⁻¹)*(2*avg run (fun z ↦ cost z.2)) by ac_rfl,pcancel,one_mul]

end LeanXmss.RandomizerSelection
end
