module

public import XmssSecurity.Proof.PackedHeaderMoment
import all XmssSecurity.Proof.PackedSelectionReserve

/-!
# Matching digest already present when the signer selects a randomizer

At a leaf's first signing request, the initial randomizer is uniform. The
probability that the selected digest has a partner by the end of that signing
search is charged to the actual number of occupied inputs under this leaf's
message header.
-/

public section
namespace XmssSecurity.Bridge.PackedSelection
open HashSig.OverPermutation OracleComp OracleSpec Common Common.SufCma randomOracle.Partners
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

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

private theorem empty_match (p root : PublicParameter) (k : LeafIndex) (ms : Finset Message) (c : HashSpec.QueryCache)
    (clean : occupiedAddresses (leafHeader p root k) c = ∅) :
    matchedWeight p root k (ms ×ˢ Finset.univ) c = 0 := by
  unfold matchedWeight
  apply Finset.sum_eq_zero
  intro i _
  apply prEvent_eq_zero_of_forall_mem_support
  rintro z _ ⟨r,_,w,hit,_⟩
  have here : Concrete.encodingHashInput p root k i.1 r ∈ occupiedAddresses (leafHeader p root k) c :=
    ⟨header_input .., by simp [hit]⟩
  rw [clean] at here
  exact here

/-- For an adaptively chosen message and a uniform starting randomizer, the
sum of partnered selection probabilities over all starts is at most twice
the expected number of occupied inputs at this header. Dividing by the
`2^144` equally likely starts gives the probability for a uniform start. -/
theorem chosen_match_sum_le {α : Type} (p root : PublicParameter) (k : LeafIndex) (choose : α → Message)
    (caller : OracleComp World α) (q : Nat) (small : q ≤ 2^143)
    (budget : QueryCostAtMost caller (headerCost (leafHeader p root k)) q)
    (c : HashSpec.QueryCache) (clean : occupiedAddresses (leafHeader p root k) c = ∅) :
    let run := (simulateQ HashSpec.romImpl caller).run c
    (∑' z, Pr{let u ← run}[u = z] * ∑ base, selectedMatchProbability p root k (choose z.1) base z.2) ≤
      2 * ∑' z, Pr{let u ← run}[u = z] * ((occupiedAddresses (leafHeader p root k) z.2).ncard : ℝ≥0∞) := by
  intro run
  let D : ℝ≥0∞ := 2^144
  let rate := ENNReal.ofReal codewordFraction
  let h := leafHeader p root k
  let cost (c : HashSpec.QueryCache) : ℝ≥0∞ := (occupiedAddresses h c).ncard
  let hits (c : HashSpec.QueryCache) : ℝ≥0∞ := (acceptedAddresses h c).ncard
  let weight (c : HashSpec.QueryCache) := cachedWeight p root k (Finset.univ ×ˢ Finset.univ) c
  let sel (z : α × HashSpec.QueryCache) := ∑ base, selectedMatchProbability p root k (choose z.1) base z.2
  have Dcancel : D*D⁻¹ = 1 := ENNReal.mul_inv_cancel (by norm_num [D]) (by norm_num [D])
  have pcancel : rate*rate⁻¹ = 1 := ENNReal.mul_inv_cancel
    (ENNReal.ofReal_pos.mpr (by norm_num [codewordFraction])).ne' ENNReal.ofReal_ne_top
  have zero : acceptedAddresses h c = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro x ⟨hdr,w,entry,_⟩
    have mem : x ∈ occupiedAddresses (leafHeader p root k) c := ⟨hdr,by simp [entry]⟩
    rw [clean] at mem
    exact mem
  have start := adaptive_chosen_match_le p root k Finset.univ choose (fun _ ↦ Finset.mem_univ _) caller c
    (show (acceptedAddresses h c).Finite from zero ▸ Set.finite_empty)
  dsimp only at start
  rw [acceptance_eq,empty_match _ _ _ _ _ clean] at start
  simp only [show leafHeader p root k = h from rfl, zero,Set.ncard_empty,Nat.cast_zero,zero_mul,mul_zero,add_zero,zero_add,
    Fintype.card_bitVec] at start
  have raw : avg run (fun z ↦ rate * sel z) ≤ avg run (fun z ↦ D⁻¹*(hits z.2*weight z.2) + hits z.2) := by
    refine start.trans_eq ?_
    apply tsum_congr
    intro z
    apply congrArg (_ * ·)
    change (1/D)*(hits z.2*weight z.2) + (↑(2^144 : Nat) : ℝ≥0∞)*((1/D)*hits z.2) = _
    rw [Nat.cast_pow,Nat.cast_ofNat,one_div, ← mul_assoc D D⁻¹, Dcancel,one_mul]
  have reserve := expected_cached_weight_le p root k Finset.univ q small caller budget c clean
  change avg run (fun z ↦ (hits z.2*weight z.2)/rate) ≤ D*avg run (fun z ↦ cost z.2) at reserve
  have successes := expected_accepted_eq_occupied h q caller budget c clean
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

end XmssSecurity.Bridge.PackedSelection
end
