module

public import XmssSecurity.Proof.PackedChosenMessage
import all XmssSecurity.Proof.PackedDigest
import all VCVio.OracleComp.QueryTracking.CountingOracle.BernoulliMoment
import VCVio.OracleComp.QueryTracking.CountingOracle.ObserveTrials

/-!
# Cached search weight under a message header

Each message and randomizer pair names a distinct cache input. Summing the
cached selection weights over possible signing messages therefore charges a
physical cache entry at most once in each of the occupied and accepted counts.
-/

public section
namespace XmssSecurity.Bridge.PackedSelection
open HashSig.OverPermutation OracleComp OracleSpec randomOracle.Partners AcceptedScan Common.SufCma
open scoped ENNReal BigOperators
set_option backward.isDefEq.respectTransparency false

/-- Occupied cache inputs with a given physical header. -/
def occupiedAddresses (h : Option Slice) (c : HashSpec.QueryCache) : Set HashInput :=
  {x | header x = h ∧ (c x).isSome}

private theorem rows_le (p root : PublicParameter) (k : LeafIndex) (ms : Finset Message)
    (rows : Message → Finset Randomness) (cells : Set HashInput) (finite : cells.Finite)
    (within : ∀ m ∈ ms, ∀ r ∈ rows m, Concrete.encodingHashInput p root k m r ∈ cells) :
    ∑ m ∈ ms, (rows m).card ≤ cells.ncard := by
  classical
  rw [← Finset.card_sigma, Set.ncard_eq_toFinset_card cells finite]
  apply Finset.card_le_card_of_injOn (fun i : Σ _ : Message, Randomness ↦ Concrete.encodingHashInput p root k i.1 i.2)
  · rintro ⟨m,r⟩ hi
    obtain ⟨hm,hr⟩ := Finset.mem_sigma.mp hi
    exact finite.mem_toFinset.mpr (within m hm r hr)
  · rintro ⟨m,r⟩ _ ⟨n,t⟩ _ eq
    obtain ⟨rfl,rfl⟩ := (Concrete.encodingHashInput_inj eq).2.2.2
    rfl

/-- Across all possible messages the cached search weight is bounded by the
occupied and accepted physical entries of this leaf. -/
theorem cachedWeight_le_addresses (p root : PublicParameter) (k : LeafIndex) (messages : Finset Message)
    (c : HashSpec.QueryCache) (finite : (occupiedAddresses (leafHeader p root k) c).Finite) :
    let rate := Pr{let y ← $ᵗ HashOutput}[y ∈ accepted]
    rate * cachedWeight p root k (messages ×ˢ Finset.univ) c ≤
      rate * (occupiedAddresses (leafHeader p root k) c).ncard +
      (1-rate) * (acceptedAddresses (leafHeader p root k) c).ncard := by
  classical
  intro rate
  have fa : (acceptedAddresses (leafHeader p root k) c).Finite := finite.subset (by
    rintro x ⟨head,w,eq,_⟩
    exact ⟨head, by simp [eq]⟩)
  have occ := rows_le p root k messages (fun m ↦ occupied (Concrete.encodingHashInput p root k m) c) _ finite (by
    intro m _ r mem
    exact ⟨header_input .., (Finset.mem_filter.mp mem).2⟩)
  have valid := rows_le p root k messages (fun m ↦ validRows accepted (Concrete.encodingHashInput p root k m) c) _ fa (by
    intro m _ r mem
    simp only [validRows, Finset.mem_filter, Finset.mem_univ, true_and] at mem
    obtain ⟨w,hw,hit⟩ := mem
    exact ⟨header_input ..,w,hit,hw⟩)
  refine (cachedWeight_le p root k messages c).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  simp only [← Nat.cast_sum]
  exact add_le_add (mul_le_mul_right (Nat.cast_le.mpr occ) _) (mul_le_mul_right (Nat.cast_le.mpr valid) _)

private theorem reserve_le_real (p κ n V q : ℝ) (hp : 0 < p) (hp1 : p < 1) (hk : 0 < κ) (hn : 0 ≤ n)
    (hnq : n ≤ q) :
    V * (n + V * (1 - p) / p) / p ≤
      (2 - p + 3 / 2 * κ) * q * n + (1 + 3 / (2 * κ)) * (V / p - n) ^ 2 := by
  set δ := V / p - n with hδ
  have hV : V = p * (n + δ) := by rw [hδ]; field_simp; ring
  have hL : V * (n + V * (1 - p) / p) / p =
      (2 - p) * n ^ 2 + (3 - 2 * p) * n * δ + (1 - p) * δ ^ 2 := by
    rw [hV]; field_simp; ring
  have hX : 2 * n * δ ≤ κ * n ^ 2 + δ ^ 2 / κ := by
    have h0 : 0 ≤ (κ * n - δ) ^ 2 / κ := by positivity
    have e : (κ * n - δ) ^ 2 / κ = κ * n ^ 2 - 2 * n * δ + δ ^ 2 / κ := by field_simp; ring
    linarith only [h0, e]
  have hK : 0 ≤ κ * n ^ 2 + δ ^ 2 / κ := by positivity
  have h3 : (3 - 2 * p) * n * δ ≤ 3 / 2 * (κ * n ^ 2 + δ ^ 2 / κ) := by
    have e : (3 - 2 * p) * n * δ = (3 / 2 - p) * (2 * n * δ) := by ring
    rw [e]
    exact (mul_le_mul_of_nonneg_left hX (by linarith only [hp1])).trans
      (mul_le_mul_of_nonneg_right (sub_le_self _ hp.le) hK)
  have hq : (2 - p + 3 / 2 * κ) * n ^ 2 ≤ (2 - p + 3 / 2 * κ) * q * n := by
    rw [pow_two, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hnq hn)
      (by linarith only [hp1, hk])
  have hδ2 : (1 - p) * δ ^ 2 ≤ δ ^ 2 := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (sub_le_self 1 hp.le) (sq_nonneg δ)
  rw [hL]
  calc (2 - p) * n ^ 2 + (3 - 2 * p) * n * δ + (1 - p) * δ ^ 2
      ≤ (2 - p) * n ^ 2 + 3 / 2 * (κ * n ^ 2 + δ ^ 2 / κ) + δ ^ 2 := add_le_add (add_le_add le_rfl h3) hδ2
    _ = (2 - p + 3 / 2 * κ) * n ^ 2 + (1 + 3 / (2 * κ)) * δ ^ 2 := by field_simp; ring
    _ ≤ _ := add_le_add hq le_rfl

/-- Fresh acceptance probability of a 144-bit codeword digest over the reals. -/
noncomputable def codewordFraction : ℝ := 171599407929672932648141304823101934536 / 2^144

private theorem acceptance_eq : Pr{let w ← $ᵗ HashOutput}[w ∈ accepted] = ENNReal.ofReal codewordFraction := by
  rw [acceptance_rate]
  apply (ENNReal.toReal_eq_toReal_iff' (ENNReal.div_ne_top (by simp) (by norm_num)) ENNReal.ofReal_ne_top).mp
  norm_num [codewordFraction, ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_ofReal]

private noncomputable def eligible (h : Option Slice) : World.Domain → HashSpec.QueryCache → Bool
  | .inl _, _ => false
  | .inr x, c => decide (header x = h) && (c x).isNone

private noncomputable def acceptedReply : (x : World.Domain) → World.Range x → Bool
  | .inl _, _ => false
  | .inr _, w => by classical exact decide (w ∈ accepted)

/-- Observe fresh hash entries at one message header along a possibly randomized,
adaptive computation. The counters are capped and invisible to the caller. -/
noncomputable def observeHeader (h : Option Slice) (cap : Nat) :=
  BernoulliMoment.observe HashSpec.romImpl cap (eligible h) acceptedReply

private theorem header_trials (h : Option Slice) (cap : Nat) :
    BernoulliMoment.CountsTrials (observeHeader h cap) (fun s ↦ s.2.1) (fun s ↦ s.2.2) codewordFraction cap := by
  apply BernoulliMoment.counts_observe
  intro t c elig
  rcases t with n | x
  · cases elig
  · have cold := Option.isNone_iff_eq_none.mp (Bool.and_eq_true_iff.mp elig).2
    have step : (HashSpec.romImpl (.inr x)).run c =
        (fun w ↦ (w,c.cacheQuery x w)) <$> ($ᵗ HashOutput) := QueryImpl.withCaching_run_none _ cold
    rw [step]
    simpa only [acceptedReply,prEvent_norm, decide_eq_true_eq] using acceptance_eq

private noncomputable abbrev splitCost : ℝ := 1 / 2^40
private noncomputable abbrev linearPrice : ℝ := (2-codewordFraction+3/2*splitCost)*2^143
private noncomputable abbrev squarePrice : ℝ := 1+3/(2*splitCost)

private theorem price_le : BernoulliMoment.price codewordFraction linearPrice squarePrice ≤ 2^144 := by
  norm_num [BernoulliMoment.price, linearPrice, squarePrice, splitCost, codewordFraction]

/-- Adaptive stopping and allocation across headers preserve a linear charge:
the expected product of the two entry counts in the selection reserve is at
most one digest-space factor per fresh entry actually queried at this header. -/
theorem expected_header_product_le {α : Type} (h : Option Slice) (cap : Nat) (small : cap ≤ 2^143)
    (x : OracleComp World α) (c : HashSpec.QueryCache) :
    let run := (simulateQ (observeHeader h cap) x).run (c,0,0)
    (∑' z, Pr{let u ← run}[u = z] * ENNReal.ofReal
      ((z.2.2.2 : ℝ) * (z.2.2.1 + z.2.2.2 * (1-codewordFraction)/codewordFraction)/codewordFraction)) ≤
      2^144 * ∑' z, Pr{let u ← run}[u = z] * (z.2.2.1 : ℝ≥0∞) := by
  intro run
  have hp : 0 < codewordFraction := by norm_num [codewordFraction]
  have hp1 : codewordFraction < 1 := by norm_num [codewordFraction]
  have hk : 0 < splitCost := by norm_num [splitCost]
  have law := header_trials h cap
  have eq := BernoulliMoment.run_reserve _ _ _ _ linearPrice squarePrice cap hp hp1.le
    (by unfold linearPrice; positivity [show 0 < 2-codewordFraction by linarith])
    (by positivity) law x (c,0,0) rfl rfl
  refine le_trans (tsum_le_tsum (g := fun z ↦ Pr{let u ← run}[u = z] *
    ENNReal.ofReal (BernoulliMoment.reserve codewordFraction linearPrice squarePrice z.2.2.2 z.2.2.1)) ?_) ?_
  · intro z
    by_cases hz : z ∈ support run
    · have bounded := law.trials_le x (c,0,0) (by exact Nat.zero_le _) z hz
      have enough : (z.2.2.1 : ℝ) ≤ 2^143 := by exact_mod_cast bounded.trans small
      exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (reserve_le_real _ _ _ (z.2.2.2 : ℝ) _ hp hp1 hk
        (Nat.cast_nonneg _) enough)) _
    · simp only [prEvent_eq_zero_of_not_mem_support _ hz,zero_mul,le_refl]
  · rw [show run = _ from rfl,eq]
    exact mul_le_mul_left (le_trans (ENNReal.ofReal_le_ofReal price_le) (by norm_num)) _

end XmssSecurity.Bridge.PackedSelection
end
