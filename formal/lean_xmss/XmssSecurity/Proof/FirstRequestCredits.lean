module

public import XmssSecurity.Proof.SigningSelectionBound
import all XmssSecurity.Proof.FirstRequest
import all XmssSecurity.Proof.SelectionReserve
import all XmssSecurity.Proof.FirstRequestSum
import all XmssSecurity.Proof.LeafHeaderCost
import all XmssSecurity.Proof.AdaptiveDigest

/-!
# Total cache occupancy before the first signature at each leaf

Each leaf's history stops immediately before its first signing request or at
submission of the forgery. The sum of the expected occupancies in those
histories spends one common adversary budget.
-/

public section
namespace LeanXmss.DerivationTable
open HashSig HashSig.OverPermutation OracleComp OracleSpec Common Common.SufCma RandomizerSelection
open scoped ENNReal BigOperators

private noncomputable abbrev paid {α : Type} (v : Values) (k : LeafIndex)
    (x : OracleComp (World + (SigningRequest →ₒ Option Signature)) α) (c : HashSpec.QueryCache) :=
  avg ((simulateQ HashSpec.romImpl
    ((simulateQ (QueryImpl.ofLift World UntilRequest + respond v k) x).run)).run c)
    (fun z ↦ (acceptedCount v.parameter k z.2 : ℝ≥0∞))

private theorem paid_direct {α : Type} (v : Values) (j : LeafIndex) (t : World.Domain)
    (cont : World.Range t → OracleComp (World + (SigningRequest →ₒ Option Signature)) α) (c : HashSpec.QueryCache) :
    paid v j (.queryBind (.inl t) cont) c = avg ((HashSpec.romImpl t).run c) (fun z ↦ paid v j (cont z.1) z.2) := by
  change paid v j (liftM ((World + (SigningRequest →ₒ Option Signature)).query (.inl t)) >>= cont) c = _
  simp only [paid,simulateQ_bind,simulateQ_spec_query,QueryImpl.add_apply_inl]
  rw [show ((QueryImpl.ofLift World UntilRequest) t) = (liftM (liftM (World.query t) : OracleComp World _) : UntilRequest _) from rfl,
    run_lift_bind,simulateQ_bind,simulateQ_spec_query,StateT.run_bind,avg,tsum_prEvent_bind_mul]
  rfl

private theorem paid_sign {α : Type} (v : Values) (j : LeafIndex) (r : SigningRequest)
    (cont : Option Signature → OracleComp (World + (SigningRequest →ₒ Option Signature)) α) (c : HashSpec.QueryCache) :
    paid v j (.queryBind (.inr r) cont) c = if r.leafIndex = j then (acceptedCount v.parameter j c : ℝ≥0∞)
      else avg ((simulateQ HashSpec.romImpl (signer v r)).run c) (fun z ↦ paid v j (cont z.1) z.2) := by
  change paid v j (liftM ((World + (SigningRequest →ₒ Option Signature)).query (.inr r)) >>= cont) c = _
  simp only [paid,simulateQ_bind,simulateQ_spec_query,QueryImpl.add_apply_inr,respond]
  split
  · change avg ((simulateQ HashSpec.romImpl (pure (.error r.message) : OracleComp World (Except Message α))).run c) _ = _
    rw [simulateQ_pure,StateT.run_pure,avg,tsum_prEvent_pure_mul]
  · rw [run_lift_bind,simulateQ_bind,StateT.run_bind,avg,tsum_prEvent_bind_mul]
    rfl

private theorem sum_paid_le {α : Type} (v : Values)
    (x : OracleComp (World + (SigningRequest →ₒ Option Signature)) α) (q : Nat)
    (bound : QueryCostAtMost x advHashCalls q) (s : Finset LeafIndex) (c : HashSpec.QueryCache)
    (finite : FiniteCounts v.parameter c) :
    ∑ k ∈ s, paid v k x c ≤ credit v.parameter s c + rate*q := by
  induction x using OracleComp.inductionOn generalizing q s c with
  | pure val =>
    have one (k) : paid v k (pure val) c = acceptedCount v.parameter k c := by
      change avg ((simulateQ HashSpec.romImpl (pure (.ok val) : OracleComp World (Except Message α))).run c) _ = _
      rw [simulateQ_pure,StateT.run_pure,avg,tsum_prEvent_pure_mul]
    simp only [one]
    exact le_self_add
  | query_bind t cont ih =>
    obtain ⟨fee,tail⟩ := (isWeightBound_query_bind_iff ..).mp bound
    rcases t with t | r
    · let act := (HashSpec.romImpl t).run c
      have split (k : LeafIndex) := paid_direct v k t cont c
      change ∑ k ∈ s, paid v k (.queryBind (.inl t) cont) c ≤ _
      simp_rw [split]
      rw [← avg_sum]
      let rem := q - advHashCalls (Req := SigningRequest) (.inl t)
      calc
        _ ≤ avg act (fun z ↦ credit v.parameter s z.2 + rate*rem) := by
          apply tsum_le_tsum
          intro z
          by_cases hz : z ∈ support act
          · exact mul_le_mul_right (ih z.1 _ (tail z.1) s z.2 fun k ↦
              finite_run _ t c (finite k) z hz) _
          · change Pr{let u ← act}[u = z] * _ ≤ Pr{let u ← act}[u = z] * _
            rw [prEvent_eq_zero_of_not_mem_support _ hz,zero_mul,zero_mul]
        _ = avg act (fun z ↦ credit v.parameter s z.2) + rate*rem := by
          simp only [avg,mul_add,tsum_add,ENNReal.tsum_mul_right,tsum_prEvent_eq_one,one_mul]
        _ ≤ _ := by
          apply (add_le_add (direct_credit v.parameter s t c finite) le_rfl).trans_eq
          rw [add_assoc,← mul_add,← Nat.cast_add,Nat.add_sub_of_le fee]
    · let act := (simulateQ HashSpec.romImpl (signer v r)).run c
      let rest := s.erase r.leafIndex
      have same (k) (hk : k ∈ rest) : paid v k (.queryBind (.inr r) cont) c =
          avg act (fun z ↦ paid v k (cont z.1) z.2) := by
        rw [paid_sign,ite_eq_right (Finset.ne_of_mem_erase hk).symm]
      have other : ∑ k ∈ rest, paid v k (.queryBind (.inr r) cont) c ≤ credit v.parameter rest c + rate*q := by
        rw [Finset.sum_congr rfl same,← avg_sum]
        calc
          _ ≤ avg act (fun z ↦ credit v.parameter rest z.2 + rate*q) := by
            apply tsum_le_tsum
            intro z
            by_cases hz : z ∈ support act
            · exact mul_le_mul_right (ih z.1 q (tail z.1) rest z.2 fun k ↦
                finite_after _ _ _ (finite k) z hz) _
            · simp only [prEvent_eq_zero_of_not_mem_support _ hz,zero_mul,le_refl]
          _ = avg act (fun z ↦ credit v.parameter rest z.2) + rate*q := by
            simp only [avg,mul_add,tsum_add,ENNReal.tsum_mul_right,tsum_prEvent_eq_one,one_mul]
          _ ≤ _ := add_le_add (free_credit v.parameter rest (signer v r) c finite fun k hk ↦
            lift_header _ _ _ (sign_header_cost v k r (Finset.ne_of_mem_erase hk).symm)) le_rfl
      change ∑ k ∈ s, paid v k (.queryBind (.inr r) cont) c ≤ _
      by_cases member : r.leafIndex ∈ s
      · rw [← Finset.add_sum_erase _ _ member,paid_sign,ite_eq_left rfl]
        apply (add_le_add le_rfl other).trans_eq
        exact (add_assoc ..).symm.trans (congrArg (· + rate*q) (Finset.add_sum_erase s (fun k ↦ (acceptedCount v.parameter k c : ℝ≥0∞)) member))
      · simpa only [rest,Finset.erase_eq_of_notMem member] using other

/-- Random-oracle result and cache at the first request for this leaf or at submission. -/
noncomputable abbrev firstRequestHistory (v : Values) (k : LeafIndex) (a : HashAdversary) :=
  (simulateQ HashSpec.romImpl (firstRequest v k a)).run ∅

private theorem sum_accept_le (v : Values) (a : HashAdversary) (q : Nat)
    (direct : ∀ pk, QueryCostAtMost (a pk) advHashCalls q) :
    ∑ k, avg (firstRequestHistory v k a) (fun z ↦ (acceptedCount v.parameter k z.2 : ℝ≥0∞)) ≤ rate*q := by
  let kg := (liftM ((hashScheme v).keygen ()) : OracleComp World _)
  let act := (simulateQ HashSpec.romImpl kg).run ∅
  have finite : FiniteCounts v.parameter ∅ := fun _ ↦ by simp [acceptedAddresses]
  have one (k : LeafIndex) : avg (firstRequestHistory v k a) (fun z ↦ (acceptedCount v.parameter k z.2 : ℝ≥0∞)) =
      avg act (fun z ↦ paid v k (a z.1.1) z.2) := by
    simp only [firstRequestHistory,firstRequest,simulateQ_bind,StateT.run_bind,avg,tsum_prEvent_bind_mul]
    rfl
  simp_rw [one]
  rw [← avg_sum]
  calc
    _ ≤ avg act (fun z ↦ credit v.parameter Finset.univ z.2 + rate*q) := by
      apply tsum_le_tsum
      intro z
      by_cases hz : z ∈ support act
      · exact mul_le_mul_right (sum_paid_le v _ q (direct _) _ _ fun k ↦
          finite_after _ kg _ (finite k) z hz) _
      · simp only [prEvent_eq_zero_of_not_mem_support _ hz,zero_mul,le_refl]
    _ = avg act (fun z ↦ credit v.parameter Finset.univ z.2) + rate*q := by
      simp only [avg,mul_add,tsum_add,ENNReal.tsum_mul_right,tsum_prEvent_eq_one,one_mul]
    _ ≤ _ := by
      have free := free_credit v.parameter Finset.univ kg ∅ finite fun k _ ↦
        lift_header _ _ _ (keygen_header_cost v k)
      have zero : credit v.parameter Finset.univ ∅ = 0 := by simp [credit,acceptedCount,acceptedAddresses]
      rw [zero] at free
      exact (add_le_add free le_rfl).trans_eq (zero_add _)

/-- Sum the expected number of occupied message inputs over every stopped leaf
history. Occupancy is counted at submission for leaves never requested. -/
theorem first_request_occupancies_le (v : Values) (a : HashAdversary) (q : Nat)
    (direct : ∀ pk, QueryCostAtMost (a pk) advHashCalls q) :
    ∑ k, (∑' z, Pr{let u ← firstRequestHistory v k a}[u = z] *
      ((occupiedAddresses (leafHeader v.parameter k) z.2).ncard : ℝ≥0∞)) ≤ q := by
  have paid := sum_accept_le v a q direct
  have eq (k : LeafIndex) := expected_accepted_eq_occupied (leafHeader v.parameter k) q
    (firstRequest v k a) (firstRequest_cost v k a q direct)
  change ∑ k, (∑' z, Pr{let u ← firstRequestHistory v k a}[u = z] *
    ((acceptedAddresses (leafHeader v.parameter k) z.2).ncard : ℝ≥0∞)) ≤ rate*q at paid
  simp_rw [eq] at paid
  rw [← Finset.mul_sum] at paid
  have hp : ENNReal.ofReal codewordFraction * (ENNReal.ofReal codewordFraction)⁻¹ = 1 := by
    exact ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr (by norm_num [codewordFraction])).ne' ENNReal.ofReal_ne_top
  change ENNReal.ofReal codewordFraction * _ ≤ rate*q at paid
  have left (x : ℝ≥0∞) : (ENNReal.ofReal codewordFraction * x) * (ENNReal.ofReal codewordFraction)⁻¹ = x := by
    rw [mul_right_comm,hp,one_mul]
  have le := mul_le_mul_left paid ((ENNReal.ofReal codewordFraction)⁻¹)
  rw [show rate = ENNReal.ofReal codewordFraction from acceptance_eq,left,left] at le
  exact le

/-- For each leaf, run up to its first request, read its chosen message, and
start the signing search at a fresh uniform randomizer. The sum over leaves of
the probabilities of selecting a digest already partnered at the end of this
search is at most two digest units per direct hash call. -/
theorem first_request_selected_matches_le (v : Values) (a : HashAdversary) (q : Nat)
    (small : q ≤ 2^143) (direct : ∀ pk, QueryCostAtMost (a pk) advHashCalls q) :
    (∑ k, (∑' z, Pr{let u ← firstRequestHistory v k a}[u = z] *
      (match z.1 with
       | .error m => ∑ b, selectedMatchProbability v.parameter k m b z.2
       | .ok _ => 0))) / 2^144 ≤ (2*q : ℝ≥0∞)/2^144 := by
  apply ENNReal.div_le_div _ le_rfl
  refine le_trans (Finset.sum_le_sum (g := fun k ↦ 2 * avg (firstRequestHistory v k a)
    (fun z ↦ ((occupiedAddresses (leafHeader v.parameter k) z.2).ncard : ℝ≥0∞))) fun k _ ↦ ?_) ?_
  · let choose : Except Message Forgery → Message := fun z ↦ match z with | .error m => m | .ok f => f.message
    have bound := chosen_match_sum_le v.parameter k choose (firstRequest v k a) q small
      (firstRequest_cost v k a q direct)
    refine le_trans (tsum_le_tsum fun z ↦ mul_le_mul_right ?_ _) bound
    rcases z with ⟨result,cache⟩
    cases result with
    | error m => exact le_rfl
    | ok f => exact bot_le
  · rw [← Finset.mul_sum]
    exact mul_le_mul_right (first_request_occupancies_le v a q direct) _

end LeanXmss.DerivationTable
end
