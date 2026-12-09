module

public import XmssSecurity.Proof.FirstRequest
import all XmssSecurity.Proof.AdaptiveDigest
import all XmssSecurity.Proof.FirstRequest
import all XmssSecurity.Proof.LeafHeaderCost

/-!
# Accepted cache entries at first signing requests

At the first request for each leaf, count its already cached accepted message
inputs. Subsequent requests at that leaf add zero. Each direct hash query has
at most one message header, even when the caller chooses its next leaf after
observing the oracle.
-/

public section
namespace LeanXmss.DerivationTable
open HashSig HashSig.OverPermutation OracleComp OracleSpec Common Common.SufCma RandomizerSelection
open scoped ENNReal BigOperators

private noncomputable abbrev avg {α : Type} (x : ProbComp α) (value : α → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' z, Pr{let u ← x}[u = z] * value z

private noncomputable abbrev acceptedCount (p : PublicParameter) (k : LeafIndex) (c : HashSpec.QueryCache) :=
  (acceptedAddresses (leafHeader p k) c).ncard

private noncomputable def credit (p : PublicParameter) (leaves : Finset LeafIndex) (c : HashSpec.QueryCache) : ℝ≥0∞ :=
  ∑ k ∈ leaves, (acceptedCount p k c : ℝ≥0∞)

private abbrev FiniteCounts (p : PublicParameter) (c : HashSpec.QueryCache) :=
  ∀ k, (acceptedAddresses (leafHeader p k) c).Finite

private noncomputable abbrev rate : ℝ≥0∞ := Pr{let w ← $ᵗ HashOutput}[w ∈ accepted]

private theorem avg_sum {α : Type} (x : ProbComp α) (s : Finset LeafIndex) (value : LeafIndex → α → ℝ≥0∞) :
    avg x (fun z ↦ ∑ k ∈ s, value k z) = ∑ k ∈ s, avg x (value k) := by
  induction s using Finset.induction_on with
  | empty => simp [avg]
  | insert k s outside ih =>
    simp only [Finset.sum_insert outside]
    simpa only [avg, mul_add, tsum_add] using congrArg (avg x (value k) + ·) ih

private theorem avg_add (x : ProbComp ℕ) (t : ℕ) :
    avg ((fun v ↦ t+v) <$> x) (Nat.cast : ℕ → ℝ≥0∞) = t + avg x Nat.cast := by
  rw [avg,tsum_prEvent_map_mul]
  simp only [Nat.cast_add,mul_add,tsum_add,ENNReal.tsum_mul_right,tsum_prEvent_eq_one,one_mul]

private theorem header_unique (p : PublicParameter) {k j : LeafIndex} (eq : leafHeader p k = leafHeader p j) : k = j := by
  have here := (header_thInput p (hashDomainFields (.message k)) []).trans eq
  exact HashDomain.message.inj (domain_of_header p j _ _ here)

private theorem fee_sum (p : PublicParameter) (s : Finset LeafIndex) (t : World.Domain) :
    ∑ k ∈ s, headerCost (leafHeader p k) t ≤ advHashCalls (Req := SigningRequest) (.inl t) := by
  classical
  cases t with
  | inl n => simp [headerCost,advHashCalls]
  | inr x =>
    by_cases has : ∃ k ∈ s, header x = leafHeader p k
    · obtain ⟨k,hk,eq⟩ := has
      rw [Finset.sum_eq_single k]
      · simp [headerCost,advHashCalls,eq]
      · intro j _ ne
        exact ite_eq_right (fun other ↦ ne (header_unique p (other.symm.trans eq)))
      · simp [hk]
    · simp only [headerCost]
      rw [Finset.sum_eq_zero (fun k hk ↦ ite_eq_right (fun eq ↦ has ⟨k,hk,eq⟩))]
      exact Nat.zero_le _

private theorem direct_credit (p : PublicParameter) (s : Finset LeafIndex) (t : World.Domain)
    (c : HashSpec.QueryCache) (finite : FiniteCounts p c) :
    avg ((HashSpec.romImpl t).run c) (fun z ↦ credit p s z.2) ≤
      credit p s c + rate * (advHashCalls (Req := SigningRequest) (.inl t) : ℕ) := by
  unfold credit
  rw [avg_sum]
  calc
    _ ≤ ∑ k ∈ s, ((acceptedCount p k c : ℝ≥0∞) + rate * headerCost (leafHeader p k) t) :=
      Finset.sum_le_sum fun k _ ↦ count_step (leafHeader p k) t c (finite k)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum]
      apply add_le_add le_rfl
      apply mul_le_mul_right
      exact_mod_cast fee_sum p s t

private theorem free_credit {α : Type} (p : PublicParameter) (s : Finset LeafIndex)
    (act : OracleComp World α) (c : HashSpec.QueryCache) (finite : FiniteCounts p c)
    (zero : ∀ k ∈ s, QueryCostAtMost act (headerCost (leafHeader p k)) 0) :
    avg ((simulateQ HashSpec.romImpl act).run c) (fun z ↦ credit p s z.2) ≤ credit p s c := by
  unfold credit
  rw [avg_sum]
  apply Finset.sum_le_sum
  intro k hk
  simpa only [Nat.cast_zero,mul_zero,add_zero] using
    expected_accepted_le (leafHeader p k) act 0 (zero k hk) c (finite k)

private noncomputable abbrev signer (v : Values) (r : SigningRequest) : OracleComp World (Option Signature) :=
  liftM ((hashScheme v).sign () r)

/-- Follow the actual adversary, backing cache and signing responses. On the
first request at each remaining leaf, record the accepted entries already
present before the signer starts its randomizer search. -/
noncomputable def firstRequestTotal {α : Type} (v : Values) :
    OracleComp (World + (SigningRequest →ₒ Option Signature)) α → Finset LeafIndex → HashSpec.QueryCache → ProbComp ℕ
  | .pure _, _, _ => pure 0
  | .queryBind (.inl t) k, leaves, c => do
    let z ← (HashSpec.romImpl t).run c
    firstRequestTotal v (k z.1) leaves z.2
  | .queryBind (.inr r) k, leaves, c => do
    let z ← (simulateQ HashSpec.romImpl (signer v r)).run c
    let later ← firstRequestTotal v (k z.1) (leaves.erase r.leafIndex) z.2
    return (if r.leafIndex ∈ leaves then acceptedCount v.parameter r.leafIndex c else 0) + later

private theorem total_le {α : Type} (v : Values) (x : OracleComp (World + (SigningRequest →ₒ Option Signature)) α)
    (q : Nat) (budget : QueryCostAtMost x advHashCalls q) (s : Finset LeafIndex) (c : HashSpec.QueryCache)
    (finite : FiniteCounts v.parameter c) :
    avg (firstRequestTotal v x s c) Nat.cast ≤ credit v.parameter s c + rate*q := by
  induction x using OracleComp.inductionOn generalizing q s c with
  | pure _ =>
    change avg (pure (0:Nat)) Nat.cast ≤ _
    rw [avg,tsum_prEvent_pure_mul,Nat.cast_zero]
    exact bot_le
  | query_bind t k ih =>
    obtain ⟨fee,tail⟩ := (isWeightBound_query_bind_iff ..).mp budget
    cases t with
    | inl t =>
      change avg (_ >>= _) _ ≤ _
      rw [avg,tsum_prEvent_bind_mul]
      let amt := advHashCalls (Req := SigningRequest) (.inl t)
      calc
        _ ≤ ∑' z, Pr{let u ← (HashSpec.romImpl t).run c}[u = z] *
            (credit v.parameter s z.2 + rate * (q-amt : Nat)) := by
          apply tsum_le_tsum
          intro z
          by_cases mem : z ∈ support ((HashSpec.romImpl t).run c)
          · exact mul_le_mul_right (ih z.1 _ (tail z.1) s z.2
              (fun k ↦ finite_run (leafHeader v.parameter k) t c (finite k) z mem)) _
          · simp only [prEvent_eq_zero_of_not_mem_support _ mem,zero_mul,le_refl]
        _ = avg ((HashSpec.romImpl t).run c) (fun z ↦ credit v.parameter s z.2) + rate*(q-amt : Nat) := by
          simp only [avg,mul_add,tsum_add,ENNReal.tsum_mul_right,tsum_prEvent_eq_one,one_mul]
        _ ≤ _ := by
          apply (add_le_add (direct_credit v.parameter s t c finite) le_rfl).trans_eq
          rw [add_assoc,← mul_add,← Nat.cast_add]
          exact congrArg (fun n : Nat ↦ credit v.parameter s c + rate*n) (Nat.add_sub_of_le fee)
    | inr r =>
      let remaining := s.erase r.leafIndex
      let stored := if r.leafIndex ∈ s then acceptedCount v.parameter r.leafIndex c else 0
      let act := (simulateQ HashSpec.romImpl (signer v r)).run c
      change avg (act >>= fun z ↦ firstRequestTotal v (k z.1) remaining z.2 >>= fun n ↦ pure (stored+n)) _ ≤ _
      simp_rw [bind_pure_comp]
      rw [avg,tsum_prEvent_bind_mul]
      calc
        _ ≤ ∑' z, Pr{let u ← act}[u = z] * (stored + (credit v.parameter remaining z.2 + rate*q) : ℝ≥0∞) := by
          apply tsum_le_tsum
          intro z
          by_cases mem : z ∈ support act
          · apply mul_le_mul_right
            change avg (_ <$> _) _ ≤ _
            rw [avg_add]
            exact add_le_add le_rfl (ih z.1 q (tail z.1) remaining z.2
              (fun k ↦ finite_after (leafHeader v.parameter k) _ c (finite k) z mem))
          · simp only [prEvent_eq_zero_of_not_mem_support _ mem,zero_mul,le_refl]
        _ = (stored + avg act (fun z ↦ credit v.parameter remaining z.2)) + rate*q := by
          simp only [avg,← add_assoc,mul_add,tsum_add,ENNReal.tsum_mul_right,tsum_prEvent_eq_one,one_mul]
        _ ≤ _ := by
          apply add_le_add _ le_rfl
          have free := free_credit v.parameter remaining (signer v r) c finite fun j hj ↦
            lift_header _ _ _ (sign_header_cost v j r (Finset.ne_of_mem_erase hj).symm)
          apply (add_le_add le_rfl free).trans_eq
          by_cases hk : r.leafIndex ∈ s
          · simpa only [stored,hk,ite_true,credit,remaining] using
              (Finset.add_sum_erase s (fun k ↦ (acceptedCount v.parameter k c : ℝ≥0∞)) hk)
          · simp [stored,hk,remaining]

/-- Sum first-request cache counts over every leaf visited by the caller,
including public-key generation and all signatures at intervening leaves.
Only the caller's single direct-query budget enters the expectation. -/
theorem expected_total_first_request_le (v : Values) (a : HashAdversary) (q : Nat)
    (direct : ∀ pk, QueryCostAtMost (a pk) advHashCalls q) :
    let tally : ProbComp Nat := do
      let z ← (simulateQ HashSpec.romImpl (liftM ((hashScheme v).keygen ()) : OracleComp World _)).run ∅
      firstRequestTotal v (a z.1.1) Finset.univ z.2
    (∑' n, Pr{let u ← tally}[u = n] * (n : ℝ≥0∞)) ≤ Pr{let w ← $ᵗ HashOutput}[w ∈ accepted] * q := by
  intro tally
  let act := (liftM ((hashScheme v).keygen ()) : OracleComp World _)
  have finite : FiniteCounts v.parameter ∅ := fun _ ↦ by simp [acceptedAddresses]
  change avg ((simulateQ HashSpec.romImpl act).run ∅ >>= fun z ↦ firstRequestTotal v (a z.1.1) Finset.univ z.2) Nat.cast ≤ _
  rw [avg,tsum_prEvent_bind_mul]
  calc
    _ ≤ ∑' z, Pr{let u ← (simulateQ HashSpec.romImpl act).run ∅}[u = z] *
        (credit v.parameter Finset.univ z.2 + rate*q) := by
      apply tsum_le_tsum
      intro z
      by_cases mem : z ∈ support ((simulateQ HashSpec.romImpl act).run ∅)
      · exact mul_le_mul_right (total_le v _ q (direct _) _ _ fun k ↦
          finite_after (leafHeader v.parameter k) act _ (finite k) z mem) _
      · simp only [prEvent_eq_zero_of_not_mem_support _ mem,zero_mul,le_refl]
    _ = avg ((simulateQ HashSpec.romImpl act).run ∅) (fun z ↦ credit v.parameter Finset.univ z.2) + rate*q := by
      simp only [avg,mul_add,tsum_add,ENNReal.tsum_mul_right,tsum_prEvent_eq_one,one_mul]
    _ ≤ _ := by
      have free := free_credit v.parameter Finset.univ act ∅ finite fun k _ ↦
        lift_header _ _ _ (keygen_header_cost v k)
      have zero : credit v.parameter Finset.univ ∅ = 0 := by simp [credit,acceptedCount,acceptedAddresses]
      rw [zero] at free
      exact (add_le_add free le_rfl).trans_eq (zero_add _)

end LeanXmss.DerivationTable
end
