module

public import XmssSecurity.Proof.PackedOccupancy
import all XmssSecurity.Proof.PackedVerifierCost
import all XmssSecurity.Proof.PackedDigest
import Common.XmssCost
import all XmssSecurity.Proof.PackedOccupancy
import all XmssSecurity.Proof.PackedTranscriptRisk
import all XmssSecurity.Proof.PackedAllocation
import all XmssSecurity.Proof.PackedFirstCredit
import all XmssSecurity.Proof.PackedRecordedHit
import all XmssSecurity.Proof.DisclosureGame

/-! # Joint query charges for the packed layout -/

public section
namespace XmssSecurity.Bridge.PackedAccounting
open OracleSpec OracleComp Common Common.SufCma LeanXmss.ProgrammedChains LeanXmss.VerifierWitness PackedSelection
open scoped ENNReal BigOperators
set_option backward.isDefEq.respectTransparency false

private theorem sum_before_price (p root : PublicParameter) (log : PackedLog) (x : HashInput) :
    (∑ k, beforePrice p root k log x) = ((∑ k ∈ Finset.univ.filter (fun k ↦ k ∉ log.map (fun z ↦ z.1.leafIndex)),
      headerCost (leafHeader p root k) (.inr x) : Nat) : ℝ≥0∞) := by
  classical
  simp only [Nat.cast_sum,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro k _
  by_cases known : k ∈ log.map (fun z ↦ z.1.leafIndex) <;> simp [beforePrice,known]

private noncomputable def rawPrice (p root : PublicParameter) (honest : StructuralSite → HashInput) (log : PackedLog) (x : HashInput) :=
  recordedFee p root honest log (.inr x) + 2 * (∑ k ∈ Finset.univ.filter (fun k ↦ k ∉ log.map (fun z ↦ z.1.leafIndex)),
    headerCost (leafHeader p root k) (.inr x))

private theorem raw_hidden_le (p root : PublicParameter) (honest : StructuralSite → HashInput) (log : PackedLog) (x : HashInput) :
    rawPrice p root honest log x + chainFee p x ≤ 2 := by
  classical
  let s := Finset.univ.filter fun k => k ∉ log.map (fun z ↦ z.1.leafIndex)
  by_cases prior : ∃ k ∈ s, header x = leafHeader p root k
  · obtain ⟨k,mem,head⟩ := prior
    have known := (Finset.mem_filter.mp mem).2
    have recZero : recordedFee p root honest log (.inr x) = 0 := by
      rw [recordedFee]
      apply ite_eq_right
      rintro (⟨site,atSite,_⟩ | ⟨req,sig,old,eq,_⟩)
      · rw [header_none_of_site atSite] at head
        cases head
      · have leaf : req.leafIndex = k := by simpa [leafHeader] using eq.symm.trans head
        exact known (List.mem_map.mpr ⟨⟨req,some sig⟩,old,leaf⟩)
    have noProbe : chainFee p x = 0 := by
      unfold chainFee
      cases eq : decodeProbe p x with
      | none => rfl
      | some pair =>
        obtain ⟨a,v⟩ := pair
        obtain rfl := (decodeProbe_eq_some ..).mp eq
        rw [header_none_of_site (chain_atSite p a.1 a.2.1 a.2.2 v)] at head
        cases head
    have room := fee_sum p root s (.inr x)
    rw [show messageCalls p root (.inl (.inr x)) = 1 from ite_eq_left ⟨k,head⟩] at room
    change recordedFee p root honest log (.inr x) + 2 * (∑ k ∈ s, _) + _ ≤ 2
    omega
  · have zero : (∑ k ∈ s, headerCost (leafHeader p root k) (.inr x)) = 0 :=
      Finset.sum_eq_zero fun k hk => ite_eq_right (fun eq => prior ⟨k,hk,eq⟩)
    have recOne : recordedFee p root honest log (.inr x) ≤ 1 := by rw [recordedFee]; split <;> decide
    have hiddenOne := chainFee_le p x
    change recordedFee p root honest log (.inr x) + 2 * (∑ k ∈ s, _) + _ ≤ 2
    omega

/-- Outside the packed message width a call can pay only the recorded collision fee. -/
private theorem raw_le_one_of_length (p root : PublicParameter) (honest : StructuralSite → HashInput)
    (log : PackedLog) (x : HashInput) (width : x.length ≠ 122) :
    rawPrice p root honest log x ≤ 1 := by
  classical
  have outside : ¬ ∃ v, pack v = x := by
    rintro ⟨⟨⟨p',root',k⟩,m,r⟩,rfl⟩
    apply width
    rw [pack, ← message_input]
    exact Common.XmssCost.Verification.digestInput_length ..
  have ordinary : header x = none := by simp [header, Function.partialInv, outside]
  have zero : (∑ k ∈ Finset.univ.filter (fun k ↦ k ∉ log.map (fun z ↦ z.1.leafIndex)),
      headerCost (leafHeader p root k) (.inr x)) = 0 :=
    Finset.sum_eq_zero fun k _ => ite_eq_right (by simp [ordinary, leafHeader])
  simp only [rawPrice, zero, Nat.mul_zero, Nat.add_zero]
  rw [recordedFee]
  split <;> decide

private theorem raw_hidden_le_weight (p root : PublicParameter) (honest : StructuralSite → HashInput)
    (log : PackedLog) (x : HashInput) :
    rawPrice p root honest log x + chainFee p x ≤ LeanXmss.Verification.packedQueryWeight x := by
  classical
  unfold LeanXmss.Verification.packedQueryWeight
  split
  · exact raw_hidden_le ..
  · rename_i width
    have noProbe : chainFee p x = 0 := by
      apply LeanXmss.Verification.ordinary
      rintro a v rfl
      apply width
      left
      simp [chainInput, Common.XmssCost.hashDomainInput_length, HashSig.littleEndianBytes]
    rw [noProbe, Nat.add_zero]
    exact raw_le_one_of_length p root honest log x (fun h => width (Or.inr h))

private theorem raw_eq (p root : PublicParameter) (honest : StructuralSite → HashInput) (log : PackedLog) (x : HashInput) :
    (rawPrice p root honest log x : ℝ≥0∞)/2^144 = recordedPrice p root honest log x + (2/2^144) * ∑ k, beforePrice p root k log x := by
  rw [rawPrice,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,ENNReal.add_div,sum_before_price]
  unfold recordedPrice
  congr 1
  simp only [div_eq_mul_inv]
  ac_rfl

private theorem combine_mean {β : Type} (step : ProbComp β) (f : β → ℝ≥0∞) (g : LeafIndex → β → ℝ≥0∞)
    (w : ℝ≥0∞) : mean step (fun z ↦ f z + w * ∑ k, g k z) =
      mean step f + w * ∑ k, mean step (g k) := by
  simp only [Finset.mul_sum]
  rw [mean_add_sum]
  apply congrArg (mean step f + ·)
  apply Finset.sum_congr rfl
  intro k _
  unfold mean
  rw [← ENNReal.tsum_mul_left]
  exact tsum_congr fun z ↦ mul_left_comm _ w (g k z)

private theorem direct_combine {α : Type} (p root : PublicParameter) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (ctx : SigningContext) (honest : StructuralSite → HashInput)
    (x : OracleComp TranscriptCalls α) (st : DisclosureState) (c : HashSpec.QueryCache) :
    let spent := fun price ↦ directSpent p u ends high ctx price x st c
    spent (fun log y ↦ (rawPrice p root honest log y : ℝ≥0∞)/2^144) =
      spent (recordedPrice p root honest) + (2/2^144) * ∑ k, spent (beforePrice p root k) := by
  dsimp only
  induction x using OracleComp.inductionOn generalizing st c with
  | pure a =>
    change directSpent _ _ _ _ _ _ (.pure a) _ _ = directSpent _ _ _ _ _ _ (.pure a) _ _ + _ * ∑ k, directSpent _ _ _ _ _ (beforePrice p root k) (.pure a) _ _
    simp only [directSpent,Finset.sum_const_zero,mul_zero,add_zero]
  | query_bind t f ih =>
    change directSpent _ _ _ _ _ _ (.queryBind t f) _ _ = directSpent _ _ _ _ _ _ (.queryBind t f) _ _ +
      _ * ∑ k, directSpent _ _ _ _ _ (beforePrice p root k) (.queryBind t f) _ _
    rcases t with (coin | y) | r
    · simp only [directSpent]
      simp_rw [ih]
      exact combine_mean ..
    · simp only [directSpent]
      split
      · simp
      · rw [raw_eq]
        simp_rw [ih]
        rw [combine_mean,Finset.sum_add_distrib,mul_add]
        exact add_add_add_comm _ _ _ _
    · simp only [directSpent]
      simp_rw [ih]
      exact combine_mean ..

end XmssSecurity.Bridge.PackedAccounting
end
