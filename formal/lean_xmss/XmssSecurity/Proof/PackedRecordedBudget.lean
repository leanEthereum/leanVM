module

public import XmssSecurity.Proof.PackedJointBudget
import all XmssSecurity.Proof.PackedJointBudget
import all XmssSecurity.Proof.PackedQueryPrice
import all XmssSecurity.Proof.PackedDigest
import all XmssSecurity.Proof.PackedAdaptiveDigest
import all XmssSecurity.Proof.PackedFirstCredit
import all XmssSecurity.Proof.PackedProbeMean
import all XmssSecurity.Proof.PackedContactBound
import all XmssSecurity.Proof.PackedAllocation
import all XmssSecurity.Proof.PackedTranscriptRisk
import all XmssSecurity.Proof.PackedRecordedHit
import all XmssSecurity.Proof.PackedClient
import all XmssSecurity.Proof.PackedFirstMatch

/-! # Recorded collision and selection charges of direct hash queries -/

public section
namespace XmssSecurity.Bridge.PackedAccounting
open OracleComp OracleSpec Common Common.SufCma Seeded LeanXmss.ProgrammedChains LeanXmss.VerifierWitness PackedSelection
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

private def recordedWeight (x : HashInput) := if x.length = 122 then 2 else 1
private def recordedCalls : TranscriptCalls.Domain → Nat
  | .inl (.inr x) => recordedWeight x
  | _ => 0

private theorem raw_le (p root : PublicParameter) (honest : StructuralSite → HashInput)
    (log : PackedLog) (x : HashInput) : rawPrice p root honest log x ≤ recordedWeight x := by
  classical
  unfold recordedWeight
  split
  · exact (Nat.le_add_right ..).trans (raw_hidden_le p root honest log x)
  · exact raw_le_one_of_length p root honest log x ‹_›

private theorem recorded_spent {α : Type} (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (ctx : SigningContext) (honest : StructuralSite → HashInput)
    (x : OracleComp TranscriptCalls α) (n : Nat) (bound : QueryCostAtMost x recordedCalls n)
    (st : DisclosureState) (c : HashSpec.QueryCache) :
    directSpent p u ends high ctx (fun log y ↦ (rawPrice p ctx.root honest log y : ℝ≥0∞)/2^144)
      x st c ≤ (n:ℝ≥0∞)/2^144 := by
  induction x using OracleComp.inductionOn generalizing n st c with
  | pure v => exact bot_le
  | query_bind t k ih =>
    obtain ⟨room,tail⟩ := (isWeightBound_query_bind_iff ..).mp bound
    change directSpent _ _ _ _ _ _ (.queryBind t k) st c ≤ _
    rcases t with (coin | y) | r
    · rw [directSpent]
      exact mean_le_const _ _ _ (fun z => ih z.1 n (tail z.1) st z.2)
    · rw [directSpent]
      split
      · exact bot_le
      · apply (add_le_add le_rfl (mean_le_const (backed (hashAction p u ends high y) c) _ _ (fun z => ih z.1 _ (tail z.1) st z.2))).trans
        apply debit
        have raw := raw_le p ctx.root honest (entries st) y
        change recordedWeight y ≤ n at room
        change _ + (n - recordedWeight y) ≤ n
        omega
    · rw [directSpent]
      exact mean_le_const _ _ _ (fun z => ih z.1.1 n (tail z.1.1) _ z.2)

/-- The adversary pays at most two recorded charges per direct query. Its signing
requests and private coins have zero weight. -/
private theorem recorded_adversary (a : Adversary1) (pk : PublicKey) (q : Nat) (bound : OwnBound1 a q) :
    QueryCostAtMost ((toModelAdversary a).main pk) recordedCalls (2*q) := by
  apply ((direct_cost a pk q bound).mul_weight 2).mono_weight
  rintro ((coin|input)|request)
  · exact le_rfl
  · change recordedWeight input ≤ 2
    unfold recordedWeight
    split <;> decide
  · exact le_rfl

end XmssSecurity.Bridge.PackedAccounting
end
