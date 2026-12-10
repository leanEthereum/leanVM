module

public import XmssSecurity.Proof.PackedProbeMean
import all XmssSecurity.Proof.PackedProbeMean
import XmssSecurity.Proof.PackedVerifierCost
import all XmssSecurity.Proof.PackedQueryPrice
import all XmssSecurity.Proof.PackedTranscriptRisk
import all XmssSecurity.Proof.PackedAllocation
import all XmssSecurity.Proof.PackedOccupancy
import all XmssSecurity.Proof.DisclosureGame
import all XmssSecurity.Proof.SigningDisclosure
import all XmssSecurity.Proof.DisclosureContact
import all XmssSecurity.Proof.HiddenProbes
import all XmssSecurity.Proof.FirstChainContact
import all XmssSecurity.Proof.VisibleChains
import all XmssSecurity.Proof.PackedReplay

/-! # A joint budget for direct queries throughout the packed game -/

public section
namespace XmssSecurity.Bridge.PackedAccounting
open HashSig HashSig.OverPermutation OracleSpec OracleComp Common Common.SufCma LeanXmss.ProgrammedChains LeanXmss.VerifierWitness PackedSelection
open scoped ENNReal BigOperators
set_option backward.isDefEq.respectTransparency false

def jointCalls : TranscriptCalls.Domain → Nat
  | .inl (.inr x) => LeanXmss.Verification.packedQueryWeight x
  | _ => 0

private theorem probe_map {α β : Type} (u : Position → Digest) (x : OracleComp DisclosureSpec α)
    (f : α → β) (c : HashSpec.QueryCache) (pay : β → HashSpec.QueryCache → ℝ≥0∞) :
    probeEval u (f <$> x) c pay = probeEval u x c (fun v d ↦ pay (f v) d) := by
  rw [← bind_pure_comp,probe_bind]
  rfl

private theorem debit {a b n : Nat} (h : a+b ≤ n) :
    (a:ℝ≥0∞)/2^144 + (b:ℝ≥0∞)/2^144 ≤ (n:ℝ≥0∞)/2^144 := by
  rw [← ENNReal.add_div,← Nat.cast_add]
  exact ENNReal.div_le_div (Nat.cast_le.mpr h) le_rfl

attribute [local irreducible] disclosureSign rawPrice

private theorem joint_spent {α : Type} (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (ctx : SigningContext) (honest : StructuralSite → HashInput)
    (x : OracleComp TranscriptCalls α) (n : Nat) (bound : QueryCostAtMost x jointCalls n)
    (st : DisclosureState) (c : HashSpec.QueryCache) :
    directSpent p u ends high ctx (fun log y ↦ (rawPrice p ctx.root honest log y : ℝ≥0∞)/2^144) x st c +
      remaining p u ends high ctx x st c ≤ (n:ℝ≥0∞)/2^144 := by
  induction x using OracleComp.inductionOn generalizing n st c with
  | pure a =>
    change (0:ℝ≥0∞)+0 ≤ _
    simp
  | query_bind t k ih =>
    obtain ⟨room,tail⟩ := (isWeightBound_query_bind_iff ..).mp bound
    change directSpent _ _ _ _ _ _ (.queryBind t k) st c + remaining p u ends high ctx (liftM (TranscriptCalls.query t) >>= k) st c ≤ _
    unfold remaining
    rw [simulateQ_query_bind,StateT.run_bind,probe_bind]
    rcases t with (coin | y) | r
    · rw [directSpent]
      change _ + probeEval u ((fun v ↦ (v,st)) <$> (liftM (DisclosureSpec.query (.inl (.inl coin))))) c _ ≤ _
      erw [probe_map]
      exact mean_pair _ _ _ _ (fun z ↦ ih z.1 n (tail z.1) st z.2)
    · rw [directSpent]
      change _ + probeEval u ((fun v ↦ (v,st)) <$> maskedHash p ends high st.depths y) c _ ≤ _
      erw [probe_map]
      let action := maskedHash p ends high st.depths y
      have step : QueryCostAtMost action disclosureCost (chainFee p y) := by
        cases dec : decodeProbe p y with
        | some pair => simpa [chainFee,dec,action] using maskedHash_cost p ends high st.depths y
        | none =>
          unfold action maskedHash physicalProbe
          simp only [dec,simulateQ_pure,pure_bind]
          simpa only [chainFee,dec,Option.isSome_none,Bool.false_eq_true,ite_false] using
            backingHash_zero (LeanXmss.Verification.oracleHashWithHash y)
      let price := rawPrice p ctx.root honest (entries st) y
      let left := n - LeanXmss.Verification.packedQueryWeight y
      have cap : price + chainFee p y + left ≤ n := by
        have all := raw_hidden_le_weight p ctx.root honest (entries st) y
        change LeanXmss.Verification.packedQueryWeight y ≤ n at room
        dsimp [price,left]; omega
      have budgets (v : HashOutput) := ih v left (tail v) st
      let next := fun v d ↦ remaining p u ends high ctx (k v) st d
      apply (add_le_add le_rfl (probe_step_bound u action _ step c next)).trans
      split
      · rw [zero_add]
        have cheap (z : HashOutput × HashSpec.QueryCache) : next z.1 z.2 ≤ (left:ℝ≥0∞)/2^144 :=
          le_add_self.trans (budgets z.1 z.2)
        exact (add_le_add le_rfl (mean_le_const _ _ _ cheap)).trans (debit (by omega))
      · rename_i safe
        rw [show simulateQ (atTable u) action = hashAction p u ends high y from mask_safe _ _ _ _ _ _ (Bool.eq_false_iff.mpr safe)]
        rw [add_add_add_comm]
        apply (add_le_add le_rfl (mean_pair (backed (hashAction p u ends high y) c) _ _ _ (fun z ↦ budgets z.1 z.2))).trans
        rw [← ENNReal.add_div,← Nat.cast_add]
        exact debit cap
    · rw [directSpent]
      change _ + probeEval u ((fun z : Option Signature × Depths ↦ (z.1,DisclosureState.mk z.2 (st.log ++ [⟨r,z.1⟩]))) <$> disclosureSign p ctx.root ends r.leafIndex r.message (ctx.bases r.leafIndex r.message) signingAttemptLimit 0 (ctx.path r.leafIndex) st.depths) c _ ≤ _
      erw [probe_map]
      apply (add_le_add le_rfl (probe_step_bound u _ 0 (disclosureSign_zero ..) c _)).trans
      rw [Nat.cast_zero,ENNReal.zero_div,zero_add]
      exact mean_pair _ _ _ _ (fun z ↦ ih z.1.1 n (tail z.1.1) _ z.2)


end XmssSecurity.Bridge.PackedAccounting
end
