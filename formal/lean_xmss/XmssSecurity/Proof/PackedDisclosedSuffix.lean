module

public import XmssSecurity.Proof.DisclosureGame
import all XmssSecurity.Proof.DisclosureGame
import all XmssSecurity.Proof.VisibleChains
import Common.AdvBudget
import Common.CostCombinators

/-! # Blind probes in the verifier's disclosed chain suffixes -/

public section
namespace LeanXmss.Verification
open HashSig HashSig.OverPermutation Common ProgrammedChains VerifierWitness OracleComp OracleSpec

private theorem exposed_cost (p : PublicParameter) (ends : Ends) (high : Position → BitVec 112)
    (depth : Depths) (a : Position) (v : Digest) (openAt : depth a.1 a.2.1 ≤ a.2.2.val) :
    QueryCostAtMost (maskedHash p ends high depth (chainInput p a.1 a.2.1 a.2.2 v)) disclosureCost 0 := by
  unfold maskedHash
  apply QueryCostAtMost.bind (a := 0) (b := 0)
  · apply isWeightBound_simulateQ _ probeCost disclosureCost _ _
    · exact fun t => isWeightBound_query (spec := DisclosureSpec) disclosureCost (.inr t)
    · simp only [physicalProbe, (decodeProbe_eq_some p _ a v).2 rfl, ite_eq_left openAt]
      apply (cost_step ..).2
      refine ⟨le_rfl, fun _ => ?_⟩
      split
      · split
        · exact (cost_step ..).2 ⟨le_rfl, fun _ => isWeightBound_pure ..⟩
        · exact isWeightBound_pure ..
      · exact isWeightBound_pure ..
  · exact backingHash_zero

private theorem walk_disclosed_cost (p : PublicParameter) (ends : Ends) (high : Position → BitVec 112)
    (depth : Depths) (k : LeafIndex) (i : ChainIndex) (start n : Nat) (v : Digest)
    (openAt : (depth k i).val ≤ start) :
    QueryCostAtMost (simulateQ (maskedHash p ends high depth)
      (chainWalkWithHash (m := OracleComp HashSpec) p k i start n v)) disclosureCost 0 := by
  induction n with
  | zero => rw [chainWalkWithHash, walkChain, simulateQ_pure]; trivial
  | succ n ih =>
    unfold chainWalkWithHash at ih ⊢
    rw [walkChain, simulateQ_bind]
    apply ih.bind (b := 0)
    intro value
    split
    · rename_i step
      rw [tweakableHashWithHash, thWithHash, simulateQ_bind]
      apply QueryCostAtMost.bind (a := 0) (b := 0)
      · change QueryCostAtMost (simulateQ _ (liftM (HashSpec.query _))) _ _
        rw [simulateQ_spec_query]
        exact exposed_cost p ends high depth (k,i,⟨start+n,step⟩) value (by change (depth k i).val ≤ start+n; omega)
      · intro _
        rw [simulateQ_pure]; trivial
    · rw [simulateQ_pure]; trivial

/-- Once a leaf's disclosed depths are at or below the decoded digits, checking
all 72 proposed openings makes zero blind probes, for arbitrary opening values. -/
theorem disclosed_suffixes_cost (p : PublicParameter) (ends : Ends) (high : Position → BitVec 112)
    (depth : Depths) (k : LeafIndex) (w : Encoding) (vs : ChainIndex → Digest)
    (openAt : ∀ i, depth k i ≤ w i) :
    QueryCostAtMost (simulateQ (maskedHash p ends high depth)
      (sequenceFin (fun i => recoverChainWithHash (m := OracleComp HashSpec) p k i (w i) (vs i))))
      disclosureCost 0 := by
  rw [LeanXmss.simulateQ_sequenceFin]
  exact (sequenceFin_cost 0 _ (fun i => walk_disclosed_cost p ends high depth k i
    (w i).val _ (vs i) (openAt i))).mono (by simp)

end LeanXmss.Verification
end
