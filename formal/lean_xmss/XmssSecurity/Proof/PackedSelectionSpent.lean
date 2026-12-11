module

public import XmssSecurity.Proof.PackedOccupancy
import all XmssSecurity.Proof.PackedOccupancy
import all XmssSecurity.Proof.PackedAllocation
import all XmssSecurity.Proof.PackedFirstMatch
import all XmssSecurity.Proof.PackedContactBound
import all XmssSecurity.Proof.PackedReplay

/-! # Selection probabilities paid by direct queries before signing -/

public section
namespace XmssSecurity.Bridge.PackedAccounting
open OracleComp OracleSpec Seeded Common LeanXmss.ProgrammedChains LeanXmss.VerifierWitness PackedSelection
open scoped ENNReal BigOperators
set_option backward.isDefEq.respectTransparency false

/-- For each leaf, averaging over the actual base table bounds its first signing
charge by twice the expected number of earlier queries at that leaf's message header,
in units of the reciprocal digest space. -/
theorem pending_le_spent {α : Type} (fallback : Message) (pk : PublicKey)
    (u : Position → Digest) (ends : Ends) (high : Position → BitVec 112) (c : QueryCache HashSpec)
    (x : OracleComp TranscriptCalls α) (n : Nat) (small : n ≤ 2^143)
    (k : LeafIndex) (budget : ∀ t, QueryCostAtMost (firstAt k pk.parameter u ends high
      (signingContext pk.parameter pk.root ends t c) x ⟨initialDepths,[]⟩)
      (headerCost (leafHeader pk.parameter pk.root k)) n)
    (setup : (pk.root,c) ∈ support
      ((simulateQ randomOracle (endpointNode pk.parameter ends treeHeight Concrete.rootNode)).run ∅)) :
    let ctx := fun t => signingContext pk.parameter pk.root ends t c
    let st : DisclosureState := ⟨initialDepths,[]⟩
    (∑ t : RandomizerOutputs, pending pk.parameter u ends high (ctx t) k x st c) ≤
      ∑ t : RandomizerOutputs, (2 / 2^144) *
        directSpent pk.parameter u ends high (ctx t) (beforePrice pk.parameter pk.root k) x st c := by
  intro ctx st
  let before t := firstAt k pk.parameter u ends high (ctx t) x st
  let run t := (simulateQ romImpl (before t)).run c
  let mass t z := Pr{let v ← run t}[v = z]
  let score (z : Option Message × QueryCache HashSpec) b :=
    selectedMatchProbability pk.parameter pk.root k (z.1.getD fallback) b z.2
  let word (t : RandomizerOutputs) (z : Option Message × QueryCache HashSpec) :=
    (t ⟨k,z.1.getD fallback⟩).extractLsb' 0 randomnessBits
  let D : ℝ≥0∞ := 2^144
  have fresh : (∑ t : RandomizerOutputs, ∑' z, mass t z * score z (word t z)) =
      ∑ t : RandomizerOutputs, ∑' z, mass t z * ((∑ b, score z b)/D) :=
    firstAt_fresh_selected k pk u ends high c x st (fun z => z.1.getD fallback) score
  have empty := setup_unoccupied pk ends c setup k
  calc
    _ ≤ ∑ t : RandomizerOutputs, ∑' z, mass t z * score z (word t z) := by
      apply Finset.sum_le_sum
      intro t _
      apply tsum_le_tsum
      rintro ⟨m,cache⟩
      cases m with
      | none => exact (mul_zero _).le.trans bot_le
      | some m => exact le_rfl
    _ = _ := fresh
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro t _
      have first := chosen_match_sum_le pk.parameter pk.root k (fun z : Option Message => z.getD fallback)
        (before t) n small (budget t) c empty
      have occ := beforeSize_le pk.parameter u ends high (ctx t) k x st c (by simp [entries,st])
      have start : size (leafHeader pk.parameter pk.root k) c = 0 := by simp [size,empty]
      rw [show size (leafHeader pk.parameter (ctx t).root k) c = 0 from start,Nat.cast_zero,zero_add] at occ
      simp only [div_eq_mul_inv,← mul_assoc,ENNReal.tsum_mul_right]
      calc
        _ ≤ (2 * beforeSize pk.parameter u ends high (ctx t) k x st c) * D⁻¹ := mul_le_mul_left first _
        _ ≤ (2 * directSpent pk.parameter u ends high (ctx t) (beforePrice pk.parameter pk.root k) x st c) * D⁻¹ :=
          mul_le_mul_left (mul_le_mul_right occ _) _
        _ = _ := by ac_rfl

end XmssSecurity.Bridge.PackedAccounting
end
