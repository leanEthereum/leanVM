module

public import XmssSecurity.Proof.PackedDisclosedSuffix
import all XmssSecurity.Proof.DisclosureGame
import all XmssSecurity.Proof.VisibleChains
import all XmssSecurity.Proof.PackedVerifierCost
import Common.AdvBudget

/-! # Verification after the packed message hash -/

public section
namespace LeanXmss.Verification
open HashSig HashSig.OverPermutation Common OracleSpec OracleComp ProgrammedChains VerifierWitness

/-- Verification with its initial message-hash answer supplied. -/
def afterDigest (pk : PublicKeyFields) (s : SignatureFields) (h : HashOutput) : OracleComp HashSpec Bool := do
  let some w := Codeword.decode (truncateHash h) | return false
  let vals ← sequenceFin fun i => recoverChainWithHash pk.parameter s.leafIndex i (w i) (s.chainValues i)
  let leaf ← leafHashWithHash pk.parameter s.leafIndex vals
  let root ← treeFoldWithHash pk.parameter s.leafIndex s.authenticationPath logLifetime leaf
  return decide (root = pk.root)

theorem verify_eq_afterDigest (pk : PublicKeyFields) (m : Message) (s : SignatureFields) :
    verifyWithHash (m := OracleComp HashSpec) pk m s =
      (liftM (HashSpec.query (digestInput s.randomizer pk.parameter pk.root m s.leafIndex)) >>= afterDigest pk s) := by
  unfold verifyWithHash otsLeafWithHash messageDigestWithHash
  simp only [bind_assoc,pure_bind]
  apply bind_congr
  intro w
  unfold afterDigest
  cases eq : Codeword.decode (truncateHash w) <;> simp only [bind_assoc,pure_bind]

private theorem masked_le_chainFee (p : PublicParameter) (ends : Ends) (high : Position → BitVec 112)
    (depth : Depths) (x : HashInput) :
    QueryCostAtMost (maskedHash p ends high depth x) disclosureCost (chainFee p x) := by
  cases dec : decodeProbe p x with
  | some pair => simpa only [chainFee, dec,Option.isSome_some,ite_true] using maskedHash_cost p ends high depth x
  | none =>
    unfold maskedHash physicalProbe
    simp only [dec,simulateQ_pure,pure_bind]
    simpa only [chainFee,dec,Option.isSome_none,Bool.false_eq_true,ite_false] using
      backingHash_zero (oracleHashWithHash x)

attribute [local irreducible] afterDigest treeFoldWithHash leafHashWithHash chainWalkWithHash maskedHash
/-- The remaining verifier makes at most 69 blind probes on every path. -/
theorem afterDigest_probe_cost (pk : PublicKeyFields) (m : Message) (s : SignatureFields)
    (ends : Ends) (high : Position → BitVec 112) (depth : Depths) (w : HashOutput) :
    QueryCostAtMost (simulateQ (maskedHash pk.parameter ends high depth) (afterDigest pk s w)) disclosureCost 69 := by
  apply isWeightBound_simulateQ _ (chainFee pk.parameter) disclosureCost (masked_le_chainFee pk.parameter ends high depth)
  have cap := verify_chain_cost pk m s
  rw [verify_eq_afterDigest, isWeightBound_query_bind_iff] at cap
  exact (cap.2 w).mono (Nat.sub_le ..)

/-- Once its decoded digits have been disclosed, the remaining verifier makes no
blind probes, even when the submitted openings and authentication path are arbitrary. -/
theorem afterDigest_disclosed_cost (pk : PublicKeyFields) (s : SignatureFields)
    (ends : Ends) (high : Position → BitVec 112) (depth : Depths) (word : HashOutput)
    (shownDigits : ∀ w, Codeword.decode (truncateHash word) = some w → ∀ i, depth s.leafIndex i ≤ w i) :
    QueryCostAtMost (simulateQ (maskedHash pk.parameter ends high depth) (afterDigest pk s word)) disclosureCost 0 := by
  unfold afterDigest
  cases hd : Codeword.decode (truncateHash word) with
  | none => rw [simulateQ_pure]; trivial
  | some w =>
    rw [simulateQ_bind]
    apply (disclosed_suffixes_cost pk.parameter ends high depth s.leafIndex w s.chainValues (shownDigits w hd)).bind (b := 0)
    intro vals
    rw [simulateQ_bind]
    apply QueryCostAtMost.bind (a := 0) (b := 0)
    · apply isWeightBound_simulateQ _ (chainFee pk.parameter) disclosureCost (masked_le_chainFee pk.parameter ends high depth)
      unfold leafHashWithHash
      exact tweak_cost pk.parameter (.leaf s.leafIndex) _
    · intro v
      rw [simulateQ_bind]
      apply QueryCostAtMost.bind (a := 0) (b := 0)
      · apply isWeightBound_simulateQ _ (chainFee pk.parameter) disclosureCost (masked_le_chainFee pk.parameter ends high depth)
        induction logLifetime generalizing v with
        | zero => unfold treeFoldWithHash; trivial
        | succ h ih =>
          unfold treeFoldWithHash at ih ⊢
          rw [foldPath]
          exact (ih v).bind (b := 0) fun _ => tweak_cost pk.parameter (.node _ _) _
      · intro _
        rw [simulateQ_pure]; trivial

end LeanXmss.Verification
end
