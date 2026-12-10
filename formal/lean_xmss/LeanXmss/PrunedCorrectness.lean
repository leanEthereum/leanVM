module

public import LeanXmss.Pruned
import XmssSecurity.Correctness
import Common.SequenceFin

/-! # Verification of successful signatures from packed range keys -/

public section
namespace LeanXmss.Pruned
open HashSig HashSig.OverPermutation LeanVM.Semantics Verification KeyGenerationAndSigning
open Common (bind_id pure_id sequence_id)
variable (π : KeccakState → KeccakState)

private theorem range_path_root (p : PublicParameter) (sk : SecretKey) (first last key : LeafIndex)
    (hk : first.val ≤ key.val ∧ key.val ≤ last.val) :
    treeFold (m := Id) π p key (prunedPath (m := Id) π p sk first last key) logLifetime
      (leafHash (m := Id) π p key (oneTimePublicKey (m := Id) π p key sk)) =
      prunedNode (m := Id) π p sk first last logLifetime 0 := by
  let nodes := prunedNode (m := Id) π p sk first last
  have active (l : Nat) : IsReal first last l (key.val / 2^l) :=
    ⟨Nat.div_le_div_right hk.1, Nat.div_le_div_right hk.2⟩
  have leaf : nodes 0 key.val =
      leafHash (m := Id) π p key (oneTimePublicKey (m := Id) π p key sk) := by
    have h0 : IsReal first last 0 key.val := by simpa only [Nat.pow_zero, Nat.div_one] using active 0
    simp only [nodes, prunedNode, ite_eq_left h0, leafNode, bind_id, Nat.mod_eq_of_lt key.isLt]
  rw [← leaf]
  unfold treeFold
  conv => rhs; rw [← Nat.div_eq_of_lt (show key.val < 2^logLifetime from key.isLt)]
  apply Correctness.foldPath_nodes nodes _ _ logLifetime _ _ _ le_rfl
  · intro l _
    simp only [nodes, prunedNode, ite_eq_left (active (l+1)), bind_id]
    rfl
  · intro l hl
    simp only [hl, dite_true, prunedPath, sequence_id]
    rfl

/-- For any fixed function on Keccak states, a signature returned by the packed range signer
verifies under the public key from the same seed and range. -/
theorem verify_of_prunedSign (sk : SecretKey) (first last key : LeafIndex)
    (msg : Message) (sig : Signature)
    (hs : prunedSign (m := Id) π sk first last key msg = some sig) :
    verify (m := Id) π (prunedKeygen (m := Id) π sk first last) msg sig = true := by
  by_cases hk : first.val ≤ key.val ∧ key.val ≤ last.val
  · let keys := deriveRangeKeys (m := Id) π sk first last
    let p := keys.1
    let root := prunedNode (m := Id) π p sk first last logLifetime 0
    simp only [prunedSign, prunedSignFields, ite_eq_left hk, bind_id] at hs
    change Option.map SignatureFields.toSignature (prunedSignWithKeys (m := Id) π sk p keys.2 root
      first last key msg) = some sig at hs
    unfold prunedSignWithKeys at hs
    simp only [bind_id, pure_id] at hs
    generalize ht : otsSign (m := Id) π p keys.2 root key sk msg = result at hs
    cases result with
    | none => exact nomatch hs
    | some pair =>
      obtain ⟨r, values⟩ := pair
      have eqSig := Option.some.inj hs
      subst sig
      have hl := Correctness.otsLeaf_of_otsSign π p keys.2 root key sk msg r values ht
      change verify (m := Id) π (PublicKeyFields.toPublicKey ⟨root,p⟩) msg _ = true
      rw [Verification.verify_toPublicKey, SignatureFields.toSignature_fields]
      simp only [verifyFields, bind_id, pure_id, hl, range_path_root π p sk first last key hk]
      exact decide_eq_true rfl
  · simp only [prunedSign, prunedSignFields, ite_eq_right hk] at hs
    exact nomatch hs

/-- info: 'LeanXmss.Pruned.verify_of_prunedSign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_of_prunedSign

end LeanXmss.Pruned
end
