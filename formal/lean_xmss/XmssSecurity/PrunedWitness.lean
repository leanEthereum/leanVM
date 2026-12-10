module

public import XmssSecurity.PrunedRange
import XmssSecurity.Proof.VerifierWitness
import LeanXmss.Codec

/-! # Authentication of a leaf outside a packed key's range -/

public section
namespace LeanXmss.Pruned
open HashSig HashSig.OverPermutation Verification KeyGenerationAndSigning
open LeanVM.Semantics (KeccakState)

variable (π : KeccakState → KeccakState) (p : PublicParameter) (sk : SecretKey) (r : LeafRange)
    (key : LeafIndex) (siblings : Fin logLifetime → Digest) (leaf : Digest)

private def ancestor (l : Nat) := key.val / 2^l
private def honest (l j : Nat) : Digest := prunedNode (m := Id) π p sk r.first r.last l j
private def current (l : Nat) : Digest := treeFold (m := Id) π p key siblings l leaf

private theorem absent_eq {l j : Nat} (ha : ¬IsReal r.first r.last l j) :
    honest π p sk r l j = surrogate (m := Id) π p sk l j := by
  cases l <;> unfold honest <;> rw [prunedNode, ite_eq_right ha]

private theorem honest_succ {l j : Nat} (ha : IsReal r.first r.last (l+1) j) :
    honest π p sk r (l+1) j = tweakableHash (m := Id) π p (.node (l+1) j)
      (nodePayload (honest π p sk r l (2*j)) (honest π p sk r l (2*j+1))) := by
  unfold honest
  rw [prunedNode, ite_eq_left ha]
  rfl

private theorem current_succ {l : Nat} (hl : l < logLifetime) :
    current π p key siblings leaf (l+1) = tweakableHash (m := Id) π p (.node (l+1) (ancestor key (l+1)))
      (if key.val.testBit l then nodePayload (siblings ⟨l,hl⟩) (current π p key siblings leaf l)
       else nodePayload (current π p key siblings leaf l) (siblings ⟨l,hl⟩)) := by
  unfold current treeFold
  rw [foldPath]
  simp only [Common.bind_id, dite_eq_left hl]
  rfl

/-- Either the submitted path reaches a surrogate at an absent node, or its ordered payload
differs from the reference payload at a real parent and produces the same hash. -/
@[expose] def OutsideWitness : Prop :=
  let index (l : Nat) := key.val / 2^l
  let valueAt (l : Nat) := treeFold (m := Id) π p key siblings l leaf
  let canonical (l j : Nat) := prunedNode (m := Id) π p sk r.first r.last l j
  (∃ l ≤ logLifetime, ¬ IsReal r.first r.last l (index l) ∧
    valueAt l = surrogate (m := Id) π p sk l (index l)) ∨
  ∃ l : Fin logLifetime,
    let j := index (l.val + 1)
    let value := valueAt l
    let queried := if key.val.testBit l then nodePayload (siblings l) value
                   else nodePayload value (siblings l)
    let reference := nodePayload (canonical l (2*j)) (canonical l (2*j+1))
    IsReal r.first r.last (l.val+1) j ∧ queried ≠ reference ∧
      tweakableHash (m := Id) π p (.node (l.val+1) j) queried =
        tweakableHash (m := Id) π p (.node (l.val+1) j) reference

/-- On an accepted path outside the range, the verifier computed an actual surrogate or hashed
a different pair of children to the digest of a real node. Both digests refer to this key and
to the same authentication path. -/
theorem outside_path_witness
    (outside : ¬(r.first.val ≤ key.val ∧ key.val ≤ r.last.val))
    (meet : treeFold (m := Id) π p key siblings logLifetime leaf =
      prunedNode (m := Id) π p sk r.first r.last logLifetime 0) :
    OutsideWitness π p sk r key siblings leaf := by
  have ascend {l : Nat} (hl : l < logLifetime)
      (eqp : (if key.val.testBit l then
          nodePayload (siblings ⟨l,hl⟩) (current π p key siblings leaf l)
        else nodePayload (current π p key siblings leaf l) (siblings ⟨l,hl⟩)) =
        nodePayload (honest π p sk r l (2 * ancestor key (l+1)))
          (honest π p sk r l (2 * ancestor key (l+1) + 1))) :
      current π p key siblings leaf l = honest π p sk r l (ancestor key l) := by
    have idx : ancestor key (l+1) = ancestor key l / 2 := by
      simp only [ancestor, Nat.pow_succ, Nat.div_div_eq_div_mul]
    rw [idx, Nat.testBit_eq_decide_div_mod_eq] at eqp
    change (if decide (ancestor key l % 2 = 1) then _ else _) = _ at eqp
    by_cases odd : ancestor key l % 2 = 1
    · simp only [odd, decide_true, ite_true] at eqp
      have h := (VerifierWitness.eq_children_of_nodePayload_eq eqp).2
      rwa [show 2 * (ancestor key l / 2) + 1 = ancestor key l by omega] at h
    · simp only [odd, decide_false, Bool.false_eq_true, ite_false] at eqp
      have h := (VerifierWitness.eq_children_of_nodePayload_eq eqp).1
      rwa [show 2 * (ancestor key l / 2) = ancestor key l by omega] at h
  have descend (n : Nat) (hn : n ≤ logLifetime)
      (eqn : current π p key siblings leaf n = honest π p sk r n (ancestor key n)) :
      OutsideWitness π p sk r key siblings leaf := by
    induction n with
    | zero =>
      have miss : ¬ IsReal r.first r.last 0 (ancestor key 0) := by
        simpa only [ancestor, IsReal, Nat.pow_zero, Nat.div_one] using outside
      exact Or.inl ⟨0, Nat.zero_le _, miss, eqn.trans (absent_eq π p sk r miss)⟩
    | succ l ih =>
      have lt : l < logLifetime := hn
      by_cases active : IsReal r.first r.last (l+1) (ancestor key (l+1))
      · let j := ancestor key (l+1)
        let query := if key.val.testBit l then nodePayload (siblings ⟨l,lt⟩) (current π p key siblings leaf l)
                     else nodePayload (current π p key siblings leaf l) (siblings ⟨l,lt⟩)
        let ref := nodePayload (honest π p sk r l (2*j)) (honest π p sk r l (2*j+1))
        by_cases same : query = ref
        · exact ih (Nat.le_of_lt lt) (ascend lt same)
        · refine Or.inr ⟨⟨l,lt⟩,active,same,?_⟩
          exact (current_succ π p key siblings leaf lt).symm.trans
            (eqn.trans (honest_succ π p sk r active))
      · exact Or.inl ⟨l+1, hn, active, eqn.trans (absent_eq π p sk r active)⟩
  apply descend logLifetime le_rfl
  simpa only [ancestor, Nat.div_eq_of_lt (show key.val < 2^logLifetime from key.isLt), current, honest] using meet

attribute [local irreducible] otsLeaf treeFold prunedNode

private theorem accepted_leaf (pk : PublicKeyFields) (msg : Message) (f : SignatureFields)
    (h : verifyFields (m := Id) π pk msg f = true) :
    ∃ v, otsLeaf (m := Id) π pk.parameter pk.root f.leafIndex msg f.randomizer f.chainValues = some v ∧
      treeFold (m := Id) π pk.parameter f.leafIndex f.authenticationPath logLifetime v = pk.root := by
  simp only [verifyFields, Common.bind_id, Common.pure_id] at h
  cases hv : otsLeaf (m := Id) π pk.parameter pk.root f.leafIndex msg f.randomizer f.chainValues with
  | none => rw [hv] at h; exact nomatch h
  | some v =>
    rw [hv] at h
    have hit : (treeFold (m := Id) π pk.parameter f.leafIndex f.authenticationPath logLifetime v : Digest) = pk.root :=
      @of_decide_eq_true _ ((inferInstance : DecidableEq Digest) _ _) h
    exact ⟨v, rfl, hit⟩

/-- Every accepted byte signature naming a leaf outside the public key's range supplies the
recovered leaf and a witness on its authentication path. -/
theorem outside_verification_witness (msg : Message) (sig : Signature)
    (outside : ¬(r.first.val ≤ sig.fields.leafIndex.val ∧ sig.fields.leafIndex.val ≤ r.last.val))
    (accept : verify (m := Id) π (prunedKeygen (m := Id) π sk r.first r.last) msg sig = true) :
    let parameter := (deriveRangeKeys (m := Id) π sk r.first r.last).1
    let root := prunedNode (m := Id) π parameter sk r.first r.last logLifetime 0
    ∃ value, otsLeaf (m := Id) π parameter root sig.fields.leafIndex msg sig.fields.randomizer
        sig.fields.chainValues = some value ∧
      OutsideWitness π parameter sk r sig.fields.leafIndex sig.fields.authenticationPath value := by
  let parameter := (deriveRangeKeys (m := Id) π sk r.first r.last).1
  let root := prunedNode (m := Id) π parameter sk r.first r.last logLifetime 0
  change verify (m := Id) π (PublicKeyFields.toPublicKey ⟨root, parameter⟩) msg sig = true at accept
  rw [Verification.verify_toPublicKey] at accept
  obtain ⟨v, hv, hroot⟩ := accepted_leaf π _ msg sig.fields accept
  exact ⟨v, hv, outside_path_witness π parameter sk r _ _ v outside hroot⟩

/-- info: 'LeanXmss.Pruned.outside_verification_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outside_verification_witness

end LeanXmss.Pruned
end
