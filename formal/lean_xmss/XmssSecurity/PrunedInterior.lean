module

public import XmssSecurity.PrunedSetup
public import XmssSecurity.Proof.VerifierWitness
import XmssSecurity.Correctness
import Common.SchemeNaturality

/-! # Authentication inside a range key

Folding an honest in-range leaf and path gives the range root. An altered opening or path
that verifies must agree at an addressed hash output or disclose honest chain values.
-/

public section
namespace LeanXmss.Pruned

open KeyGenerationAndSigning OracleComp OracleSpec
open HashSig HashSig.OverPermutation Verification VerifierWitness

variable (r : LeafRange) (h : Hash) (p : PublicParameter)
    (starts : LeafIndex → ChainIndex → Digest) (missing : NodeTable)

/-- The honest nodes obtained from key generation with a fixed hash and surrogate table. -/
def rangeNodes (l j : Nat) : Digest := simulateQ h (setupNode r p starts missing l j)

/-- The authentication siblings supplied by the range signer at this index. -/
def rangeSiblings (nodes : NodeTable) (k : LeafIndex) (l : Fin logLifetime) : Digest :=
  nodes l.val (k.val / 2^l.val ^^^ 1)

/-- Each leaf inside the range authenticates to the generated root, for every choice
of surrogate digests, including surrogates adjacent to the authentication path. -/
theorem referenceRoot_inside (k : LeafIndex) (inside : r.Contains k) :
    let nodes := rangeNodes r h p starts missing
    referenceRoot h p k (starts k) (rangeSiblings nodes k) = nodes logLifetime 0 := by
  let nodes := rangeNodes r h p starts missing
  have active (l : Nat) : IsReal r.first r.last l (k.val / 2^l) :=
    ⟨Nat.div_le_div_right inside.1, Nat.div_le_div_right inside.2⟩
  have leaf : nodes 0 k.val =
      output h (leafInput p k (fun i => walk h p k i 0 3 (starts k i))) := by
    have real : IsReal r.first r.last 0 k.val := by simpa using active 0
    simp only [nodes,rangeNodes,setupNode_zero,ite_eq_left real,Nat.mod_eq_of_lt k.isLt,
      openings,simulateQ_bind, Common.bind_id,eval_sequence,eval_walk]
    rfl
  dsimp only
  rw [referenceRoot,fold_eq,← leaf]
  change _ = nodes logLifetime 0
  conv => rhs; rw [← Nat.div_eq_of_lt (show k.val < 2^logLifetime from k.isLt)]
  apply Correctness.foldPath_nodes nodes _ _ logLifetime _ _ _ le_rfl
  · intro l _
    simp only [nodes,rangeNodes,setupNode_succ,ite_eq_left (active (l+1)),simulateQ_bind,
        Common.bind_id]
    rfl
  · intro l hl
    simp only [sibling,hl,dite_true,rangeSiblings,nodes]

/-- An accepted in-range submission either collides with an honest hash input at the
same address, or supplies all honest openings at its decoded depths and the honest path. -/
theorem inside_verification_witness (msg : Message) (sig : SignatureFields)
    (inside : r.Contains sig.leafIndex)
    (accept : simulateQ h
        (verifyWithHash ⟨rangeNodes r h p starts missing logLifetime 0, p⟩ msg sig) = true) :
    let nodes := rangeNodes r h p starts missing
    let k := sig.leafIndex
    let path := rangeSiblings nodes k
    ∃ d, Codeword.decode (output h (messageInput p (nodes logLifetime 0) k msg sig.randomizer)) =
        some d ∧
      (StructuralHit h p sig d (starts k) path ∨
        sig.authenticationPath = path ∧ ∀ i,
            sig.chainValues i = walk h p k i 0 (d i).val (starts k i)) := by
  have root := referenceRoot_inside r h p starts missing sig.leafIndex inside
  dsimp only at root ⊢
  rw [← root] at accept
  simpa only [root] using classify_openings h p msg sig (starts sig.leafIndex)
    (rangeSiblings (rangeNodes r h p starts missing) sig.leafIndex) accept

private theorem eval_verify (π : LeanVM.Semantics.KeccakState → LeanVM.Semantics.KeccakState)
    (pk : PublicKeyFields) (msg : Message) (sig : SignatureFields) :
    simulateQ (spec := HashSpec) (r := Id) (fun x => keccakHash (m := Id) π x)
        (verifyWithHash pk msg sig) =
      verifyFields (m := Id) π pk msg sig := by
  let H : Hash := fun x => keccakHash (m := Id) π x
  change simulateQ H _ = _
  have md : simulateQ H
      (messageDigestWithHash pk.parameter pk.root sig.leafIndex msg sig.randomizer) =
      messageDigest (m := Id) π pk.parameter pk.root sig.leafIndex msg sig.randomizer := rfl
  simp only [verifyWithHash,verifyFields,otsLeafWithHash,otsLeaf,simulateQ_bind,Common.bind_id,md]
  cases Codeword.decode
      (messageDigest (m := Id) π pk.parameter pk.root sig.leafIndex msg sig.randomizer) with
  | none => rfl
  | some d =>
    simp only [simulateQ_bind,simulateQ_pure,Common.bind_id,Common.pure_id,
      eval_sequence,Common.sequence_id,recoverChainWithHash,recoverChain,chainWalkWithHash,
          chainWalk,
      walkChain_natural (fun z => simulateQ H z) (fun _ => simulateQ_pure ..)
          (fun _ _ => simulateQ_bind ..),
      treeFoldWithHash,treeFold,foldPath_natural (fun z => simulateQ H z)
          (fun _ => simulateQ_pure ..) (fun _ _ => simulateQ_bind ..)]
    rfl

/-- The in-range opening and collision alternatives for an accepted packed byte signature.
The honest siblings include the surrogate nodes derived from the very same seed. -/
theorem inside_byte_witness (π : LeanVM.Semantics.KeccakState → LeanVM.Semantics.KeccakState)
    (sk : SecretKey) (r : LeafRange) (msg : Message) (sig : Signature)
    (inside : r.Contains sig.fields.leafIndex)
    (accept : verify (m := Id) π (prunedKeygen (m := Id) π sk r.first r.last) msg sig = true) :
    let h : Hash := fun x => keccakHash (m := Id) π x
    let p := (deriveRangeKeys (m := Id) π sk r.first r.last).1
    let nodes := prunedNode (m := Id) π p sk r.first r.last
    let k := sig.fields.leafIndex
    let starts := otsSecrets (m := Id) π p k sk
    let path := rangeSiblings nodes k
    ∃ d, Codeword.decode (output h
        (messageInput p (nodes logLifetime 0) k msg sig.fields.randomizer)) = some d ∧
      (StructuralHit h p sig.fields d starts path ∨ sig.fields.authenticationPath = path ∧
        ∀ i, sig.fields.chainValues i = walk h p k i 0 (d i).val (starts i)) := by
  let h : Hash := fun x => keccakHash (m := Id) π x
  let p := (deriveRangeKeys (m := Id) π sk r.first r.last).1
  let nodes := prunedNode (m := Id) π p sk r.first r.last
  let starts := fun k => otsSecrets (m := Id) π p k sk
  have tree : rangeNodes r h p starts (surrogate (m := Id) π p sk) = nodes :=
    funext fun l => funext fun j => setupNode_eq_prunedNode π sk r p l j
  change verify (m := Id) π (PublicKeyFields.toPublicKey ⟨nodes logLifetime 0,p⟩) msg sig =
      true at accept
  rw [verify_toPublicKey] at accept
  have ok : simulateQ h
      (verifyWithHash ⟨rangeNodes r h p starts (surrogate (m := Id) π p sk) logLifetime 0,p⟩
      msg sig.fields) = true := by rw [tree]; exact (eval_verify π _ _ _).trans accept
  simpa only [tree] using inside_verification_witness r h p starts (surrogate (m := Id) π p sk)
    msg sig.fields inside ok

end LeanXmss.Pruned
end
