module

public import XmssSecurity.Proof.VerifierWitness
import XmssSecurity.Correctness
import LeanXmss.Codec
import LeanXmss.Code
import Common.SequenceFin

/-!
# The forgery cases for a fixed table and hash function

The reference chains and Merkle path used to classify an accepted signature come from the
same table as key generation. A successful signing reply exposes its chain values at the
digits of the selected message digest. All accepted digests have the same sum of digits.
-/

public section
namespace LeanXmss.DerivationTable
open HashSig (HashInput HashOutput Message)
open HashSig.OverPermutation OracleComp VerifierWitness Verification

/-- The sibling subtrees rebuilt by the actual table signer. -/
def authPath (h : Hash) (v : Values) (k : LeafIndex) (i : Fin logLifetime) : Digest :=
  simulateQ h (hashTree v i.val ((k.val / 2^i.val) ^^^ 1))

private def indexOf (j : Nat) : LeafIndex := ⟨j % lifetime, Nat.mod_lt _ (by decide)⟩

private def treeLeaf (h : Hash) (v : Values) (j : Nat) : Digest :=
  let k := indexOf j
  output h (leafInput v.parameter k (fun i ↦ walk h v.parameter k i 0 3 (v.chain k i)))

private def node (h : Hash) (v : Values) (l j : Nat) (xs : HashInput) : Id Digest :=
  output h (thInput v.parameter (hashDomainFields (.node (l+1) j)) xs)

private theorem tree_at (h : Hash) (v : Values) (n j : Nat) :
    simulateQ h (hashTree v n j) = buildTreeWith (m := Id) nodePayload (treeLeaf h v) (node h v) n j := by
  unfold hashTree
  rw [buildTreeWith_natural (fun z ↦ simulateQ h z) (fun _ _ ↦ simulateQ_bind ..)]
  simp only [simulateQ_bind, eval_sequence, Common.bind_id, eval_walk, eval_leaf, eval_hash]
  rfl

/-- The honest chains at any leaf and the signer's siblings fold to the public root
computed by the table key generator. -/
theorem keygen_reference (h : Hash) (v : Values) (k : LeafIndex) :
    simulateQ h ((hashScheme v).keygen ()) =
      (PublicKeyFields.toPublicKey ⟨referenceRoot h v.parameter k (v.chain k) (authPath h v k), v.parameter⟩, ()) := by
  have hk : indexOf k.val = k := Fin.ext (Nat.mod_eq_of_lt k.isLt)
  have leaf : treeLeaf h v k.val = output h (leafInput v.parameter k
      (fun i ↦ walk h v.parameter k i 0 3 (v.chain k i))) := by simp only [treeLeaf, hk]
  have path := Correctness.path_root (h := logLifetime) (k := k.val) (treeLeaf h v) (node h v)
    (sibling (authPath h v k)) (fun l hl ↦ by simp only [sibling, hl, dite_true, authPath, tree_at])
  rw [show k.val / 2^logLifetime = 0 from Nat.div_eq_of_lt k.isLt] at path
  rw [hashScheme_keygen_apply, simulateQ_bind, tree_at, Common.bind_id, simulateQ_pure]
  simp only [referenceRoot, fold_eq, ← leaf]
  rw [← path]
  rfl

attribute [local irreducible] KeyGenerationAndSigning.searchRandomizers hashTree Codeword.decode randomizerAttemptLimit

/-- A successful reply in the actual table signer opens all chains at its selected codeword
and carries the siblings of its requested leaf. -/
theorem signed_openings (h : Hash) (v : Values) (r : SigningRequest) (s : Signature)
    (signed : simulateQ h ((hashScheme v).sign () r) = some s) :
    ∃ rho d, Codeword.decode (output h (messageInput v.parameter r.leafIndex r.message rho)) = some d ∧
      s = SignatureFields.toSignature ⟨r.leafIndex,rho,
        fun i ↦ walk h v.parameter r.leafIndex i 0 (d i).val (v.chain r.leafIndex i), authPath h v r.leafIndex⟩ := by
  let check := fun rho ↦ Codeword.decode (output h (messageInput v.parameter r.leafIndex r.message rho))
  let search := KeyGenerationAndSigning.searchRandomizers (m := Id) check
    (v.randomizer r.leafIndex r.message) randomizerAttemptLimit 0
  have scan :
      simulateQ h (KeyGenerationAndSigning.searchRandomizers (m := OracleComp HashSpec)
        (fun x ↦ Codeword.decode <$> messageDigestWithHash v.parameter r.leafIndex r.message x)
        (v.randomizer r.leafIndex r.message) randomizerAttemptLimit 0) = search := by
    rw [KeyGenerationAndSigning.searchRandomizers_natural (fun z ↦ simulateQ h z)
      (fun _ ↦ simulateQ_pure ..) (fun _ _ ↦ simulateQ_bind ..)]
    simp only [simulateQ_map, messageDigestWithHash, eval_hash]
    rfl
  rw [hashScheme_sign_apply, simulateQ_bind, scan, Common.bind_id] at signed
  cases eq : search with
  | none => simp only [eq, simulateQ_pure, Common.pure_id] at signed; contradiction
  | some pair =>
    obtain ⟨rho,d⟩ := pair
    refine ⟨rho,d, Correctness.search_sound check _ _ _ _ _ eq, ?_⟩
    simp only [eq, simulateQ_bind, Common.bind_id, simulateQ_pure, Common.pure_id, eval_sequence, eval_walk] at signed
    exact (Option.some.inj signed).symm

end LeanXmss.DerivationTable
end
