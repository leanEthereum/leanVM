module

public import LeanXmss.Correctness
public import LeanXmss.Pruned
import Mathlib.Data.Nat.Bitwise

/-!
# leanXMSS correctness for pruned keys

A signature that a pruned key (`LeanXmss/Pruned.lean`) returns at a leaf of its range verifies under
the pruned key's public key (`verify_prunedKeygen_prunedSign`), and the key over every leaf is the
specification's, key generation and signing alike, over any monad (`prunedKeygen_full`,
`prunedSign_full`).
-/

@[expose] public section

namespace LeanXmss.Pruned

open HashSig HashSig.OverPermutation Verification KeyGenerationAndSigning Correctness
open LeanVM.Semantics (KeccakState)

section Algorithms

variable {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)

/-! ## The key over every leaf is the specification's -/

private theorem treeNode_eq_buildTree (parameter : PublicParameter) (seed : HashOutput) :
    treeNode π parameter seed = buildTree (leafNode π parameter seed)
      (fun level j ↦ tweakableHash π parameter (.node (level + 1) j)) :=
  rfl

/-- A node of the key over every leaf that lies within the `2^32` leaves is real. -/
private theorem real_full {l j : Nat} (hj : (j + 1) * 2 ^ l ≤ lifetime) : IsReal fullFirst fullLast l j := by
  have hpos := Nat.two_pow_pos l
  refine ⟨by simp [fullFirst], (Nat.le_div_iff_mul_le hpos).mpr ?_⟩
  show j * 2 ^ l ≤ lifetime - 1
  rw [Nat.add_mul, Nat.one_mul] at hj
  omega

/-- Every node of the key over every leaf is the full tree's. -/
private theorem prunedNode_full (parameter : PublicParameter) (seed : HashOutput) :
    ∀ l j, (j + 1) * 2 ^ l ≤ lifetime →
      prunedNode π parameter seed fullFirst fullLast l j = treeNode π parameter seed l j
  | 0, j, hj => by
    rw [prunedNode, ite_eq_left_of_eq_true _ _ (eq_true (real_full hj)), treeNode_eq_buildTree, buildTree]
  | l + 1, j, hj => by
    have key : (2 * j + 1 + 1) * 2 ^ l = (j + 1) * 2 ^ (l + 1) := by
      rw [Nat.pow_succ, show 2 * j + 1 + 1 = (j + 1) * 2 by omega, Nat.mul_assoc,
        Nat.mul_comm 2 (2 ^ l)]
    have hc : ∀ i ≤ 2 * j + 1, (i + 1) * 2 ^ l ≤ lifetime := fun i hi ↦
      Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) (key ▸ hj)
    rw [prunedNode, ite_eq_left_of_eq_true _ _ (eq_true (real_full hj)),
      prunedNode_full parameter seed l _ (hc _ (by omega)),
      prunedNode_full parameter seed l _ (hc _ le_rfl), treeNode_eq_buildTree, buildTree]

private theorem prunedRoot_full (parameter : PublicParameter) (seed : HashOutput) :
    prunedNode π parameter seed fullFirst fullLast logLifetime 0 =
      treeNode π parameter seed logLifetime 0 :=
  prunedNode_full π parameter seed logLifetime 0 (by rw [Nat.zero_add, Nat.one_mul]; rfl)

private theorem publicParameterFor_full (seed : HashOutput) :
    publicParameterFor π seed fullFirst fullLast = publicParameterOf π seed :=
  rfl

/-- **The key over every leaf is the specification's key**, over any permutation in any monad. -/
theorem prunedKeygen_full (secretKey : SecretKey) :
    prunedKeygen π secretKey fullFirst fullLast = keygen π secretKey := by
  simp only [prunedKeygen, prunedKeygenFields, publicParameterFor_full, prunedRoot_full]
  rfl

/-- The path of every leaf in the key over every leaf is the specification's. -/
private theorem prunedPath_full (parameter : PublicParameter) (seed : HashOutput) (key : LeafIndex) :
    prunedPath π parameter seed fullFirst fullLast key = treePath π parameter seed key := by
  unfold prunedPath treePath
  congr
  funext level
  apply prunedNode_full
  -- The sibling of the node above `key` at `level` is below `2^(32 - level)`, as that node is.
  have hsplit : lifetime = 2 ^ (logLifetime - level.val) * 2 ^ level.val := by
    rw [← Nat.pow_add, Nat.sub_add_cancel (Nat.le_of_lt level.isLt)]; rfl
  have habove : key.val / 2 ^ level.val < 2 ^ (logLifetime - level.val) :=
    (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr (by rw [← hsplit]; exact key.isLt)
  have hsib : Nat.xor (key.val / 2 ^ level.val) 1 < 2 ^ (logLifetime - level.val) :=
    Nat.xor_lt_two_pow habove (Nat.one_lt_two_pow (by have := level.isLt; omega))
  exact Nat.le_trans (Nat.mul_le_mul_right _ hsib) (Nat.le_of_eq hsplit.symm)

private theorem prunedSignWithSchemeSeed_full (seed : HashOutput) (parameter : PublicParameter)
    (leafIndex : LeafIndex) (message : Message) :
    prunedSignWithSchemeSeed π seed parameter fullFirst fullLast leafIndex message =
      signWithSchemeSeed π seed parameter leafIndex message := by
  rw [prunedSignWithSchemeSeed, signWithSchemeSeed, prunedPath_full]
  rfl

/-- **Signing with the key over every leaf is the specification's signing**, over any permutation
in any monad. -/
theorem prunedSign_full (secretKey : SecretKey) (leafIndex : LeafIndex) (message : Message) :
    prunedSign π secretKey fullFirst fullLast leafIndex message =
      sign π secretKey leafIndex message := by
  have hrange : fullFirst.val ≤ leafIndex.val ∧ leafIndex.val ≤ fullLast.val :=
    ⟨Nat.zero_le _, Nat.le_sub_one_of_lt leafIndex.isLt⟩
  -- Rewrite the range check away: deciding it would count to `2^32 - 1`.
  rw [prunedSign, prunedSignFields, ite_eq_left_of_eq_true _ _ (eq_true hrange), sign, signFields]
  simp only [publicParameterFor_full, prunedSignWithSchemeSeed_full]

end Algorithms

/-! ## Correctness -/

variable (π : KeccakState → Id KeccakState)

/-- The nodes above a leaf of the range are real. -/
private theorem real_of_mem {first last leafIndex : LeafIndex}
    (hrange : first.val ≤ leafIndex.val ∧ leafIndex.val ≤ last.val) (l : Nat) :
    IsReal first last l (leafIndex.val / 2 ^ l) :=
  ⟨Nat.div_le_div_right hrange.1, Nat.div_le_div_right hrange.2⟩

/-- Signing with the scheme seed: the one-time signature, if the codeword search finds one, and
the key's path in the pruned tree. -/
private theorem prunedSignWithSchemeSeed_run (seed : HashOutput) (parameter : PublicParameter)
    (first last leafIndex : LeafIndex) (message : Message) :
    Id.run (prunedSignWithSchemeSeed π seed parameter first last leafIndex message) =
      (Id.run (otsSign π parameter leafIndex seed message)).map fun signed ↦
        ⟨leafIndex, signed.1, signed.2,
          Id.run (prunedPath π parameter seed first last leafIndex)⟩ := by
  rw [prunedSignWithSchemeSeed]
  -- Keep the codeword search opaque: the kernel must never unfold its `2^32` trials.
  generalize otsSign π parameter leafIndex seed message = result
  rcases (result : Option (Randomizer × (ChainIndex → Digest))) with _ | ⟨randomizer, values⟩ <;>
    rfl

/-- The pruned key signs only at a leaf of its range. -/
private theorem prunedSign_mem {secretKey : SecretKey} {first last leafIndex : LeafIndex}
    {message : Message} {signature : Signature}
    (hsign : Id.run (prunedSign π secretKey first last leafIndex message) = some signature) :
    first.val ≤ leafIndex.val ∧ leafIndex.val ≤ last.val := by
  by_contra hrange
  rw [prunedSign, Id.run_map, prunedSignFields, ite_eq_right hrange] at hsign
  simp at hsign

/-- A signature that the pruned key returns at a leaf of its range: an honest one-time signature
and the leaf's path in the pruned tree, under the range's public parameter. -/
private theorem prunedSign_eq_some {secretKey : SecretKey} {first last leafIndex : LeafIndex}
    {message : Message} {signature : Signature}
    (hrange : first.val ≤ leafIndex.val ∧ leafIndex.val ≤ last.val)
    (hsign : Id.run (prunedSign π secretKey first last leafIndex message) = some signature) :
    ∃ randomizer values,
      Id.run (otsSign π (Id.run (publicParameterFor π (Id.run (schemeSeedOf π secretKey)) first last))
        leafIndex (Id.run (schemeSeedOf π secretKey)) message) = some (randomizer, values) ∧
      signature = SignatureFields.toSignature ⟨leafIndex, randomizer, values,
        Id.run (prunedPath π (Id.run (publicParameterFor π (Id.run (schemeSeedOf π secretKey))
          first last)) (Id.run (schemeSeedOf π secretKey)) first last leafIndex)⟩ := by
  rw [prunedSign, Id.run_map, prunedSignFields, ite_eq_left_of_eq_true _ _ (eq_true hrange), Id.run_bind,
    Id.run_bind, prunedSignWithSchemeSeed_run] at hsign
  generalize Id.run (otsSign π _ leafIndex _ message) = result at hsign ⊢
  rcases result with _ | ⟨randomizer, values⟩
  · simp at hsign
  · simp only [Option.map_some, Option.some.injEq] at hsign
    exact ⟨randomizer, values, rfl, hsign.symm⟩

/-- The pruned key's fields: its root and the range's public parameter. -/
private theorem prunedKeygenFields_run (secretKey : SecretKey) (first last : LeafIndex) :
    Id.run (prunedKeygenFields π secretKey first last) =
      ⟨Id.run (prunedNode π (Id.run (publicParameterFor π (Id.run (schemeSeedOf π secretKey))
          first last)) (Id.run (schemeSeedOf π secretKey)) first last logLifetime 0),
        Id.run (publicParameterFor π (Id.run (schemeSeedOf π secretKey)) first last)⟩ := by
  rw [prunedKeygenFields, Id.run_bind, Id.run_bind, Id.run_bind, Id.run_pure]

/-- A leaf of the range's path folds its leaf into the pruned root. -/
private theorem treeFold_prunedPath (parameter : PublicParameter) (seed : HashOutput)
    {first last leafIndex : LeafIndex}
    (hrange : first.val ≤ leafIndex.val ∧ leafIndex.val ≤ last.val) :
    Id.run (treeFold π parameter leafIndex (Id.run (prunedPath π parameter seed first last leafIndex))
        logLifetime (Id.run (prunedNode π parameter seed first last 0 leafIndex.val))) =
      Id.run (prunedNode π parameter seed first last logLifetime 0) := by
  unfold treeFold
  conv => rhs; rw [← Nat.div_eq_of_lt (show leafIndex.val < 2 ^ logLifetime from leafIndex.isLt)]
  refine foldPath_nodes (fun l j ↦ Id.run (prunedNode π parameter seed first last l j)) _ _
    logLifetime (fun l _ ↦ ?_) (fun l hl ↦ ?_) logLifetime le_rfl
  · rw [prunedNode, ite_eq_left_of_eq_true _ _ (eq_true (real_of_mem hrange (l + 1)))]
    rfl
  · rw [dite_eq_left_of_eq_true (eq_true hl), prunedPath, sequenceFin_id]
    rfl

/-- A leaf of the range is real: its one-time key's leaf, as in the full tree. -/
private theorem prunedNode_leaf (parameter : PublicParameter) (seed : HashOutput)
    {first last leafIndex : LeafIndex}
    (hrange : first.val ≤ leafIndex.val ∧ leafIndex.val ≤ last.val) :
    prunedNode π parameter seed first last 0 leafIndex.val =
      treeNode π parameter seed 0 leafIndex.val := by
  have hreal := real_of_mem hrange 0
  rw [Nat.pow_zero, Nat.div_one] at hreal
  rw [prunedNode, ite_eq_left_of_eq_true _ _ (eq_true hreal), treeNode_eq_buildTree, buildTree]

/-- **Pruned leanXMSS correctness**, over any permutation run as a function: when signing `message`
at `leafIndex` with the key over `[first, last]` returns `signature`, which it does only at a leaf of
the range, that key's public key verifies it. -/
theorem verify_prunedKeygen_prunedSign (secretKey : SecretKey) {first last leafIndex : LeafIndex}
    (message : Message) (signature : Signature)
    (hsign : Id.run (prunedSign π secretKey first last leafIndex message) = some signature) :
    Id.run (verify π (Id.run (prunedKeygen π secretKey first last)) message signature) = true := by
  have hrange := prunedSign_mem π hsign
  obtain ⟨randomizer, values, hots, rfl⟩ := prunedSign_eq_some π hrange hsign
  rw [prunedKeygen, Id.run_map, prunedKeygenFields_run, verify, PublicKeyFields.toPublicKey_fields,
    SignatureFields.toSignature_fields]
  refine verifyFields_of_root π ?_ (treeFold_prunedPath π _ _ hrange)
  rw [otsLeaf_eq_treeNode π hots, prunedNode_leaf π _ _ hrange]

/-- **Pruned leanXMSS correctness as deployed**: over Keccak-f[1600], when signing `message` at
`leafIndex` with the key over `[first, last]` returns `signature`, which it does only at a leaf of
the range, that key's public key verifies it. -/
theorem verifyWithKeccak_prunedKeygen_prunedSign (secretKey : SecretKey)
    {first last leafIndex : LeafIndex} (message : Message) (signature : Signature)
    (hsign : Id.run (prunedSign (m := Id) LeanVM.Semantics.keccakF1600 secretKey first last
      leafIndex message) = some signature) :
    verifyWithKeccak (Id.run (prunedKeygen (m := Id) LeanVM.Semantics.keccakF1600 secretKey first
      last)) message signature = true :=
  verify_prunedKeygen_prunedSign _ secretKey message signature hsign

end LeanXmss.Pruned

end
