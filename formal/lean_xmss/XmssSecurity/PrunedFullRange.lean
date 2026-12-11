module

public import LeanXmss.Pruned
import Mathlib.Data.Nat.Bitwise

/-! # Full-range agreement for packed leanXMSS keys

All nodes in the full tree are real, so the range algorithms specialize to the full-key algorithms.
-/

public section

namespace LeanXmss.Pruned

open HashSig HashSig.OverPermutation Verification KeyGenerationAndSigning
open LeanVM.Semantics (KeccakState)

variable {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)

private theorem treeNode_eq_buildTree (parameter : PublicParameter) (seed : SecretKey) :
    treeNode π parameter seed = buildTree (leafNode π parameter seed)
      (fun level j ↦ tweakableHash π parameter (.node (level + 1) j)) :=
  rfl

/-- A node of the full key that lies within the `2^32` leaves is real. -/
private theorem real_full {l j : Nat} (hj : (j + 1) * 2 ^ l ≤
    lifetime) : IsReal fullFirst fullLast l j := by
  have hpos := Nat.two_pow_pos l
  refine ⟨by simp [fullFirst], (Nat.le_div_iff_mul_le hpos).mpr ?_⟩
  show j * 2 ^ l ≤ lifetime - 1
  rw [Nat.add_mul, Nat.one_mul] at hj
  omega

/-- Every node of the full key is the full tree's. -/
private theorem prunedNode_full (parameter : PublicParameter) (seed : SecretKey) :
    ∀ l j, (j + 1) * 2 ^ l ≤ lifetime →
      prunedNode π parameter seed fullFirst fullLast l j = treeNode π parameter seed l j
  | 0, j, hj => by
    rw [prunedNode_zero, ite_eq_left_of_eq_true _ _ (eq_true (real_full hj)), treeNode_eq_buildTree,
        buildTree]
  | l + 1, j, hj => by
    have key : (2 * j + 1 + 1) * 2 ^ l = (j + 1) * 2 ^ (l + 1) := by
      rw [Nat.pow_succ, show 2 * j + 1 + 1 = (j + 1) * 2 by omega, Nat.mul_assoc,
        Nat.mul_comm 2 (2 ^ l)]
    have hc : ∀ i ≤ 2 * j + 1, (i + 1) * 2 ^ l ≤ lifetime := fun i hi ↦
      Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) (key ▸ hj)
    rw [prunedNode_succ, ite_eq_left_of_eq_true _ _ (eq_true (real_full hj)),
      prunedNode_full parameter seed l _ (hc _ (by omega)),
      prunedNode_full parameter seed l _ (hc _ le_rfl), treeNode_eq_buildTree, buildTree]

private theorem prunedRoot_full (parameter : PublicParameter) (seed : SecretKey) :
    prunedNode π parameter seed fullFirst fullLast logLifetime 0 =
      treeNode π parameter seed logLifetime 0 :=
  prunedNode_full π parameter seed logLifetime 0 (by rw [Nat.zero_add, Nat.one_mul]; rfl)

private theorem deriveRangeKeys_full (sk : SecretKey) :
    deriveRangeKeys π sk fullFirst fullLast = deriveKeys π sk := rfl

/-- Generating a full key runs the same queries as the full-key generator. -/
theorem prunedKeygen_full (sk : SecretKey) :
    prunedKeygen π sk fullFirst fullLast = keygen π sk := by
  simp only [prunedKeygen, prunedKeygenFields, deriveRangeKeys_full, prunedRoot_full, keygen,
      keygenFields]

/-- The path of every leaf in the full key is the specification's. -/
private theorem prunedPath_full (parameter : PublicParameter) (seed : SecretKey) (key : LeafIndex) :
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

private theorem prunedSignWithKeys_full (sk : SecretKey) (p : PublicParameter) (prf : List UInt8)
    (root : Digest) (key : LeafIndex) (msg : Message) :
    prunedSignWithKeys π sk p prf root fullFirst fullLast key msg =
        signWithKeys π sk p prf root key msg := by
  simp only [prunedSignWithKeys, signWithKeys, prunedPath_full]
  rfl

/-- Signing at any leaf of a full key runs the same queries as the full-key signer. -/
theorem prunedSign_full (sk : SecretKey) (key : LeafIndex) (msg : Message) :
    prunedSign π sk fullFirst fullLast key msg = sign π sk key msg := by
  have h : fullFirst.val ≤ key.val ∧ key.val ≤ fullLast.val :=
    ⟨Nat.zero_le _, Nat.le_sub_one_of_lt key.isLt⟩
  simp only [prunedSign, prunedSignFields, ite_eq_left h, deriveRangeKeys_full, prunedRoot_full,
    prunedSignWithKeys_full, sign, signFields]

end LeanXmss.Pruned
end
