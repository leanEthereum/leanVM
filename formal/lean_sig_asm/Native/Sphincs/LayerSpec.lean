module

public import Native.Sphincs.DigestSpec
public import Native.Sphincs.Fields

/-!
# The layers' specification

In `Id`, a one-time leaf is the encoding's test then the leaf hash of the chains (`otsLeaf_id`),
the layers are three `layerRoot`s (`verifyLayers_id`), and `verifyFieldsWithKeccak` is the digest,
FORS, the layers and the comparison (`verifyFieldsWithKeccak_eq`).
-/

@[expose] public section

namespace Native.SphincsVerifier

open LeanVM.Protocol.KeccakHash HashSig.OverPermutation _root_.Sphincs Keccak
open HashSig (Message littleEndianBytes bigEndianBytes digitSum)

/-! ## A one-time leaf, in `Id` -/

/-- The encoding hash of `msg` under counter `c`. -/
def encDigest (seed : PublicParameter) (L : Layer) (tree : TreeIndex) (leaf : TreeLeafIndex)
    (msg : Digest) (c : EncodingCounter) : Digest :=
  Id.run (Verification.addressedHash (m := Id) LeanVM.Semantics.keccakF1600 seed
    (makeAddress L.val tree.val .wotsEncoding leaf.val 0 0)
    (littleEndianBytes 18 msg ++ bigEndianBytes 4 c))

/-- **The one-time leaf**: if the encoding is a codeword, the leaf hash of the chains walked from
its digits to their ends. -/
theorem otsLeaf_id (seed : PublicParameter) (L : Layer) (tree : TreeIndex) (leaf : TreeLeafIndex)
    (msg : Digest) (c : EncodingCounter) (vals : ChainIndex → Digest) :
    Id.run (Verification.otsLeaf (m := Id) LeanVM.Semantics.keccakF1600 seed L tree leaf msg c
      vals) =
      if digitSum (TargetSum.base2bDigits (encDigest seed L tree leaf msg c)) = 142 then
        some (Id.run (Verification.addressedHash (m := Id) LeanVM.Semantics.keccakF1600 seed
          (makeAddress L.val tree.val .wotsPublicKey leaf.val 0 0)
          (digestsPayload fun i ↦ Id.run (Verification.chainWalk (m := Id)
            LeanVM.Semantics.keccakF1600 seed L tree leaf i
            (TargetSum.base2bDigits (encDigest seed L tree leaf msg c) i).val
            (3 - (TargetSum.base2bDigits (encDigest seed L tree leaf msg c) i).val) (vals i)))))
      else none := by
  have he : Id.run (Verification.tweakableHash (m := Id) LeanVM.Semantics.keccakF1600 seed
      (.encoding L tree leaf) (littleEndianBytes 18 msg ++ bigEndianBytes 4 c)) =
      encDigest seed L tree leaf msg c := rfl
  simp only [Verification.otsLeaf, Verification.encode, Id.run_bind, Id.run_pure, he,
    TargetSum.decodeDigest, TargetSum.Valid, targetSum]
  by_cases h : digitSum (TargetSum.base2bDigits (encDigest seed L tree leaf msg c)) = 142
  · simp only [h, ite_true, Id.run_bind, Id.run_pure, sequenceFin_id]
    rfl
  · simp only [h, ite_false]
    rfl

/-! ## The layers, in `Id` -/

/-- Layer `L`'s root above `d`: its key's one-time leaf of `d`, folded up its path, or `none` when
the counter gives no codeword. -/
def layerRoot (seed : PublicParameter) (idx : Index) (sig : SignatureFields) (L : Layer) (d : Digest) :
    Option Digest :=
  (Id.run (Verification.otsLeaf (m := Id) LeanVM.Semantics.keccakF1600 seed L (treeOfIndex L idx)
    (leafOfIndex L idx) d (sig.layers L).counter (sig.layers L).chainValues)).map fun v ↦
      Id.run (Verification.treeFold (m := Id) LeanVM.Semantics.keccakF1600 seed L
        (treeOfIndex L idx) (leafOfIndex L idx) (Verification.layerPath sig L) (layerHeight L) v)

/-- One layer of `verifyLayers`, from the bottom. -/
theorem verifyLayers_succ_id (seed : PublicParameter) (idx : Index) (sig : SignatureFields) {k : Nat}
    (hk : k < layerCount) (x : Digest) :
    Id.run (Verification.verifyLayers (m := Id) LeanVM.Semantics.keccakF1600 seed idx sig (k + 1) x) =
      (layerRoot seed idx sig ⟨layerCount - 1 - k, by omega⟩ x).bind fun r ↦
        if k = 0 then some r
        else Id.run (Verification.verifyLayers (m := Id) LeanVM.Semantics.keccakF1600 seed idx sig k r) := by
  rw [Verification.verifyLayers]
  simp only [hk, ↓reduceDIte]
  simp only [Id.run_bind, layerRoot]
  cases Id.run (Verification.otsLeaf (m := Id) LeanVM.Semantics.keccakF1600 seed
    ⟨layerCount - 1 - k, by omega⟩ _ _ x _ _)
  · rfl
  · simp only [Option.map_some, Option.bind_some]
    split <;> rfl

/-- **The hypertree** is its three layers from the bottom. -/
theorem verifyLayers_id (seed : PublicParameter) (idx : Index) (sig : SignatureFields) (d : Digest) :
    Id.run (Verification.verifyLayers (m := Id) LeanVM.Semantics.keccakF1600 seed idx sig 3 d) =
      ((layerRoot seed idx sig 0 d).bind (layerRoot seed idx sig 1)).bind
        (layerRoot seed idx sig 2) := by
  rw [verifyLayers_succ_id seed idx sig (k := 2) (by decide)]
  simp (config := { decide := true }) only [verifyLayers_succ_id seed idx sig (k := 1) (by decide),
    verifyLayers_succ_id seed idx sig (k := 0) (by decide), Option.bind_assoc, ite_true, ite_false,
    Option.bind_fun_some]
  rfl

/-! ## Verification -/

/-- `verifyLayers_id` at `layerCount`. -/
theorem verifyLayers_layerCount (seed : PublicParameter) (idx : Index) (sig : SignatureFields) (d : Digest) :
    Id.run (Verification.verifyLayers (m := Id) LeanVM.Semantics.keccakF1600 seed idx sig layerCount d) =
      ((layerRoot seed idx sig 0 d).bind (layerRoot seed idx sig 1)).bind
        (layerRoot seed idx sig 2) :=
  verifyLayers_id seed idx sig d

/-- `verifyFields` in `Id`, over any permutation: the comparison of the layers' root with `PK.root`. -/
theorem verify_run (π : LeanVM.Semantics.KeccakState → Id LeanVM.Semantics.KeccakState)
    (pk : _root_.Sphincs.PublicKeyFields) (msg : Message) (sig : SignatureFields) :
    Id.run (Verification.verifyFields (m := Id) π pk msg sig) =
      (match Id.run (Verification.verifyLayers (m := Id) π pk.publicSeed
          (digestIndex (Id.run (Verification.messageDigest (m := Id) π pk sig.randomizer msg))) sig layerCount
          (Id.run (Verification.forsRecover (m := Id) π pk.publicSeed
            (digestIndex (Id.run (Verification.messageDigest (m := Id) π pk sig.randomizer msg)))
            (digestForsLeaves (Id.run (Verification.messageDigest (m := Id) π pk sig.randomizer msg)))
            sig.forsOpening))) with
        | some r => decide (r = pk.root)
        | none => false) := by
  unfold Verification.verifyFields
  simp only [Id.run_bind]
  generalize Id.run (Verification.verifyLayers (m := Id) π _ _ _ layerCount _) = o
  cases o <;> rfl

/-- **`verifyFieldsWithKeccak`**: the digest's index and leaves, the FORS key, the three layers, then
the comparison with `PK.root`. -/
theorem verifyFieldsWithKeccak_eq (pk : _root_.Sphincs.PublicKeyFields) (msg : Message) (sig : SignatureFields) :
    verifyFieldsWithKeccak pk msg sig =
      (match ((layerRoot pk.publicSeed (digestIndex (Id.run (Verification.messageDigest (m := Id)
          LeanVM.Semantics.keccakF1600 pk sig.randomizer msg))) sig 0
          (Id.run (Verification.forsRecover (m := Id) LeanVM.Semantics.keccakF1600 pk.publicSeed
            (digestIndex (Id.run (Verification.messageDigest (m := Id)
              LeanVM.Semantics.keccakF1600 pk sig.randomizer msg)))
            (digestForsLeaves (Id.run (Verification.messageDigest (m := Id)
              LeanVM.Semantics.keccakF1600 pk sig.randomizer msg))) sig.forsOpening))).bind
          (layerRoot pk.publicSeed (digestIndex (Id.run (Verification.messageDigest (m := Id)
            LeanVM.Semantics.keccakF1600 pk sig.randomizer msg))) sig 1)).bind
          (layerRoot pk.publicSeed (digestIndex (Id.run (Verification.messageDigest (m := Id)
            LeanVM.Semantics.keccakF1600 pk sig.randomizer msg))) sig 2) with
        | some r => decide (r = pk.root)
        | none => false) := by
  rw [verifyFieldsWithKeccak, verify_run, verifyLayers_layerCount]

end Native.SphincsVerifier
