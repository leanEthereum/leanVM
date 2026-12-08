/-
  LeanVM.Guest.B1.Sig.SphVerify

  leanSPHINCS's verification, stage by stage: the statement's `verifyFields` from the digest, the
  FORS key, the three layers' one-time leaves and the top root.
-/

module

public import Statement.LeanSphincs
import Sphincs.Codec

/-!
# Verification by stages

`verifyFields_of_stages`: when the three layers' one-time leaves exist, each layer signing what
the one below gives (the FORS key at the bottom), and the top layer's root is `PK.root`,
`verifyWithKeccak` accepts.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Semantics

@[expose] public section

/-- **The walk up the hypertree**, from the leaves the three layers' one-time signatures give. -/
theorem verifyLayers_three (seed : Sphincs.PublicParameter) (idx : Sphincs.Index)
    (sig : Sphincs.SignatureFields) (k : Sphincs.Digest) {v0 v1 v2 : Sphincs.Digest}
    (h0 : Sphincs.Verification.otsLeaf (m := Id) keccakF1600 seed (0 : Sphincs.Layer)
      (Sphincs.treeOfIndex (0 : Sphincs.Layer) idx) (Sphincs.leafOfIndex (0 : Sphincs.Layer) idx) k
      (sig.layers ⟨Sphincs.layerCount - 1 - 2, by decide⟩).counter
      (sig.layers ⟨Sphincs.layerCount - 1 - 2, by decide⟩).chainValues = some v0)
    (h1 : Sphincs.Verification.otsLeaf (m := Id) keccakF1600 seed (1 : Sphincs.Layer)
      (Sphincs.treeOfIndex (1 : Sphincs.Layer) idx) (Sphincs.leafOfIndex (1 : Sphincs.Layer) idx)
      (Sphincs.Verification.treeFold (m := Id) keccakF1600 seed (0 : Sphincs.Layer) (Sphincs.treeOfIndex (0 : Sphincs.Layer) idx)
        (Sphincs.leafOfIndex (0 : Sphincs.Layer) idx) (Sphincs.Verification.layerPath sig (0 : Sphincs.Layer))
        (Sphincs.layerHeight (0 : Sphincs.Layer)) v0)
      (sig.layers ⟨Sphincs.layerCount - 1 - 1, by decide⟩).counter
      (sig.layers ⟨Sphincs.layerCount - 1 - 1, by decide⟩).chainValues = some v1)
    (h2 : Sphincs.Verification.otsLeaf (m := Id) keccakF1600 seed (2 : Sphincs.Layer)
      (Sphincs.treeOfIndex (2 : Sphincs.Layer) idx) (Sphincs.leafOfIndex (2 : Sphincs.Layer) idx)
      (Sphincs.Verification.treeFold (m := Id) keccakF1600 seed (1 : Sphincs.Layer) (Sphincs.treeOfIndex (1 : Sphincs.Layer) idx)
        (Sphincs.leafOfIndex (1 : Sphincs.Layer) idx) (Sphincs.Verification.layerPath sig (1 : Sphincs.Layer))
        (Sphincs.layerHeight (1 : Sphincs.Layer)) v1)
      (sig.layers ⟨Sphincs.layerCount - 1 - 0, by decide⟩).counter
      (sig.layers ⟨Sphincs.layerCount - 1 - 0, by decide⟩).chainValues = some v2) :
    Sphincs.Verification.verifyLayers (m := Id) keccakF1600 seed idx sig 3 k =
      some (Sphincs.Verification.treeFold (m := Id) keccakF1600 seed (2 : Sphincs.Layer)
        (Sphincs.treeOfIndex (2 : Sphincs.Layer) idx) (Sphincs.leafOfIndex (2 : Sphincs.Layer) idx)
        (Sphincs.Verification.layerPath sig (2 : Sphincs.Layer)) (Sphincs.layerHeight (2 : Sphincs.Layer)) v2) := by
  have l2 : 2 < Sphincs.layerCount := by decide
  have l1 : 1 < Sphincs.layerCount := by decide
  have l0 : 0 < Sphincs.layerCount := by decide
  have e0 : ∀ p, (⟨Sphincs.layerCount - 1 - 2, p⟩ : Sphincs.Layer) = 0 := fun _ => rfl
  have e1 : ∀ p, (⟨Sphincs.layerCount - 1 - 1, p⟩ : Sphincs.Layer) = 1 := fun _ => rfl
  have e2 : ∀ p, (⟨Sphincs.layerCount - 1 - 0, p⟩ : Sphincs.Layer) = 2 := fun _ => rfl
  simp only [Sphincs.Verification.verifyLayers, l2, l1, l0, ↓reduceDIte, e0, e1, e2]
  have hb : ∀ {α β : Type} (x : Id α) (f : α → Id β), x >>= f = f x := fun _ _ => rfl
  simp only [h0, hb]
  simp only [h1]
  simp only [h2]
  rfl

/-- **`Ver` accepts**, from its stages: the digest, the walk up the hypertree from the FORS key, and
its top root `PK.root`. -/
theorem verifyWithKeccak_of_stages (pkf : Sphincs.PublicKeyFields) (msg : HashSig.Message)
    (sig : Sphincs.SignatureFields) {D : Sphincs.MessageDigest}
    (hD : Sphincs.Verification.messageDigest (m := Id) keccakF1600 pkf sig.randomizer msg = D)
    {r : Sphincs.Digest}
    (hr : Sphincs.Verification.verifyLayers (m := Id) keccakF1600 pkf.publicSeed (Sphincs.digestIndex D) sig 3
      (Sphincs.Verification.forsRecover (m := Id) keccakF1600 pkf.publicSeed (Sphincs.digestIndex D)
        (Sphincs.digestForsLeaves D) sig.forsOpening) = some r)
    (hroot : r = pkf.root) :
    Sphincs.verifyWithKeccak pkf.toPublicKey msg sig.toSignature = true := by
  have hb : ∀ {α β : Type} (x : Id α) (f : α → Id β), x >>= f = f x := fun _ _ => rfl
  unfold Sphincs.verifyWithKeccak
  rw [Sphincs.Verification.verify_toPublicKey, Sphincs.SignatureFields.toSignature_fields]
  unfold Sphincs.Verification.verifyFields
  have h3 : Sphincs.layerCount = 3 := rfl
  simp only [hb, hD, h3, hr, hroot]
  simp

end
end LeanVM.Guest.B1.Sig
