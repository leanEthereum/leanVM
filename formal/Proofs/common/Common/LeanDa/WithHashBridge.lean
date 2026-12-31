module

public import Common.LeanDa.WithHash
import Common.Lanes

/-!
# The statement's LeanDA is the hash-parameter form, the hash over the permutation

The statement's LeanDA hashes with SHAKE256-320 over the permutation it is given
(`LeanPcs.shake256_320With`) to leanPCS's digests; Benedikt Wagner's framework and its proofs take
the hash as a parameter of its own (`Common.LeanDa.WithHash`), answering `40` bytes. Each statement
definition, its digests read as bytes (`Digest320.toRootBytes`, injective), is the hash-parameter
one with the hash SHAKE256-320 over the permutation (`hashOver π`), by unfolding, and by induction
for the recursive one (`merkleRoot_eq`).

This module comes from the instantiation of Benedikt Wagner's framework for erasure code
commitments (https://github.com/b-wagn/fv-pq-da) with LeanDA.
-/

@[expose] public section

namespace LeanDa

open LeanVM.Semantics (KeccakState)
open LeanPcs (Digest320 digestBytes)

theorem toRootBytes_toList (d : Digest320) : d.toRootBytes.toList = digestBytes d := by
  simp [Digest320.toRootBytes, Vector.toList]

theorem digestOfBytes_toRootBytes (d : Digest320) : LeanPcs.digestOfBytes d.toRootBytes.toList = d := by
  refine Vector.ext fun i hi ↦ ?_
  have hd : d.toRootBytes.toList = LeanVM.RpmVcv.lanesBytes d.toList := by
    simp [Digest320.toRootBytes, digestBytes, LeanVM.RpmVcv.lanesBytes, Vector.toList]
  simp only [LeanPcs.digestOfBytes, Vector.getElem_ofFn]
  rw [hd, LeanVM.RpmVcv.leLane_lanesBytes _ _ (by simpa using hi), Vector.getElem_toList]

theorem toRootBytes_injective : Function.Injective Digest320.toRootBytes := fun a b h ↦ by
  rw [← digestOfBytes_toRootBytes a, h, digestOfBytes_toRootBytes]

/-! ## The commitment over a pure permutation -/

section Pure

variable (π : KeccakState → KeccakState)

theorem hashOver_eq (bytes : List UInt8) :
    hashOver π bytes = (shakeOver π bytes).toRootBytes := rfl

/-- **The Merkle root over `π`** of depth `d`, as bytes, is `merkleRootWithHash` of `hashOver π` on
the leaves' bytes. -/
theorem merkleRoot_eq : ∀ (d : Nat) (f : Nat → Digest320),
    (merkleRoot π d f).toRootBytes =
      merkleRootWithHash (hashOver π) d fun i ↦ (f i).toRootBytes
  | 0, _ => rfl
  | d + 1, f => by
    have h := merkleRoot_eq d fun i ↦
      shakeOver π (digestBytes (f (2 * i)) ++ digestBytes (f (2 * i + 1)))
    refine h.trans ?_
    simp only [merkleRootWithHash]
    congr 1

theorem blobRoot_id {r : Nat} (c : Fin (r * 128) → Cell) (i : Nat) :
    (blobRoot π c i).toRootBytes = blobRootWithHash (hashOver π) c i :=
  merkleRoot_eq π 7 _

theorem commitCells_eq_withHash {r : Nat} (c : Fin (r * 128) → Cell) :
    (commitCells π c).toRootBytes = commitCellsWithHash (hashOver π) c := by
  have h := merkleRoot_eq π logMaxRows (blobRoot π c)
  rw [funext (blobRoot_id π c)] at h
  simp only [commitCellsWithHash, ← h, toRootBytes_toList, hashOver_eq]
  rfl

end Pure

end LeanDa

end
