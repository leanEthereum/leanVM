/-
  LeanVM.Facts.DigestBytes

  A DA root's bytes (`bytesOfRoot`) read back as the root (`LeanPcs.digestOfBytes`).
-/

module

public import Spec.Aggregate.Verifier
import LeanVM.Protocol.LeanPcs.OpenPruned

public section

namespace LeanVM.Aggregate

/-- A DA root's bytes read back as the root. -/
theorem digestOfBytes_bytesOfRoot (root : LeanPcs.Digest320) :
    LeanPcs.digestOfBytes (bytesOfRoot root).toList = root := by
  have h : (bytesOfRoot root).toList = LeanPcs.digestBytes root := by
    apply List.ext_getElem (by simp [LeanPcs.digestBytes_length])
    intro i h1 h2
    simp [bytesOfRoot, List.getD_eq_getElem?_getD, h2]
  rw [h, LeanPcs.digestOfBytes_digestBytes]

end LeanVM.Aggregate
