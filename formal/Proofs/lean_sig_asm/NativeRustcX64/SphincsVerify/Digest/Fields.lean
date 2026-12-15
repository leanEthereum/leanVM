module

public import NativeRustcX64.SphincsVerify.Digest.Hash
public import NativeRustcX64.SphincsVerify.Digest.IndexValue
import Mathlib.Tactic.IntervalCases

/-!
# The digest's fields from its bytes (x86-64)

`r.digest` is `digestFields (hdigest r)`: its index is `digestInt` of the bytes `22 .. 25` and `26`
(`idx_eq`), its leaves are `leafOf (hdigest r)` (`leaves_bytes`).
-/

namespace NativeRustcX64.SphincsVerifyProof.Digest

open NativeRustc NativeRustc.Sphincs NativeRustcX64.Sym LeanVM.Protocol.KeccakHash Native.Keccak

public section

/-- Four bytes of a list. -/
theorem slice_four (H : List UInt8) {k : Nat} (hk : k + 4 ≤ H.length) :
    slice H k 4 = [H.getD k 0, H.getD (k + 1) 0, H.getD (k + 2) 0, H.getD (k + 3) 0] := by
  apply List.ext_getElem (by simp [slice]; omega)
  intro i h1 h2
  simp only [List.length_cons, List.length_nil] at h2
  interval_cases i <;> simp [slice, List.getD_eq_getElem?_getD] <;>
    rw [List.getElem?_eq_getElem (by omega), Option.getD_some]

/-- One byte of a list. -/
theorem slice_one (H : List UInt8) {k : Nat} (hk : k + 1 ≤ H.length) :
    slice H k 1 = [H.getD k 0] := by
  apply List.ext_getElem (by simp [slice]; omega)
  intro i h1 h2
  simp only [List.length_cons, List.length_nil] at h2
  interval_cases i
  simp [slice, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : k < H.length)]

/-- **The index** from the digest's bytes `22 .. 26`. -/
theorem idx_eq (r : Run) : r.idx =
    digestInt [(hdigest r).getD 22 0, (hdigest r).getD 23 0, (hdigest r).getD 24 0,
      (hdigest r).getD 25 0] 25 <<< 5 ||| digestInt [(hdigest r).getD 26 0] 5 := by
  have hl := length_hdigest r
  show (digestFields (hdigest r)).1 = _
  rw [digestFields, slice_four _ (by omega), slice_one _ (by omega)]

/-- **The leaves** are the loop's. -/
theorem leaves_bytes (r : Run) :
    wordsBytes (r.leaves.map Nat.toUInt64) = leavesBytes (hdigest r) 17 := by
  have : r.leaves = (List.range 17).map (leafOf (hdigest r)) := rfl
  rw [this, List.map_map]
  rfl

end

end NativeRustcX64.SphincsVerifyProof.Digest
