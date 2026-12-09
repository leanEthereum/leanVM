module

public import NativeRustcX64.SphincsVerify.Digest.Loop
public import NativeRustcX64.SphincsVerify.Digest.Hash

/-!
# The digest's fields from its first 39 bytes (x86-64)

`digestFields` reads only the first 39 bytes of `hMsg` (`digestFields_take`): `r.digest` is
`digestFields (hDigest r)`, whose index is `digestInt` of the bytes `35 .. 38` (`idx_eq`) and
whose leaves are `leafOf (hDigest r)` (`leaves_bytes`).
-/

namespace NativeRustcX64.SphincsVerifyProof.Digest

open NativeRustc NativeRustc.Sphincs NativeRustcX64.Sym LeanVM.Protocol.KeccakHash Native.Keccak

public section

theorem digestBit_take (d : List UInt8) {p : Nat} (hp : p < 280) :
    digestBit (d.take 39) p = digestBit d p := by
  simp [digestBit, List.getD_eq_getElem?_getD, show p / 8 < 39 by omega]

/-- `digest_fields` reads the first 39 bytes only. -/
theorem digestFields_take (d : List UInt8) : digestFields d = digestFields (d.take 39) := by
  unfold digestFields
  have h1 : slice (d.take 39) 35 3 = slice d 35 3 := by
    simp [slice, List.drop_take, List.take_take]
  have h2 : slice (d.take 39) 38 1 = slice d 38 1 := by
    simp [slice, List.drop_take, List.take_take]
  rw [h1, h2]
  congr 1
  apply List.map_congr_left
  intro c hc
  have hc := List.mem_range.mp hc
  apply List.foldl_ext
  intro v j hj
  have hj := List.mem_range.mp hj
  rw [digestBit_take d (by omega)]

theorem length_hDigest (r : Run) : (hDigest r).length = 39 := by
  simp [hDigest, length_hash]

/-- The digest of the model is the 39 bytes' fields. -/
theorem digest_eq (r : Run) : r.digest = digestFields (hDigest r) := by
  have h : (hMsg r.sig.randomizer r.seed r.pk.root r.msgB).take 39 = hDigest r := by
    simp only [hMsg, hDigest, hIn]
    rw [List.take_append, List.take_of_length_le (by rw [length_hash]; omega), length_hash]
  show digestFields (hMsg r.sig.randomizer r.pk.pkSeed r.pk.root r.msgB) = _
  rw [digestFields_take, ← h]
  rfl


/-- Three bytes of a list. -/
theorem slice_three (H : List UInt8) {k : Nat} (hk : k + 3 ≤ H.length) :
    slice H k 3 = [H.getD k 0, H.getD (k + 1) 0, H.getD (k + 2) 0] := by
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

/-- **The index** from the digest's bytes `35 .. 38`. -/
theorem idx_eq (r : Run) : r.idx =
    digestInt [(hDigest r).getD 35 0, (hDigest r).getD 36 0, (hDigest r).getD 37 0] 18 <<< 8 |||
      digestInt [(hDigest r).getD 38 0] 8 := by
  have hl := length_hDigest r
  show (r.digest).1 = _
  rw [digest_eq, digestFields, slice_three _ (by omega), slice_one _ (by omega)]

/-- **The leaves** are the loop's. -/
theorem leaves_bytes (r : Run) :
    wordsBytes (r.leaves.map Nat.toUInt64) = leavesBytes (hDigest r) 28 := by
  have : r.leaves = (List.range 28).map (leafOf (hDigest r)) := by
    show (r.digest).2 = _
    rw [digest_eq]
    rfl
  rw [this, List.map_map]
  rfl

end

end NativeRustcX64.SphincsVerifyProof.Digest
