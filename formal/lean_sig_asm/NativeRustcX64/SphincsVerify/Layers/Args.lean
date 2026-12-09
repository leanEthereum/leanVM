module

public import NativeRustcX64.SphincsVerify.Layers.Tag
public import NativeRustcX64.SphincsVerify.SigImage

/-!
# The callees' arguments as the model's

`digestsOfMem_eq`: the digests a callee reads from memory are the slices of the signature's bytes;
`layer_view`: the signature's layers and paths in the model's shape; `bytesOf_take`.
-/

namespace NativeRustcX64.SphincsVerifyProof.Layers

open NativeRustc NativeRustc.Sphincs NativeRustcX64.Sym NativeRustcX64.SphincsVerifyProof.Parse
  LeanVM.Protocol.KeccakHash

public section

theorem slice_slice (S : List UInt8) (b k n m : Nat) (h : k + m ≤ n) :
    slice (slice S b n) k m = slice S (b + k) m := by
  simp only [slice, List.drop_take, List.take_take, List.drop_drop]
  congr 1
  omega

/-- The first `n` bytes of a byte string in memory. -/
theorem bytesOf_take {d : DataMem} {a : BitVec 64} {bs : List UInt8} (h : BytesAt d a bs) (n : Nat)
    (hn : n ≤ bs.length) : bytesOf d a n = bs.take n := by
  have := h.bytesOf
  rw [← this]
  apply List.ext_getElem (by simp [bytesOf]; omega)
  intro i h1 h2
  simp [bytesOf]

/-- **The digests a callee reads** are the signature's slices. -/
theorem digestsOfMem_eq {d : DataMem} {p : BitVec 64} {S : List UInt8} {b n : Nat}
    (hS : b + 18 * n ≤ S.length) (h : BytesAt d p (slice S b (18 * n))) :
    digestsOfMem d p n = (List.range n).map fun i ↦ slice S (b + 18 * i) 18 := by
  unfold digestsOfMem
  refine List.map_congr_left fun i hi ↦ ?_
  have hi' : i < n := List.mem_range.mp hi
  have hl : (slice S b (18 * n)).length = 18 * n := length_slice hS
  have h1 := bytesAt_slice h (18 * i) 18 (by omega)
  have e : ((slice S b (18 * n)).drop (18 * i)).take 18 = slice S (b + 18 * i) 18 :=
    slice_slice S b (18 * i) (18 * n) 18 (by omega)
  rw [e] at h1
  have h2 := h1.bytesOf
  rwa [length_slice (by omega)] at h2

end

end NativeRustcX64.SphincsVerifyProof.Layers
