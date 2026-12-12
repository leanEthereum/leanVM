module

public import NativeRustcX64.SphincsVerify.Image
public import NativeRustcX64.SphincsVerify.Epilogue
public import NativeRustc.Sphincs.ParseMem

/-!
# The parsed signature in the frame, piece by piece

`SigParts`: from the bytes of `sigImage (sigOfBytes sb)` at `a`, the layers' chain values and
counters (big-endian bytes reversed) and the paths, each at its offset (`sigParts`).
-/

namespace NativeRustcX64.SphincsVerifyProof

open NativeRustc NativeRustc.Sphincs NativeRustc.Sphincs.ParseMem LeanVM.Protocol.KeccakHash

public section

/-- The first part of a byte string in memory, and the rest after it. -/
theorem bytesAt_split {d : DataMem} {a : BitVec 64} {xs ys : List UInt8}
    (h : BytesAt d a (xs ++ ys)) : BytesAt d a xs ∧ BytesAt d (a + BitVec.ofNat 64 xs.length) ys := by
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · have := h i (by simp; omega)
    rwa [List.getElem_append_left hi] at this
  · have := h (xs.length + i) (by simp; omega)
    simpa [Sym.addr_add] using this

/-- **The layers' chain values and counters, the paths**, each at its offset from `a`. -/
structure SigParts (d : DataMem) (a : BitVec 64) (sb : List UInt8) : Prop where
  p0 : BytesAt d (a + BitVec.ofNat 64 3168) (slice sb 3838 90)
  p1 : BytesAt d (a + BitVec.ofNat 64 3258) (slice sb 4580 90)
  p2 : BytesAt d (a + BitVec.ofNat 64 3348) (slice sb 5322 324)
  ch0 : BytesAt d (a + BitVec.ofNat 64 3672) (slice sb 3190 648)
  ct0 : BytesAt d (a + BitVec.ofNat 64 4320) (slice sb 3186 4).reverse
  ch1 : BytesAt d (a + BitVec.ofNat 64 4324) (slice sb 3932 648)
  ct1 : BytesAt d (a + BitVec.ofNat 64 4972) (slice sb 3928 4).reverse
  ch2 : BytesAt d (a + BitVec.ofNat 64 4976) (slice sb 4674 648)
  ct2 : BytesAt d (a + BitVec.ofNat 64 5624) (slice sb 4670 4).reverse

theorem sigParts {d : DataMem} {a : BitVec 64} {sb : List UInt8} (hsb : sb.length = 5646)
    (h : BytesAt d a (sigImage (sigOfBytes sb))) : SigParts d a sb := by
  rw [show sigImage (sigOfBytes sb) = _ from sigMem_eq_bytes hsb] at h
  simp only [lbytesB, pbytesB, List.append_assoc, sigLayerOff] at h
  have ls : ∀ k n, k + n ≤ 5646 → (slice sb k n).length = n :=
    fun _ _ hk ↦ length_slice (by rw [hsb]; exact hk)
  have lr : ∀ k, k + 4 ≤ 5646 → (slice sb k 4).reverse.length = 4 :=
    fun k hk ↦ by rw [List.length_reverse, ls k 4 hk]
  have lo : (((List.range 16).map (obytesB sb)).flatten).length = 3168 := by
    rw [length_openingsB hsb le_rfl]
  obtain ⟨-, h⟩ := bytesAt_split h
  rw [lo] at h
  obtain ⟨q0, h⟩ := bytesAt_split h
  rw [ls _ _ (by decide), Sym.addr_add] at h
  obtain ⟨q1, h⟩ := bytesAt_split h
  rw [ls _ _ (by decide), Sym.addr_add] at h
  obtain ⟨q2, h⟩ := bytesAt_split h
  rw [ls _ _ (by decide), Sym.addr_add] at h
  obtain ⟨c0, h⟩ := bytesAt_split h
  rw [ls _ _ (by decide), Sym.addr_add] at h
  obtain ⟨k0, h⟩ := bytesAt_split h
  rw [lr _ (by decide), Sym.addr_add] at h
  obtain ⟨c1, h⟩ := bytesAt_split h
  rw [ls _ _ (by decide), Sym.addr_add] at h
  obtain ⟨k1, h⟩ := bytesAt_split h
  rw [lr _ (by decide), Sym.addr_add] at h
  obtain ⟨c2, h⟩ := bytesAt_split h
  rw [ls _ _ (by decide), Sym.addr_add] at h
  obtain ⟨k2, -⟩ := bytesAt_split h
  exact ⟨q0, q1, q2, c0, k0, c1, k1, c2, k2⟩

end

end NativeRustcX64.SphincsVerifyProof
