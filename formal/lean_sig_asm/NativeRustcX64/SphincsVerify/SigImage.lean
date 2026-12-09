module

public import NativeRustcX64.SphincsVerify.Image
public import NativeRustcX64.SphincsVerify.Epilogue
public import NativeRustc.Sphincs.ParseMem

/-!
# The parsed signature in the frame, piece by piece

`sigImage_eq_bytes`: the parsed signature in memory (`sigImage`) from the raw signature's slices.
`SigParts`: from the bytes of `sigImage (sigOfBytes sb)` at `a`, the layers' chain values and
counters (big-endian bytes reversed) and the paths, each at its offset (`sigParts`).
-/

namespace NativeRustcX64.SphincsVerifyProof

open NativeRustc NativeRustc.Sphincs NativeRustc.Sphincs.ParseMem LeanVM.Protocol.KeccakHash

public section

/-- **The parsed signature in memory**, from the raw signature bytes' slices. -/
theorem sigImage_eq_bytes {sb : List UInt8} (hsb : sb.length = 9930) :
    sigImage (sigOfBytes sb) = ((List.range 28).map (obytesB sb)).flatten ++
      ((lbytesB sb 0 ++ (lbytesB sb 1 ++ lbytesB sb 2)) ++ (pbytesB sb ++ slice sb 0 18)) := by
  have hf : ((sigOfBytes sb).fors.map openingImage).flatten =
      ((List.range 28).map (obytesB sb)).flatten := by
    rw [SigMemBytes.sig_fors, List.map_map]
    refine congrArg List.flatten (List.map_congr_left fun c _ ↦ ?_)
    simp only [Function.comp, openingImage, obytesB]
    rw [flatten_slices]
  have hp : (sigOfBytes sb).paths.flatten = pbytesB sb := by
    simp only [SigMemBytes.sig_paths, show List.range 3 = [0, 1, 2] from rfl, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.flatten_append, pbytesB]
    rw [flatten_slices, flatten_slices, flatten_slices]
    rfl
  have hl : ∀ l, l < 3 → layerImage ⟨be32Of (slice sb (sigLayerOff l) 4),
      (List.range 72).map fun i ↦ slice sb (sigLayerOff l + 4 + 18 * i) 18⟩ =
      lbytesB sb l := fun l hl ↦ by
    have hle : sigLayerOff l + 4 ≤ sb.length := by rw [hsb]; interval_cases l <;> decide
    rw [show layerImage _ = layerMem _ from rfl, layerMem, lbytesB, le32,
      le32_be32Of (slice sb (sigLayerOff l) 4) (length_slice hle)]
    simp only
    rw [flatten_slices]
  have hL : ((sigOfBytes sb).layers.map layerImage).flatten =
      lbytesB sb 0 ++ (lbytesB sb 1 ++ lbytesB sb 2) := by
    simp only [SigMemBytes.sig_layers, show List.range 3 = [0, 1, 2] from rfl, List.map_cons,
      List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
    rw [hl 0 (by decide), hl 1 (by decide), hl 2 (by decide)]
  rw [sigImage, hf, hp, SigMemBytes.sig_randomizer, hL]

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
  ch0 : BytesAt d (a + BitVec.ofNat 64 5544) (slice sb 5566 1296)
  ct0 : BytesAt d (a + BitVec.ofNat 64 6840) (slice sb 5562 4).reverse
  ch1 : BytesAt d (a + BitVec.ofNat 64 6844) (slice sb 7010 1296)
  ct1 : BytesAt d (a + BitVec.ofNat 64 8140) (slice sb 7006 4).reverse
  ch2 : BytesAt d (a + BitVec.ofNat 64 8144) (slice sb 8454 1296)
  ct2 : BytesAt d (a + BitVec.ofNat 64 9440) (slice sb 8450 4).reverse
  p0 : BytesAt d (a + BitVec.ofNat 64 9444) (slice sb 6862 144)
  p1 : BytesAt d (a + BitVec.ofNat 64 9588) (slice sb 8306 144)
  p2 : BytesAt d (a + BitVec.ofNat 64 9732) (slice sb 9750 180)

theorem sigParts {d : DataMem} {a : BitVec 64} {sb : List UInt8} (hsb : sb.length = 9930)
    (h : BytesAt d a (sigImage (sigOfBytes sb))) : SigParts d a sb := by
  rw [sigImage_eq_bytes hsb] at h
  simp only [lbytesB, pbytesB, List.append_assoc, sigLayerOff] at h
  have ls : ∀ k n, k + n ≤ 9930 → (slice sb k n).length = n :=
    fun _ _ hk ↦ length_slice (by rw [hsb]; exact hk)
  have lr : ∀ k, k + 4 ≤ 9930 → (slice sb k 4).reverse.length = 4 :=
    fun k hk ↦ by rw [List.length_reverse, ls k 4 hk]
  have lo : (((List.range 28).map (obytesB sb)).flatten).length = 5544 := by
    rw [length_openingsB hsb le_rfl]
  obtain ⟨-, h⟩ := bytesAt_split h
  rw [lo] at h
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
  obtain ⟨k2, h⟩ := bytesAt_split h
  rw [lr _ (by decide), Sym.addr_add] at h
  obtain ⟨q0, h⟩ := bytesAt_split h
  rw [ls _ _ (by decide), Sym.addr_add] at h
  obtain ⟨q1, h⟩ := bytesAt_split h
  rw [ls _ _ (by decide), Sym.addr_add] at h
  obtain ⟨q2, -⟩ := bytesAt_split h
  exact ⟨c0, k0, c1, k1, c2, k2, q0, q1, q2⟩

end

end NativeRustcX64.SphincsVerifyProof
