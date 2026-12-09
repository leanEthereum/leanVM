module

public import NativeRustcArm.SphincsVerify.Calls

/-!
# The parsed signature's pieces

The lengths of the pieces of `Inputs` (`length_forsMem`, `length_layerBytes`, `length_pathsMem`,
`length_randomizer`), layer `l`'s chain values and counter (`digests_layer`, `counter_layer`)
and the path nodes (`digests_paths`) read from the bytes in memory.
-/

namespace NativeRustcArm.SphincsVerifyProof

open NativeRustc NativeRustc.Sphincs

public section

theorem length_slice' {b : List UInt8} {off len : Nat} (h : off + len ≤ b.length) :
    (slice b off len).length = len := by
  simp only [slice, List.length_take, List.length_drop]
  omega

theorem length_flatten_uniform' {α : Type} {n : Nat} :
    ∀ (L : List (List α)), (∀ x ∈ L, x.length = n) → L.flatten.length = n * L.length
  | [], _ => by simp
  | x :: L, h => by
    rw [List.flatten_cons, List.length_append, h x List.mem_cons_self,
      length_flatten_uniform' L fun y hy ↦ h y (List.mem_cons_of_mem _ hy), List.length_cons,
      Nat.mul_succ]
    omega

theorem drop_take_append_left' {α : Type} (x y : List α) {k m : Nat} (h : k + m ≤ x.length) :
    ((x ++ y).drop k).take m = (x.drop k).take m := by
  rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]

/-- **Bytes `k .. k + m` of chunk `i`** of a flattened list of `n`-byte chunks. -/
theorem drop_take_flatten' {α : Type} {n : Nat} :
    ∀ (L : List (List α)), (∀ x ∈ L, x.length = n) → ∀ {i k m : Nat} (hi : i < L.length),
      k + m ≤ n → (L.flatten.drop (n * i + k)).take m = (L[i].drop k).take m
  | [], _, _, _, _, hi, _ => absurd hi (by simp)
  | x :: L, h, 0, k, m, _, hkm => by
    rw [List.flatten_cons, Nat.mul_zero, Nat.zero_add,
      drop_take_append_left' _ _ (by rw [h x List.mem_cons_self]; omega)]
    rfl
  | x :: L, h, i + 1, k, m, hi, hkm => by
    rw [List.flatten_cons, show n * (i + 1) + k = x.length + (n * i + k) by
      rw [h x List.mem_cons_self, Nat.mul_succ]; omega, List.drop_length_add_append,
      drop_take_flatten' L (fun y hy ↦ h y (List.mem_cons_of_mem _ hy)) (by simpa using hi) hkm]
    rfl

theorem length_flatten_map {α β : Type} {n : Nat} (L : List α) (f : α → List β)
    (h : ∀ x ∈ L, (f x).length = n) : (L.map f).flatten.length = n * L.length := by
  induction L with
  | nil => simp
  | cons x L ih =>
    rw [List.map_cons, List.flatten_cons, List.length_append, h x List.mem_cons_self,
      ih fun y hy ↦ h y (List.mem_cons_of_mem _ hy), List.length_cons, Nat.mul_succ]
    omega

namespace Run

variable (r : Run)

theorem slice_length {off len : Nat} (h : off + len ≤ 9930) : (slice r.sigBytes off len).length = len :=
  by
  have := r.hsig
  exact length_slice' (by omega)

theorem length_forsMem : r.forsMem.length = 5544 := by
  unfold forsMem sig Signature.fromBytes
  simp only
  rw [List.map_map, length_flatten_map (n := 198)]
  · simp
  · intro c hc
    rw [List.mem_range] at hc
    simp only [Function.comp, openingMem, List.length_append]
    rw [r.slice_length (by omega)]
    rw [length_flatten_map (n := 18) _ _ (by
      intro z hz
      rw [List.mem_range] at hz
      exact r.slice_length (by omega))]
    simp

theorem length_randomizer : r.sig.randomizer.length = 18 :=
  r.slice_length (by omega)

theorem layerSig_eq {l : Nat} (hl : l < 3) : r.layerSig l =
    ⟨be32Of (slice r.sigBytes (sigLayerOff l) 4),
      (List.range 72).map fun i ↦ slice r.sigBytes (sigLayerOff l + 4 + 18 * i) 18⟩ := by
  unfold layerSig sig Signature.fromBytes
  simp only
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hl]
  rfl

theorem length_wots {l : Nat} (hl : l < 3) : (r.layerSig l).wots.length = 72 := by
  rw [r.layerSig_eq hl]
  simp

theorem length_wots_mem {l : Nat} (hl : l < 3) : ∀ x ∈ (r.layerSig l).wots, x.length = 18 := by
  rw [r.layerSig_eq hl]
  intro x hx
  simp only [List.mem_map, List.mem_range] at hx
  obtain ⟨i, hi, rfl⟩ := hx
  apply r.slice_length
  interval_cases l <;> simp [sigLayerOff] <;> omega

theorem length_layerBytes {l : Nat} (hl : l < 3) : (r.layerBytes l).length = 1300 := by
  unfold layerBytes layerMem
  rw [List.length_append, length_flatten_uniform' _ (r.length_wots_mem hl), r.length_wots hl]
  simp [le32, be32]

theorem paths_mem : ∀ x ∈ r.sig.paths, x.length = 18 := by
  intro x hx
  unfold sig Signature.fromBytes at hx
  simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hx
  obtain ⟨l, hl, z, hz, rfl⟩ := hx
  apply r.slice_length
  interval_cases l <;> simp [sigLayerOff, layerHeights] at hz ⊢ <;> omega

theorem length_paths : r.sig.paths.length = 26 := by
  unfold sig Signature.fromBytes
  simp [List.range_succ, layerHeights]

theorem length_pathsMem : r.pathsMem.length = 468 := by
  unfold pathsMem
  rw [length_flatten_uniform' _ r.paths_mem, r.length_paths]

end Run

/-- `n` bytes from byte `k` of bytes in memory. -/
theorem bytesAt_slice {d : DataMem} {a : BitVec 64} {bs : List UInt8} (h : BytesAt d a bs)
    (k n : Nat) (hk : k + n ≤ bs.length) :
    BytesAt d (a + BitVec.ofNat 64 k) ((bs.drop k).take n) := by
  intro i hi
  simp only [List.length_take, List.length_drop] at hi
  rw [Sym.addr_add, h (k + i) (by omega)]
  simp [List.getElem_take, List.getElem_drop]

/-- The bytes of the first part of bytes in memory. -/
theorem bytesAt_append_left {d : DataMem} {a : BitVec 64} {xs ys : List UInt8}
    (h : BytesAt d a (xs ++ ys)) : BytesAt d a xs := fun i hi ↦ by
  rw [h i (by simp; omega), List.getElem_append_left hi]

/-- The bytes of the second part of bytes in memory. -/
theorem bytesAt_append_right {d : DataMem} {a : BitVec 64} {xs ys : List UInt8}
    (h : BytesAt d a (xs ++ ys)) : BytesAt d (a + BitVec.ofNat 64 xs.length) ys := fun i hi ↦ by
  rw [Sym.addr_add, h (xs.length + i) (by simp; omega), List.getElem_append_right (by omega)]
  simp

/-- **A run of `n` digests in memory** is `digestsOfMem`. -/
theorem digestsOfMem_of_bytesAt {d : DataMem} {a : BitVec 64} {L : List (List UInt8)} {n : Nat}
    (hu : ∀ x ∈ L, x.length = 18) (hn : L.length = n) (h : BytesAt d a L.flatten) :
    digestsOfMem d a n = L := by
  apply List.ext_getElem (by simp [digestsOfMem, hn])
  intro i h1 h2
  simp only [digestsOfMem, List.getElem_map, List.getElem_range]
  have hi : i < L.length := h2
  have hs := bytesAt_slice h (18 * i) 18 (by
    rw [length_flatten_uniform' L hu]; omega)
  have hd := drop_take_flatten' L hu hi (k := 0) (m := 18) (by omega)
  rw [Nat.add_zero] at hd
  rw [hd, List.drop_zero, List.take_of_length_le (by rw [hu _ (List.getElem_mem _)])] at hs
  have := bytesOf_of_bytesAt hs
  rw [hu _ (List.getElem_mem _)] at this
  exact this

end

end NativeRustcArm.SphincsVerifyProof
