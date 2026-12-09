module

public import NativeRustcX64.SphincsVerify.Basic

/-!
# The parsed signature image's length

The image of `Run.sig` has the signature's `9930` bytes (`length_sigImage`).
-/

namespace NativeRustcX64.SphincsVerifyProof.Digest

open NativeRustc NativeRustc.Sphincs

@[expose] public section

/-- The bytes of lists of one length. -/
theorem length_flatten_of (l : List (List UInt8)) (n : Nat) (h : ∀ x ∈ l, x.length = n) :
    l.flatten.length = l.length * n := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatten_cons, List.length_append, List.length_cons]
    rw [h a (by simp), ih fun x hx ↦ h x (by simp [hx]), Nat.add_mul, Nat.one_mul]
    omega

/-- **The parsed signature image has `9930` bytes.** -/
theorem length_sigImage (r : Run) : (sigImage r.sig).length = 9930 := by
  have hsl : ∀ o n, o + n ≤ 9930 → (slice r.sigB o n).length = n := by
    intro o n h
    simp only [slice, List.length_take, List.length_drop, r.hsig]
    omega
  have hopen : ∀ x ∈ (List.range 28).map (fun c ↦ openingImage
      ⟨slice r.sigB (18 + 198 * c) 18,
        (List.range 10).map fun z ↦ slice r.sigB (36 + 198 * c + 18 * z) 18⟩), x.length = 198 := by
    intro x hx
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
    have hc := List.mem_range.mp hc
    simp only [openingImage, List.length_append]
    rw [length_flatten_of _ 18 fun x hx ↦ by
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
      have := List.mem_range.mp hz
      exact hsl _ _ (by omega), hsl _ _ (by omega)]
    simp
  have hlayer : ∀ x ∈ (List.range 3).map (fun l ↦ layerImage
      ⟨be32Of (slice r.sigB (sigLayerOff l) 4),
        (List.range 72).map fun i ↦ slice r.sigB (sigLayerOff l + 4 + 18 * i) 18⟩), x.length = 1300 := by
    intro x hx
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hx
    have hl := List.mem_range.mp hl
    simp only [layerImage, List.length_append, leWord32, be32, List.length_reverse, List.length_cons,
      List.length_nil]
    rw [length_flatten_of _ 18 fun x hx ↦ by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
      have := List.mem_range.mp hi
      exact hsl _ _ (by interval_cases l <;> simp [sigLayerOff] <;> omega)]
    simp
  have hpath : ∀ x ∈ (List.range 3).flatMap (fun l ↦ (List.range (layerHeights.getD l 0)).map fun z ↦
      slice r.sigB (sigLayerOff l + 1300 + 18 * z) 18), x.length = 18 := by
    intro x hx
    obtain ⟨l, hl, hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
    have hl := List.mem_range.mp hl
    have hz := List.mem_range.mp hz
    exact hsl _ _ (by interval_cases l <;> simp [sigLayerOff, layerHeights] at hz ⊢ <;> omega)
  simp only [sigImage, Run.sig, Signature.fromBytes, List.length_append]
  simp only [List.map_map, Function.comp_def]
  rw [length_flatten_of _ 198 hopen, length_flatten_of _ 1300 hlayer, length_flatten_of _ 18 hpath,
    hsl _ _ (by omega)]
  simp [List.range_succ, layerHeights]

end

end NativeRustcX64.SphincsVerifyProof.Digest
