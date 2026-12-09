module

public import NativeRustcX64.SphincsVerify.Fors.TreeSpec
public import NativeRustc.Sphincs.SigMem

/-!
# The FORS region's model (x86-64)

Lengths of the model's pieces: `th` and the FORS roots (`Run.length_forsRoot`,
`Run.length_forsRoots`: the 504 bytes at `11408` for 28), the parsed signature's image
(`length_sigImage`), and the FORS key as `th` of the roots (`Run.forsPk_eq`).
-/

namespace NativeRustcX64.SphincsVerifyProof

open NativeRustc NativeRustc.Keccak NativeRustc.Sphincs LeanVM.Protocol.KeccakHash

@[expose] public section

namespace Run

variable (r : Run)

end Run

theorem length_slice' {b : List UInt8} (hb : b.length = 9930) {off len : Nat} (h : off + len ≤ 9930) :
    (slice b off len).length = len := by
  simp only [slice, List.length_take, List.length_drop]
  omega

/-- **The parsed signature's image** is 9930 bytes. -/
theorem length_sigImage {b : List UInt8} (hb : b.length = 9930) :
    (sigImage (Signature.fromBytes b)).length = 9930 := by
  have hf : ((Signature.fromBytes b).fors.map openingImage).flatten.length = 198 * 28 := by
    rw [length_flatten_uniform (n := 198) _ ?_]
    · simp [Signature.fromBytes]
    · intro x hx
      simp only [Signature.fromBytes, List.mem_map, List.mem_range] at hx
      obtain ⟨_, ⟨c, hc, rfl⟩, rfl⟩ := hx
      simp only [openingImage, List.length_append]
      rw [length_flatten_uniform (n := 18) _ ?_, length_slice' hb (by omega)]
      · simp
      · intro y hy
        simp only [List.mem_map, List.mem_range] at hy
        obtain ⟨z, hz, rfl⟩ := hy
        exact length_slice' hb (by omega)
  have hl : ((Signature.fromBytes b).layers.map layerImage).flatten.length = 1300 * 3 := by
    rw [length_flatten_uniform (n := 1300) _ ?_]
    · simp [Signature.fromBytes]
    · intro x hx
      simp only [Signature.fromBytes, List.mem_map, List.mem_range] at hx
      obtain ⟨_, ⟨l, hl, rfl⟩, rfl⟩ := hx
      simp only [layerImage, List.length_append]
      rw [length_flatten_uniform (n := 18) _ ?_]
      · simp [leWord32, be32]
      · intro y hy
        simp only [List.mem_map, List.mem_range] at hy
        obtain ⟨i, hi, rfl⟩ := hy
        refine length_slice' hb ?_
        have : l < 3 := hl
        interval_cases l <;> simp [sigLayerOff] <;> omega
  have hp : (Signature.fromBytes b).paths.flatten.length = 468 := by
    rw [length_flatten_uniform (n := 18) _ ?_]
    · simp [Signature.fromBytes, layerHeights]
      decide
    · intro y hy
      simp only [Signature.fromBytes, List.mem_flatMap, List.mem_map, List.mem_range] at hy
      obtain ⟨l, hl, z, hz, rfl⟩ := hy
      refine length_slice' hb ?_
      have : l < 3 := hl
      interval_cases l <;> simp [sigLayerOff, layerHeights] at hz ⊢ <;> omega
  have hr : (Signature.fromBytes b).randomizer.length = 18 := length_slice' hb (by omega)
  simp only [sigImage, List.length_append, hf, hl, hp, hr]

theorem length_th (seed adrs m : List UInt8) : (th seed adrs m).length = 18 := by
  have h : (hashBytes (seed ++ adrs ++ m)).length = 32 := by
    simp [hashBytes, digestBytes, NativeRustc.length_wordBytes, List.length_flatMap]
  rw [th, List.length_take, h]; rfl

theorem length_foldl_th {f : List UInt8 → Nat → List UInt8} (hf : ∀ c z, (f c z).length = 18) :
    ∀ (l : List Nat) (init : List UInt8), init.length = 18 → (l.foldl f init).length = 18
  | [], _, h => h
  | z :: l, _, _ => length_foldl_th hf l _ (hf _ z)

namespace Run

variable (r : Run)

theorem length_forsRoot (c : Nat) : (r.forsRoot c).length = 18 := by
  unfold forsRoot pathFold
  exact length_foldl_th (fun _ _ ↦ length_th _ _ _) _ _ (length_th _ _ _)

theorem length_sig : (sigImage r.sig).length = 9930 := length_sigImage r.hsig

theorem forsRoots_succ (n : Nat) : r.forsRoots (n + 1) = r.forsRoots n ++ r.forsRoot n := by
  simp [forsRoots, List.range_succ]

theorem length_forsRoots (n : Nat) : (r.forsRoots n).length = 18 * n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [forsRoots_succ, List.length_append, ih, length_forsRoot]; omega

/-- **The FORS key** is `th` of the roots. -/
theorem forsPk_eq : r.forsPk = th r.seed ((forsKeyOf r.idx).adrs 4 0 0) (r.forsRoots 28) := by
  rfl

end Run

end

end NativeRustcX64.SphincsVerifyProof
