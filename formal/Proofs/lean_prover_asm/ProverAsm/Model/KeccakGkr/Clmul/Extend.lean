module

public import ProverAsm.Model.KeccakGkr.Clmul.Skip
import ProverAsm.Heavy
public meta import ProverAsm.Model.KeccakGkr.Clmul.Skip

/-!
# The extension of a group: registers, words, polynomials

`extendAt` is a sum of the group's values, so it commutes with every map that carries the
addition (`extendAt_hom`): a register's slice (`Ymm.xor` to `^^^`), a word's widening, and a
word's polynomial (`^^^` to `+`). On polynomials it is linear (`extendAt_add`, `extendAt_mul`,
`extendAt_sum`).

`extendGroup`, the register form, passes every output `i < 65` once, with the registers whose
slices are `extendAt` of the slices (`mem_extendGroup`, `extendGroup_fst`, `extendIndices_perm`);
`sum_extendGroup` reads a sum over its outputs as a sum over `i < 65`.
-/

namespace ProverAsm.Model.KeccakGkr.Clmul

open Polynomial BinaryField ProverAsm.Field

@[expose] public section

/-! ## Maps that carry the addition -/

section Hom

variable {α β : Type} {opa : α → α → α} {opb : β → β → β} (φ : α → β)
  (h : ∀ x y, φ (opa x y) = opb (φ x) (φ y))
include h

theorem wv_hom (v : ℕ → α) (k l : ℕ) : φ (wv opa v k l) = wv opb (fun n ↦ φ (v n)) k l := by
  unfold wv; split_ifs <;> simp only [h]

theorem wlow_hom (v : ℕ → α) (k l : ℕ) :
    φ (wlow opa v k l) = wlow opb (fun n ↦ φ (v n)) k l := by
  unfold wlow; split_ifs <;> simp only [h, wv_hom φ h]

theorem extendAt_hom (v : ℕ → α) (i : ℕ) :
    φ (extendAt opa v i) = extendAt opb (fun n ↦ φ (v n)) i := by
  unfold extendAt; split_ifs <;> simp only [h, wlow_hom φ h, wv_hom φ h]

end Hom

/-- A register's slice of the extension is the extension of the slices. -/
theorem extendAt_slice (v : ℕ → Ymm) (i : ℕ) (s : Fin 4) :
    extendAt Ymm.xor v i s = extendAt (· ^^^ ·) (fun n ↦ v n s) i :=
  extendAt_hom (fun y : Ymm ↦ y s) (fun _ _ ↦ rfl) v i

theorem extendAt_setWidth {w : ℕ} (m : ℕ) (v : ℕ → BitVec w) (i : ℕ) :
    (extendAt (· ^^^ ·) v i).setWidth m = extendAt (· ^^^ ·) (fun n ↦ (v n).setWidth m) i :=
  extendAt_hom (fun y : BitVec w ↦ y.setWidth m) (fun _ _ ↦ BitVec.setWidth_xor) v i

theorem toPoly_extendAt {w : ℕ} (v : ℕ → BitVec w) (i : ℕ) :
    toPoly (extendAt (· ^^^ ·) v i) = extendAt (· + ·) (fun n ↦ toPoly (v n)) i :=
  extendAt_hom toPoly (fun x y ↦ toPoly_xor x y) v i

/-! ## Linearity on polynomials -/

theorem extendAt_add (f g : ℕ → (ZMod 2)[X]) (i : ℕ) :
    extendAt (· + ·) (fun q ↦ f q + g q) i = extendAt (· + ·) f i + extendAt (· + ·) g i := by
  unfold extendAt wlow wv; split_ifs <;> ring

theorem extendAt_mul (f : ℕ → (ZMod 2)[X]) (c : (ZMod 2)[X]) (i : ℕ) :
    extendAt (· + ·) (fun q ↦ f q * c) i = extendAt (· + ·) f i * c :=
  (extendAt_hom (· * c) (fun x y ↦ add_mul x y c) f i).symm

theorem extendAt_mul_left (f : ℕ → (ZMod 2)[X]) (c : (ZMod 2)[X]) (i : ℕ) :
    extendAt (· + ·) (fun q ↦ c * f q) i = c * extendAt (· + ·) f i :=
  (extendAt_hom (c * ·) (fun x y ↦ mul_add c x y) f i).symm

theorem extendAt_zero (i : ℕ) : extendAt (· + ·) (fun _ ↦ (0 : (ZMod 2)[X])) i = 0 := by
  unfold extendAt wlow wv; split_ifs <;> ring

theorem extendAt_sum (n : ℕ) (f : ℕ → ℕ → (ZMod 2)[X]) (i : ℕ) :
    extendAt (· + ·) (fun q ↦ ∑ k ∈ Finset.range n, f k q) i =
      ∑ k ∈ Finset.range n, extendAt (· + ·) (f k) i := by
  induction n with
  | zero => simp only [Finset.sum_range_zero]; exact extendAt_zero i
  | succ n ih =>
    simp only [Finset.sum_range_succ]
    rw [extendAt_add, ih]

/-! ## The outputs of the register form -/

/-- The outputs of `extendGroup`, in its order. -/
def extendIndices : List ℕ :=
  (List.range 9).flatMap fun k ↦
    ((if 4 ≤ k then (List.range 4).map fun l ↦ 4 * (k - 4) + l else []) ++
      (List.range 4).map fun l ↦ 20 + 4 * k + l) ++ [56 + k]

theorem extendGroup_fst (v : ℕ → ℕ → Ymm) : (extendGroup v).map Prod.fst = extendIndices := by
  simp only [extendGroup, extendIndices, List.map_flatMap, List.map_append, List.map_map,
    List.map_cons, List.map_nil]
  congr 1
  funext k
  split_ifs <;> rfl

/-- Every output `i < 65` once. -/
theorem extendIndices_perm : extendIndices.Perm (List.range 65) := by heavy_decide

/-- **An output of the register form is `extendAt` on every slice of every group.** -/
theorem mem_extendGroup {v : ℕ → ℕ → Ymm} {c : ℕ × (ℕ → Ymm)} (hc : c ∈ extendGroup v) :
    c.1 < 65 ∧ ∀ f (s : Fin 4), c.2 f s = extendAt (· ^^^ ·) (fun q ↦ v f q s) c.1 := by
  have hs : ∀ s : Fin 4, ∀ x y : Ymm, (fun y : Ymm ↦ y s) (Ymm.xor x y) = x s ^^^ y s :=
    fun _ _ _ ↦ rfl
  simp only [extendGroup, List.mem_flatMap, List.mem_append, List.mem_range,
    List.mem_singleton] at hc
  obtain ⟨k, hk, hc⟩ := hc
  rcases hc with (hc | hc) | rfl
  · split_ifs at hc with h4
    · simp only [List.mem_map, List.mem_range] at hc
      obtain ⟨l, hl, rfl⟩ := hc
      refine ⟨by omega, fun f s ↦ ?_⟩
      dsimp only
      rw [wv_hom (fun y : Ymm ↦ y s) (hs s)]
      simp only [extendAt, show 4 * (k - 4) + l < 20 by omega, ↓reduceIte,
        show 4 + (4 * (k - 4) + l) / 4 = k by omega, show (4 * (k - 4) + l) % 4 = l by omega]
    · simp at hc
  · simp only [List.mem_map, List.mem_range] at hc
    obtain ⟨l, hl, rfl⟩ := hc
    refine ⟨by omega, fun f s ↦ ?_⟩
    dsimp only
    rw [wlow_hom (fun y : Ymm ↦ y s) (hs s)]
    simp only [extendAt, show ¬ 20 + 4 * k + l < 20 by omega, show 20 + 4 * k + l < 56 by omega,
      ↓reduceIte, show (20 + 4 * k + l - 20) / 4 = k by omega,
      show (20 + 4 * k + l - 20) % 4 = l by omega]
  · refine ⟨by omega, fun f s ↦ ?_⟩
    dsimp only
    rw [Ymm.xor_apply, wlow_hom (fun y : Ymm ↦ y s) (hs s), wlow_hom (fun y : Ymm ↦ y s) (hs s)]
    simp only [extendAt, show ¬ 56 + k < 20 by omega, show ¬ 56 + k < 56 by omega, ↓reduceIte,
      show 56 + k - 56 = k by omega]

/-- A sum over the register form's outputs, of a summand that depends on the output alone, is the
sum over `i < 65`. -/
theorem sum_extendGroup {M : Type} [AddCommMonoid M] (v : ℕ → ℕ → Ymm) (g : ℕ × (ℕ → Ymm) → M)
    (g' : ℕ → M) (hg : ∀ c ∈ extendGroup v, g c = g' c.1) :
    ((extendGroup v).map g).sum = ∑ i ∈ Finset.range 65, g' i := by
  rw [List.map_congr_left hg, show (fun c : ℕ × (ℕ → Ymm) ↦ g' c.1) = g' ∘ Prod.fst from rfl,
    ← List.map_map, extendGroup_fst,
    (extendIndices_perm.map g').sum_eq, ← List.sum_toFinset _ List.nodup_range,
    List.toFinset_range]

end

end ProverAsm.Model.KeccakGkr.Clmul
