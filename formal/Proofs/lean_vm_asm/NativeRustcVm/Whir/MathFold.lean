module

public import NativeVm.Model.Whir

/-!
# `fold_row` as rustc compiled it

The implementation clamps its initial lane count to 64 and halves it after each round. Turn
`i` reads lanes `2i` and `2i + 1` before writing lane `i` (`foldPart`); the active lanes of
this in-place fold agree with the model's array at each round (`foldMem_eq`).
-/

namespace NativeRustcVm.Whir

open NativeVm.Model

@[expose] public section

/-- The lanes after a round's first `i` turns. -/
def foldPart (alpha : EW) (i : Nat) (old : Nat → EW) : Nat → EW :=
  fun j ↦ if j < i then old (2 * j) + alpha * (old (2 * j) + old (2 * j + 1)) else old j

/-- The lanes after `r` rounds, `v0` at first. -/
def foldMem (alphas : Array EW) (n : Nat) (v0 : Nat → EW) : Nat → Nat → EW
  | 0 => v0
  | r + 1 => foldPart (alphas.getD r default) (min n 64 >>> (r + 1)) (foldMem alphas n v0 r)

end

public section

theorem foldPart_zero (alpha : EW) (old : Nat → EW) :
    foldPart alpha 0 old = old := by
  funext j
  simp [foldPart]

/-- Turn `i` writes lane `i`. -/
theorem foldPart_succ (alpha : EW) (old : Nat → EW) (i : Nat) :
    foldPart alpha (i + 1) old = Function.update (foldPart alpha i old) i
      (old (2 * i) + alpha * (old (2 * i) + old (2 * i + 1))) := by
  funext j
  simp only [foldPart, Function.update]
  by_cases hj : j = i
  · subst hj; simp
  · simp only [hj, dite_false]
    simp only [show j < i + 1 ↔ j < i by omega]

/-- Turn `i` reads lanes `2i`, `2i + 1`: not yet written. -/
theorem foldPart_old (alpha : EW) (old : Nat → EW) {i j : Nat} (h : i ≤ j) :
    foldPart alpha i old j = old j := by
  simp [foldPart, show ¬j < i by omega]

theorem shiftRight_succ' (n r : Nat) : n >>> (r + 1) = (n >>> r) / 2 := by
  rw [Nat.shiftRight_succ]

/-- **The model's lanes are the memory's**, round by round. -/
theorem foldMem_eq (alphas : Array EW) (n : Nat) (v0 : Nat → EW)
    (values : Array EW) (hsz : values.size = min n 64)
    (hv : ∀ j (h : j < values.size), values[j] = v0 j) :
    ∀ r, r ≤ alphas.size →
      ((alphas.toList.take r).foldl (fun v alpha ↦ foldLanes alpha v) values).size = min n 64 >>> r ∧
      ∀ j (h : j < ((alphas.toList.take r).foldl (fun v alpha ↦ foldLanes alpha v) values).size),
        ((alphas.toList.take r).foldl (fun v alpha ↦ foldLanes alpha v) values)[j] =
          foldMem alphas n v0 r j
  | 0, _ => by simp [hsz, foldMem, hv]
  | r + 1, hr => by
    obtain ⟨ih1, ih2⟩ := foldMem_eq alphas n v0 values hsz hv r (by omega)
    have ht : alphas.toList.take (r + 1) = alphas.toList.take r ++ [alphas[r]] := by
      rw [List.take_add_one, Array.getElem?_toList, Array.getElem?_eq_getElem (by omega)]
      rfl
    rw [ht, List.foldl_append]
    generalize hA : (alphas.toList.take r).foldl (fun v alpha ↦ foldLanes alpha v) values = A at ih1 ih2
    simp only [List.foldl_cons, List.foldl_nil]
    have hsz' : (foldLanes alphas[r] A).size = min n 64 >>> (r + 1) := by
      simp [foldLanes, ih1, shiftRight_succ']
    refine ⟨hsz', fun j hj ↦ ?_⟩
    have hj' : j < min n 64 >>> (r + 1) := hsz' ▸ hj
    have h2 : 2 * j + 1 < A.size := by rw [ih1]; rw [shiftRight_succ'] at hj'; omega
    simp only [foldLanes, Array.getElem_map, Array.getElem_range]
    rw [foldMem, foldPart]
    simp only [hj', ↓reduceIte]
    have h0 : 2 * j < A.size := by omega
    have ha : r < alphas.size := by omega
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h0,
      Array.getElem?_eq_getElem h2, Array.getElem?_eq_getElem ha, Option.getD_some, ih2 _ h0, ih2 _ h2]

/-- **`fold_row`'s result**: lane `0` after the rounds, or `0` once no lane is left. -/
theorem foldRow_eq (alphas : Array EW) (n : Nat) (v0 : Nat → EW)
    (values : Array EW) (hsz : values.size = min n 64)
    (hv : ∀ j (h : j < values.size), values[j] = v0 j) :
    foldRow values alphas =
      if min n 64 >>> alphas.size = 0 then 0 else foldMem alphas n v0 alphas.size 0 := by
  have key := foldMem_eq alphas n v0 values hsz hv alphas.size le_rfl
  rw [List.take_of_length_le (by simp), Array.foldl_toList] at key
  obtain ⟨h1, h2⟩ := key
  rw [foldRow, Array.getD_eq_getD_getElem?]
  by_cases h0 : min n 64 >>> alphas.size = 0
  · simp only [h0, ↓reduceIte]
    rw [Array.getElem?_eq_none (by omega)]
    rfl
  · simp only [h0, ↓reduceIte]
    rw [Array.getElem?_eq_getElem (by omega), Option.getD_some, h2]

end

end NativeRustcVm.Whir
