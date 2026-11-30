module

public import LeanVM.Ram.Price.Decoder.LinkRead

/-!
# The decoder compiled: lists in closed form

The library's list functions the signature readers call, each within a closed bound: `as[i]?`
(`getInternal_le`), `as.getD i x` (`getD_le`), `xs ++ ys` (`append_le`), `List.take n xs`
(`take_le`).
-/

namespace LeanVM.Ram.Price.Dec

open LeanVM.Ram LeanVM.Ram.Price LeanVM.Ram.Price.Ext LeanVM.Ram.Auto

@[expose] public section

/-- `as[i]?`: `208` an index passed. -/
theorem getInternal_le {α : Type} : ∀ (as : List α) (i : ℕ), i < 2 ^ 64 →
    List.get?Internal.c0.price as i ≤ i * 208 + 154
  | [], i, _ => by rw [List.get?Internal.c0.price_eq]; link_norm; omega
  | a :: as, 0, _ => by
    rw [List.get?Internal.c0.price_eq]
    simp only [Nat.rec_zero]
    bound_ops
    link_norm
    omega
  | a :: as, i + 1, hi => by
    have ih := getInternal_le as i (by omega)
    rw [List.get?Internal.c0.price_eq]
    simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte]
    bound_ops
    link_norm
    rw [Nat.succ_mul]
    omega

/-- `as.getD i x`: `as[i]?`, the default. -/
theorem getD_le {α : Type} (as : List α) {i : ℕ} (hi : i < 2 ^ 64) (x : α) :
    List.getD.c0.price as i x ≤ i * 208 + 265 := by
  have := getInternal_le as i hi
  rw [List.getD.c0.price_eq]
  cases as[i]? <;> (dsimp only; link_norm; omega)

/-- `xs ++ ys`: `160` an element of `xs`. -/
theorem append_le {α : Type} : ∀ (xs ys : List α),
    List.append.c0.price xs ys ≤ xs.length * 160 + 54
  | [], ys => by rw [List.append.c0.price_eq]; link_norm; omega
  | x :: xs, ys => by
    have := append_le xs ys
    rw [List.append.c0.price_eq]
    simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte]
    link_norm
    rw [Nat.succ_mul]
    omega

/-- `List.take n xs`: `245` an element taken. -/
theorem take_le {α : Type} : ∀ (n : ℕ) (xs : List α), n < 2 ^ 64 →
    List.take.c0.price n xs ≤ n * 245 + 139
  | 0, xs, _ => by
    rw [List.take.c0.price_eq]
    simp only [Nat.rec_zero]
    bound_ops
    link_norm
    omega
  | n + 1, [], _ => by
    rw [List.take.c0.price_eq]
    dsimp only
    bound_ops
    link_norm
    omega
  | n + 1, x :: xs, hn => by
    have ih := take_le n xs (by omega)
    rw [List.take.c0.price_eq]
    simp only [Nat.lt_add_one, ↓reduceIte]
    bound_ops
    link_norm
    rw [Nat.succ_mul]
    omega

end

end LeanVM.Ram.Price.Dec
