module

public import Native.Keccak.Lanes
public import Spec.Keccak
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Little-endian numbers of bytes

The little-endian number of the bytes `n / 256^k % 256`, `k < m`, is `n % 256^m` (`foldr_bytes`).
-/

@[expose] public section

namespace Native.Keccak.Proof

open LeanVM.Protocol LeanVM.Protocol.KeccakHash

theorem getElem_eq_getD (l : List UInt8) {p : Nat} (h : p < l.length) : l[p] = l.getD p 0 := by
  simp [List.getD_eq_getElem?_getD, h]

/-- The little-endian number of bytes `f 0, …, f (m - 1)` of `n`, then `acc`. -/
theorem foldr_bytes (m : Nat) : ∀ (n acc : Nat) (f : Nat → UInt8),
    (∀ k < m, (f k).toNat = n / 256 ^ k % 256) →
    ((List.range m).map f).foldr (fun b acc ↦ b.toNat + 256 * acc) acc =
      n % 256 ^ m + 256 ^ m * acc := by
  induction m with
  | zero => intro n acc f _; simp [Nat.mod_one]
  | succ m ih =>
    intro n acc f hf
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.foldr_cons,
      ih (n / 256) acc (f ∘ Nat.succ) fun k hk ↦ by
        simp only [Function.comp, hf (k + 1) (by omega), pow_succ', Nat.div_div_eq_div_mul],
      hf 0 (by omega), pow_succ', Nat.mod_mul]
    simp only [pow_zero, Nat.div_one]
    ring

end Native.Keccak.Proof
