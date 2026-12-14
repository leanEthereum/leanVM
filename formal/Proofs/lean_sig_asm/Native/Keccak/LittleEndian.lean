module

public import Native.Keccak.Lanes
public import Spec.Keccak
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Little-endian numbers as words

The little-endian number of a word's bytes is the word (`foldr_wordBytes`), of a digest's bytes the
sum of its words (`foldr_digestBytes`).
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

/-- **The little-endian number of a word's bytes is the word.** -/
theorem foldr_wordBytes (w : UInt64) (acc : Nat) :
    (wordBytes w).foldr (fun b acc ↦ b.toNat + 256 * acc) acc = w.toNat + 2 ^ 64 * acc := by
  rw [wordBytes, foldr_bytes 8 w.toNat acc _ fun k hk ↦ ?_]
  · rw [Nat.mod_eq_of_lt (by have := w.toNat_lt; norm_num at this ⊢; omega)]
    norm_num
  · have h8 : (8 * k).toUInt64.toNat % 64 = 8 * k := by
      rw [Nat.toUInt64_eq, UInt64.toNat_ofNat']
      omega
    rw [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, h8, Nat.shiftRight_eq_div_pow, pow_mul]
    norm_num

/-- **The little-endian number of a digest's bytes** is the sum of its words. -/
theorem foldr_digestBytes (D : LeanVM.Protocol.Digest256) :
    (digestBytes D).foldr (fun b acc ↦ b.toNat + 256 * acc) 0 =
      ∑ i : Fin 4, D[i].toNat * 2 ^ (64 * i.val) := by
  obtain ⟨⟨l⟩, hl⟩ := D
  match l, hl with
  | [a, b, c, d], _ =>
    simp only [digestBytes, Vector.toList_mk, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.foldr_append, foldr_wordBytes, Fin.sum_univ_four]
    simp
    ring

end Native.Keccak.Proof
