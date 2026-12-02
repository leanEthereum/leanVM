module

public import LeanCircuitFormal.Hash.Lanes
public import Statement.LeanXmss

/-!
# A codeword in lanes

A digest whose two lanes hold the base-4 digits of a word, `32` in the first and `26` in the
second, summing to `106`, decodes to that word (`decode_digW`).
-/

@[expose] public section

namespace LeanCircuitFormal.Hash

open LeanXmss HashSig

theorem base4_lt {dig : Nat → Nat} (hd : ∀ j, dig j < 4) :
    ∀ n, ∑ j ∈ Finset.range n, dig j * 4 ^ j < 4 ^ n
  | 0 => by simp
  | n + 1 => by
      rw [Finset.sum_range_succ, pow_succ]
      have := base4_lt hd n
      have h3 : dig n * 4 ^ n ≤ 3 * 4 ^ n := Nat.mul_le_mul_right _ (by have := hd n; omega)
      omega

theorem base4_digit {dig : Nat → Nat} (hd : ∀ j, dig j < 4) :
    ∀ n i, i < n → (∑ j ∈ Finset.range n, dig j * 4 ^ j) / 4 ^ i % 4 = dig i
  | 0, _, h => absurd h (by omega)
  | n + 1, i, h => by
      rw [Finset.sum_range_succ]
      by_cases hi : i = n
      · subst hi
        rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt (base4_lt hd i), Nat.zero_add,
          Nat.mod_eq_of_lt (hd i)]
      · have hlt : i < n := by omega
        rw [show dig n * 4 ^ n = 4 ^ i * (4 * (dig n * 4 ^ (n - i - 1))) by
          rw [show 4 ^ n = 4 ^ i * 4 * 4 ^ (n - i - 1) by
            rw [mul_assoc, ← pow_succ', ← pow_add]; congr 1; omega]; ring,
          Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_left, base4_digit hd n i hlt]

theorem digit_ofNat {n : Nat} (N : Nat) (i : Fin n) :
    (digestDigits (BitVec.ofNat 128 N) i).val = N % 2 ^ 128 / 4 ^ i.val % 4 := by
  show (BitVec.extractLsb' (2 * i.val) 2 (BitVec.ofNat 128 N)).toNat = _
  rw [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, pow_mul]
  norm_num

/-- **A codeword's digits**: the digest holding `58` base-4 digits summing to `106` decodes to
them. -/
theorem decode_ofNat {dig : Nat → Nat} (hd : ∀ j, dig j < 4)
    (hs : ∑ i ∈ Finset.range chainCount, dig i = targetSum) :
    Codeword.decode (BitVec.ofNat 128 (∑ j ∈ Finset.range chainCount, dig j * 4 ^ j)) =
      some fun i => ⟨dig i.val, hd _⟩ := by
  have hlt := base4_lt hd chainCount
  have hlt' : ∑ j ∈ Finset.range chainCount, dig j * 4 ^ j < 2 ^ 116 := by
    have : (4 : Nat) ^ chainCount = 2 ^ 116 := by norm_num [chainCount]
    omega
  have henc : (digestDigits (BitVec.ofNat 128 (∑ j ∈ Finset.range chainCount, dig j * 4 ^ j)) :
      Encoding) = fun i => ⟨dig i.val, hd _⟩ := by
    funext i
    apply Fin.ext
    rw [digit_ofNat, Nat.mod_eq_of_lt (a := ∑ j ∈ Finset.range chainCount, dig j * 4 ^ j)
        (by omega)]
    exact base4_digit hd _ _ i.isLt
  have hv : Codeword.Valid (BitVec.ofNat 128 (∑ j ∈ Finset.range chainCount, dig j * 4 ^ j)) := by
    refine ⟨?_, ?_⟩
    · show (BitVec.ofNat 128 (∑ j ∈ Finset.range chainCount, dig j * 4 ^ j)).toNat / 2 ^ (2 *
          58) = 0
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact Nat.div_eq_of_lt (by norm_num at hlt' ⊢; omega)
    · rw [henc, HashSig.digitSum, ← hs, ← Fin.sum_univ_eq_sum_range]
  simp only [Codeword.decode]
  split_ifs
  rw [henc]

/-- **A codeword in lanes**: the low lane holds digits `0` to `31`, the high lane digits `32` to
`57`, and they sum to `106`. -/
theorem decode_digW {d : UInt64 × UInt64} {digits : Fin 58 → Fin 4}
    (hlo : d.1.toNat = ∑ i : Fin 32, (digits ⟨i.val, by omega⟩).val * 4 ^ i.val)
    (hhi : d.2.toNat = ∑ i : Fin 26, (digits ⟨32 + i.val, by omega⟩).val * 4 ^ i.val)
    (hs : ∑ i, (digits i).val = 106) : Codeword.decode (digW d) = some digits := by
  let dig : Nat → Nat := fun j ↦ if h : j < 58 then (digits ⟨j, h⟩).val else 0
  have hd : ∀ j, dig j < 4 := by
    intro j
    simp only [dig]
    split
    · exact (digits _).isLt
    · omega
  have hdig : ∀ j (h : j < 58), dig j = (digits ⟨j, h⟩).val := fun j h ↦ dite_eq_left h
  have hsum : ∑ i ∈ Finset.range chainCount, dig i = targetSum := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact (Finset.sum_congr rfl fun i _ ↦ hdig i.val i.isLt).trans hs
  have hN : d.1.toNat + 2 ^ 64 * d.2.toNat = ∑ j ∈ Finset.range chainCount, dig j * 4 ^ j := by
    rw [show chainCount = 32 + 26 from rfl, Finset.sum_range_add, hlo, hhi, Finset.mul_sum,
      ← Fin.sum_univ_eq_sum_range (fun j ↦ dig j * 4 ^ j) 32,
      ← Fin.sum_univ_eq_sum_range (fun j ↦ dig (32 + j) * 4 ^ (32 + j)) 26]
    refine congrArg₂ (· + ·) ?_ ?_
    · exact Finset.sum_congr rfl fun i _ ↦ by rw [hdig i.val (by omega)]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hdig (32 + i.val) (by omega), pow_add]
      ring
  rw [digW, hN, decode_ofNat hd hsum]
  exact congrArg some (funext fun i ↦ Fin.ext (hdig i.val i.isLt))

end LeanCircuitFormal.Hash

end
