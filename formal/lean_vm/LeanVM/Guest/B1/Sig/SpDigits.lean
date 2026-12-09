/-
  LeanVM.Guest.B1.Sig.SpDigits

  Two-bit fields laid by `xor` at distinct even places, read back.
-/

module

public import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.NormNum

/-!
# Two-bit fields

A WOTS+C encoding's digits are two-bit fields at distinct even bit places of one number
(`wots_digits`, `lean_ethereum.py`; FIPS 205's `base_2b`). `xorFold_field`: the field at place
`q j` of their `xor` is the `j`-th digit.
-/

namespace LeanVM.Guest.B1.Sig

@[expose] public section

/-- The `xor` of the fields `f i · 2^(q i)`, `i < n`. -/
def xorFields (f q : ℕ → ℕ) (n : ℕ) : ℕ :=
  ((List.range n).map fun i => f i * 2 ^ q i).foldr (· ^^^ ·) 0

private theorem testBit_field {d q m : ℕ} (hd : d < 4) :
    (d * 2 ^ q).testBit m = (decide (q ≤ m) && decide (m - q < 2) && d.testBit (m - q)) := by
  rw [mul_comm, Nat.testBit_two_pow_mul]
  by_cases h1 : q ≤ m
  · by_cases h2 : m - q < 2
    · simp [h1, h2]
    · simp only [h1, h2, decide_true, decide_false, Bool.true_and, Bool.false_and, Bool.and_false]
      exact Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hd
        (by rw [show (4 : ℕ) = 2 ^ 2 by norm_num]; exact Nat.pow_le_pow_right (by norm_num) (by omega)))
  · simp [h1, ge_iff_le]

private theorem testBit_xorFields (f q : ℕ → ℕ) (m : ℕ) :
    ∀ n, (xorFields f q n).testBit m = ((List.range n).map fun i => (f i * 2 ^ q i).testBit m).foldr
      (· ^^ ·) false
  | 0 => by simp [xorFields]
  | n + 1 => by
    have ih := testBit_xorFields f q m n
    simp only [xorFields, List.range_succ, List.map_append, List.foldr_append, List.map_singleton,
      List.foldr_cons, List.foldr_nil, Nat.xor_zero, Bool.xor_false] at ih ⊢
    -- move the last field out of the fold
    have gen : ∀ (L : List ℕ) (a : ℕ), (L.foldr (· ^^^ ·) a).testBit m =
        ((L.map fun x => x.testBit m).foldr (· ^^ ·) (a.testBit m)) := by
      intro L a
      induction L with
      | nil => rfl
      | cons x L ih => simp [List.foldr_cons, Nat.testBit_xor, ih]
    rw [gen]
    have gen' : ∀ (L : List Bool) (b : Bool), L.foldr (· ^^ ·) b = (L.foldr (· ^^ ·) false ^^ b) := by
      intro L b
      induction L with
      | nil => simp
      | cons x L ih => simp [List.foldr_cons, ih]
    rw [gen', List.map_map, Function.comp_def, ← ih]
    rw [gen' (List.map (fun i => (f i * 2 ^ q i).testBit m) (List.range n)), ← ih]

private theorem fold_single {j : ℕ} (g : ℕ → Bool) : ∀ (L : List ℕ), L.Nodup → j ∈ L →
    (∀ i ∈ L, i ≠ j → g i = false) → (L.map g).foldr (· ^^ ·) false = g j
  | [], _, h, _ => by simp at h
  | x :: L, hnd, hj, h => by
    rw [List.map_cons, List.foldr_cons]
    obtain ⟨hx, hnd⟩ := List.nodup_cons.mp hnd
    by_cases e : x = j
    · subst e
      have hz : (L.map g).foldr (· ^^ ·) false = false := by
        have : ∀ L' : List ℕ, (∀ i ∈ L', g i = false) → (L'.map g).foldr (· ^^ ·) false = false := by
          intro L' hL
          induction L' with
          | nil => rfl
          | cons y L' ih =>
            simp only [List.map_cons, List.foldr_cons, hL y List.mem_cons_self,
              ih fun i hi => hL i (List.mem_cons_of_mem _ hi), Bool.false_xor]
        exact this L fun i hi => h i (List.mem_cons_of_mem _ hi) (fun e => hx (e ▸ hi))
      rw [hz, Bool.xor_false]
    · rw [h x List.mem_cons_self e, Bool.false_xor]
      exact fold_single g L hnd ((List.mem_cons.mp hj).resolve_left (Ne.symm e))
        fun i hi => h i (List.mem_cons_of_mem _ hi)

/-- **The field at place `q j`** of the `xor` of two-bit fields at distinct places, none
straddling another's, is the `j`-th. -/
theorem xorFold_field (f q : ℕ → ℕ) {n j : ℕ} (hj : j < n) (hf : ∀ i, f i < 4)
    (hq : ∀ i < n, i ≠ j → q i ≠ q j ∧ q i ≠ q j + 1 ∧ q i + 1 ≠ q j) :
    xorFields f q n / 2 ^ q j % 4 = f j := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow,
    testBit_xorFields]
  by_cases ht : t < 2
  · rw [decide_eq_true ht, Bool.true_and, fold_single _ _ List.nodup_range (List.mem_range.mpr hj)
      fun i hi hne => ?_]
    · rw [testBit_field (hf j)]
      simp [show t + q j - q j = t by omega, ht]
    · obtain ⟨h1, h2, h3⟩ := hq i (List.mem_range.mp hi) hne
      rw [testBit_field (hf i)]
      by_cases hle : q i ≤ t + q j
      · by_cases h2' : t + q j - q i < 2
        · omega
        · simp [h2']
      · simp [hle]
  · rw [decide_eq_false ht, Bool.false_and]
    exact (Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (hf j)
      (by rw [show (4 : ℕ) = 2 ^ 2 by norm_num]; exact Nat.pow_le_pow_right (by norm_num) (by omega)))).symm

end
end LeanVM.Guest.B1.Sig
