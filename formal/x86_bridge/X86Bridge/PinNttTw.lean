module

public import X86Bridge.FieldInv
public import X86.Pilot.WhirCommitModel
public import Statement.Prover.Ntt
public import Mathlib.Tactic.Ring

/-!
# P6a: `AdditiveNttF64::standard`'s twiddles are `formal/`'s

`standard(dim)` keeps `s` (`WhirCommit.sSt`: `s[j] = x^j`, step `i` multiplying `s[j]` by `s[j] + s[i]` for
`i < j < dim`) and row `i` the words `s[j] / s[i]` (`rowW`); `twiddle(L, b)` XORs row `dim - L - 1`'s words at `b`'s
set bits (`twP`). `formal/`'s twiddle of stage `i`, block `b` is `hatAt i (b 2^(i+1))`, the normalized subspace
polynomial on the basis (`vanRow`, `hatRow`) summed over the point's bits.

`sSt_eq`: `s` after the steps `< i` is `vanRow i` from column `i` on; `rowW_eq`: row `i` is `hatRow i`; `twP_eq`: the
twiddle of layer `L`, block `b` is `hatAt (dim - L - 1) (b 2^(dim - L))`, `formal/`'s stage `dim - L - 1`.
-/

@[expose] public section

namespace X86Bridge.Pin

open LeanVM.Parameters LeanVM.Prover
open X86.Pilot.WhirCommit (sSt rowW twP xsum)

/-! ## Sums -/

/-- `Σ_{j < n} g j` in `K`. -/
def ksum : Nat → (Nat → K) → K
  | 0, _ => 0
  | n + 1, g => ksum n g + g n

theorem ksum_congr {n : Nat} {g g' : Nat → K} (h : ∀ j < n, g j = g' j) : ksum n g = ksum n g' := by
  induction n with
  | zero => rfl
  | succ n ih => rw [ksum, ksum, ih fun j hj => h j (by omega), h n (by omega)]

theorem ksum_zero {n : Nat} {g : Nat → K} (h : ∀ j < n, g j = 0) : ksum n g = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [ksum, ih fun j hj => h j (by omega), h n (by omega), add_zero]

theorem ksum_add (a : Nat) (g : Nat → K) : ∀ b, ksum (a + b) g = ksum a g + ksum b fun j => g (a + j)
  | 0 => by rw [Nat.add_zero, ksum, add_zero]
  | b + 1 => by rw [← Nat.add_assoc, ksum, ksum_add a g b, ksum, add_assoc]

theorem ksum_xsum (f : Nat → BitVec 64) : ∀ n, BF64.ofBitVec (xsum n f) = ksum n fun j => BF64.ofBitVec (f j)
  | 0 => rfl
  | n + 1 => by
    show BF64.ofBitVec (xsum n f) + BF64.ofBitVec (f n) = _
    rw [ksum_xsum f n]
    rfl

theorem foldl_ksum (P : Nat → Bool) (r : Nat → K) (a : K) : ∀ n,
    (List.range n).foldl (fun acc m => if P m then acc + r m else acc) a = a + ksum n fun m => if P m then r m else 0
  | 0 => by rw [List.range_zero, List.foldl_nil, ksum, add_zero]
  | n + 1 => by
    rw [List.range_succ, List.foldl_append, foldl_ksum P r a n, List.foldl_cons, List.foldl_nil, ksum]
    by_cases h : P n
    · simp only [h, ite_true, add_assoc]
    · simp only [h, Bool.false_eq_true, ite_false, add_zero]

/-! ## The subspace polynomials -/

theorem getD_map_lt (a : Array K) (f : K → K) {j : Nat} (hj : j < a.size) : (a.map f).getD j 0 = f (a.getD j 0) := by
  simp [hj]

theorem vanRow_size : ∀ c, (vanRow c).size = 64
  | 0 => by simp [vanRow]
  | c + 1 => by
    show ((vanRow c).map _).size = 64
    rw [Array.size_map, vanRow_size c]

/-- **`s` after the steps `< i`** is `vanRow i` from column `i` on. -/
theorem sSt_eq {dim : Nat} (hd : dim ≤ 63) :
    ∀ i, i < dim → ∀ j, i ≤ j → j < dim → BF64.ofBitVec (sSt dim i j) = (vanRow i).getD j 0
  | 0, _, j, _, hj => by
    simp only [sSt, show j < 63 by omega, ite_true, vanRow]
    simp [show j < 64 by omega]
    rfl
  | i + 1, hi, j, hij, hj => by
    simp only [sSt, show i < j ∧ j < dim from ⟨by omega, hj⟩, and_self, ite_true]
    rw [X86Bridge.Field.kOf_mulF64, show BF64.ofBitVec (sSt dim i j ^^^ sSt dim i i) =
      BF64.ofBitVec (sSt dim i j) + BF64.ofBitVec (sSt dim i i) from rfl, sSt_eq hd i (by omega) j (by omega) hj,
      sSt_eq hd i (by omega) i (Nat.le_refl i) (by omega)]
    show _ = ((vanRow i).map fun v => v * v + (vanRow i).getD i 0 * v).getD j 0
    rw [getD_map_lt _ _ (by rw [vanRow_size]; omega)]
    ring

/-- **Row `i`** of `standard`'s twiddles is `hatRow i`. -/
theorem rowW_eq {dim i j : Nat} (hd : dim ≤ 63) (hij : i < j) (hj : j < dim) :
    BF64.ofBitVec (rowW dim i j) = (hatRow i).getD j 0 := by
  unfold rowW hatRow
  rw [X86Bridge.Field.kOf_mulF64, X86Bridge.Field.invM_eq, sSt_eq hd i (by omega) j (by omega) hj,
    sSt_eq hd i (by omega) i (Nat.le_refl i) (by omega), getD_map_lt _ _ (by rw [vanRow_size]; omega)]

theorem hatTable_getD {c : Nat} (hc : c < 64) : hatTable.getD c #[] = hatRow c := by
  simp [hatTable, hc]

/-- **The twiddle of layer `L`, block `b`** is `formal/`'s twiddle of stage `dim - L - 1`, block `b`. -/
theorem twP_eq {dim L b : Nat} (hd : dim ≤ 63) (hL : L < dim) (hb : b < 2 ^ L) :
    BF64.ofBitVec (twP dim L (BitVec.ofNat 64 b)) = hatAt (dim - L - 1) (b * 2 ^ (dim - L)) := by
  obtain ⟨i, rfl⟩ : ∃ i, dim = L + i + 1 := ⟨dim - L - 1, by omega⟩
  have e1 : L + i + 1 - L - 1 = i := by omega
  have e2 : L + i + 1 - L = i + 1 := by omega
  rw [e1, e2]
  unfold twP hatAt
  rw [ksum_xsum, hatTable_getD (by omega), foldl_ksum, zero_add]
  have hs : ∀ g : Nat → K, ksum 64 g =
      ksum (i + 1) g + (ksum L (fun j => g (i + 1 + j)) + ksum (63 - i - L) fun m => g (i + 1 + (L + m))) := by
    intro g
    rw [show (64 : Nat) = (i + 1) + (L + (63 - i - L)) by omega, ksum_add (i + 1) g (L + (63 - i - L)),
      ksum_add L (fun j => g (i + 1 + j)) (63 - i - L)]
  rw [hs, ksum_zero (g := fun m => if (b * 2 ^ (i + 1)).testBit m then (hatRow i).getD m 0 else 0) fun m hm => by
      rw [Nat.testBit_mul_two_pow, show decide (i + 1 ≤ m) = false by simp; omega, Bool.false_and]
      rfl,
    ksum_zero (n := 63 - i - L) fun m hm => by
      rw [Nat.testBit_mul_two_pow, show decide (i + 1 ≤ i + 1 + (L + m)) = true by simp,
        Bool.true_and, show i + 1 + (L + m) - (i + 1) = L + m by omega,
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) (by omega)))]
      rfl,
    zero_add, add_zero]
  rw [show L + i + 1 - L - 1 = i by omega]
  refine ksum_congr fun j hj => ?_
  rw [Nat.testBit_mul_two_pow, show decide (i + 1 ≤ i + 1 + j) = true by simp, Bool.true_and,
    show i + 1 + j - (i + 1) = j by omega, BitVec.getLsbD_ofNat, Nat.mod_eq_of_lt (show j < 64 by omega),
    show (decide (j < 64) && b.testBit j) = b.testBit j by simp; omega]
  by_cases h : b.testBit j
  · simp only [h, ↓reduceIte, show L + i + 1 - L + j = i + 1 + j by omega]
    exact rowW_eq hd (by omega) (by omega)
  · simp only [h, Bool.false_eq_true, ite_false]
    rfl

end X86Bridge.Pin

end
