module

public import Elf.X64.Sym.Lemmas

/-!
# The 16-byte `ipnsort`s' reverse: its arithmetic

`ipnsort<(usize, usize)>` and `ipnsort<Range<usize>>` compile the reverse of a strictly descending run of `n` elements
alike. Its steps' end is `(n >> 1) & (2^58 - 2)`, `2 ⌊n / 4⌋` below `2^59` elements (`cnt_eq`); a step swaps the
elements `2j`, `2j + 1` with `n - 2 - 2j`, `n - 1 - 2j`, the first of these at `v + 16 n + 16 (2j xor M)`,
`M = 2^60 - 2` (`fourth_eq`, from `x xor M = M - x` for an even `x < 2^60`, `xor_even`); one more swap when `n mod 4
≥ 2` (`test2_eq`), of `c = 2 ⌊n / 4⌋` with the element at `v + 16 n + 16 (-3 - (c - 2))` (`tl2_eq`).
-/

namespace ProverAsm.Bus.X64.Sort

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

/-- `a & (2^58 - 2)` clears `a`'s low bit. -/
theorem and_m2 (a : Nat) (h : a < 2 ^ 58) : a &&& (2 ^ 58 - 2) = 2 * (a / 2) := by
  have e1 : 2 * (a / 2) = (a >>> 1) <<< 1 := by rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]; omega
  have e2 : (2 ^ 58 - 2 : Nat) = (2 ^ 57 - 1) <<< 1 := by decide
  rw [e1, e2]
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]
  by_cases hi : 1 ≤ i
  · simp only [hi, decide_true, Bool.true_and]
    by_cases h2 : i - 1 < 57
    · simp [h2, show 1 + (i - 1) = i by omega]
    · have : a.testBit i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [h2, show 1 + (i - 1) = i by omega, this]
  · simp [hi]

/-- A shift left by `4`. -/
theorem shl4 (x : BitVec 64) : BinOp.apply .shl .W64 x (BitVec.ofNat 64 4) = BitVec.ofNat 64 (16 * x.toNat) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [show shiftCount .W64 (BitVec.ofNat 64 4) = 4 from rfl]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  simp only [Width.bits]
  omega

/-- **The steps' end**, `2 ⌊n / 4⌋`. -/
theorem cnt_eq (n : Nat) (hn : n < 2 ^ 59) :
    BinOp.apply .and .W64 (BitVec.ofNat 64 288230376151711742) (BinOp.apply .shr .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 1))
      = BitVec.ofNat 64 (2 * (n / 4)) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [show shiftCount .W64 (BitVec.ofNat 64 1) = 1 from rfl]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (BitVec.ofNat 64 n).ushiftRight 1 = BitVec.ofNat 64 n >>> 1 from rfl,
    BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow, Nat.and_comm]
  simp only [Width.bits]
  rw [show 288230376151711742 % 2 ^ 64 = 2 ^ 58 - 2 by decide, Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega),
    and_m2 _ (by omega), Nat.mod_eq_of_lt (show 2 * (n / 4) < 2 ^ 64 by omega)]
  omega

/-- **The test of `n`'s bit `1`**: `n mod 4 < 2`. -/
theorem test2_eq (n : Nat) :
    CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (BitVec.ofNat 64 n) (BitVec.ofNat 64 2)) (BitVec.ofNat 64 0) =
      decide (n % 4 < 2) := by
  have key : ∀ y : BitVec 8, (CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (y.setWidth 64) (BitVec.ofNat 64 2)) (BitVec.ofNat 64 0)) = decide (y.toNat % 4 < 2) := by decide
  have := key (BitVec.ofNat 8 n)
  rw [BitVec.toNat_ofNat, show n % 2 ^ 8 % 4 = n % 4 by omega] at this
  rw [← this]
  simp only [CmpOp.apply, BinOp.apply, low, ext]
  congr 3
  apply BitVec.eq_of_toNat_eq; simp

/-- `y xor (2^n - 1) = 2^n - 1 - y` below `2^n`. -/
theorem xor_mask_sub (n y : Nat) (hy : y < 2 ^ n) : y ^^^ (2 ^ n - 1) = 2 ^ n - 1 - y := by
  induction n generalizing y with
  | zero => simp at hy; subst hy; simp
  | succ n ih =>
    have e : 2 ^ (n + 1) - 1 = 2 * (2 ^ n - 1) + 1 := by
      have := Nat.one_le_two_pow (n := n); rw [Nat.pow_succ]; omega
    have hy' : y / 2 < 2 ^ n := by rw [Nat.pow_succ] at hy; omega
    have h := ih (y / 2) hy'
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero =>
      rw [Nat.testBit_xor, e, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero]
      have : (2 * (2 ^ n - 1) + 1 - y) % 2 = (1 + y) % 2 := by have := Nat.one_le_two_pow (n := n); omega
      rw [this]; rcases Nat.mod_two_eq_zero_or_one y with h2 | h2 <;> simp [h2, Nat.add_mod]
    | succ i =>
      rw [Nat.testBit_xor, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ, e,
        show (2 * (2 ^ n - 1) + 1) / 2 = 2 ^ n - 1 by omega,
        show (2 * (2 ^ n - 1) + 1 - y) / 2 = 2 ^ n - 1 - y / 2 by omega, ← h, Nat.testBit_xor]

/-- **`x xor M = M - x`** for an even `x < 2^60`, `M = 2^60 - 2`. -/
theorem xor_even (x : Nat) (hx : x % 2 = 0) (h : x < 2 ^ 60) :
    x ^^^ (2 ^ 60 - 2) = 2 ^ 60 - 2 - x := by
  have e1 : x = (x / 2) <<< 1 := by rw [Nat.shiftLeft_eq]; omega
  have e2 : (2 ^ 60 - 2 : Nat) = (2 ^ 59 - 1) <<< 1 := by decide
  rw [e1, e2, ← Nat.shiftLeft_xor_distrib, xor_mask_sub 59 _ (by omega), Nat.shiftLeft_eq, Nat.shiftLeft_eq]
  omega

/-- **A step's fourth element**: `v + 16 n + 16 (2j xor M) = v + 16 (n - 2 - 2j)`. -/
theorem fourth_eq (v : BitVec 64) (n j : Nat) (hj : 2 * j + 2 ≤ n) (hv : v.toNat + 16 * n < 2 ^ 64) :
    BinOp.apply .add .W64 (v + BitVec.ofNat 64 (16 * n))
      (BinOp.apply .shl .W64 (BinOp.apply .xor .W64 (BitVec.ofNat 64 (2 * j)) (BitVec.ofNat 64 1152921504606846974))
        (BitVec.ofNat 64 4)) = v + BitVec.ofNat 64 (16 * (n - 2 * j - 2)) := by
  have hx : BinOp.apply .xor .W64 (BitVec.ofNat 64 (2 * j)) (BitVec.ofNat 64 1152921504606846974) =
      BitVec.ofNat 64 (2 ^ 60 - 2 - 2 * j) := by
    simp only [BinOp.apply, low_W64, ext_W64]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_xor, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show 2 * j < 2 ^ 64 by omega), show 1152921504606846974 % 2 ^ 64 = 2 ^ 60 - 2 by decide,
      xor_even _ (by omega) (by omega)]
    simp only [Width.bits]; omega
  rw [hx, shl4]
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Width.bits]
  omega

/-- **The last swap's second element**: `v + 16 n + 16 (-3 - (c - 2)) = v + 16 (n - 1 - c)`. -/
theorem tl2_eq (v : BitVec 64) (n c : Nat) (hc : 2 ≤ c) (hcn : c + 1 ≤ n) (hv : v.toNat + 16 * n < 2 ^ 64) :
    BinOp.apply .add .W64 (v + BitVec.ofNat 64 (16 * n))
      (BinOp.apply .shl .W64 (BinOp.apply .sub .W64 (BitVec.ofNat 64 18446744073709551613) (BitVec.ofNat 64 (c - 2)))
        (BitVec.ofNat 64 4)) = v + BitVec.ofNat 64 (16 * (n - 1 - c)) := by
  have hs : BinOp.apply .sub .W64 (BitVec.ofNat 64 18446744073709551613) (BitVec.ofNat 64 (c - 2)) =
      BitVec.ofNat 64 (2 ^ 64 - 1 - c) := by
    simp only [BinOp.apply, low_W64, ext_W64]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    simp only [Width.bits]; omega
  rw [hs, shl4]
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Width.bits]
  omega

end

end ProverAsm.Bus.X64.Sort
