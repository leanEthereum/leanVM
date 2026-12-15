module

public import NativeRustc.Xmss.Model
public import NativeRustc.HashBytes
public import NativeRustc.Sphincs.Codeword
public import Spec.Schemes.LeanXmss

/-!
# `codeword` is the statement's codeword test

In each byte the statement's digits (`HashSig.base2b` of the digest, 2 bits each, the most
significant first) are the digits of `digits` (`digit_eq`, `digits_eq_hash`), so `codeword`, the
test that the digits sum to `T`, is the statement's (`codeword_eq`).
-/

@[expose] public section

namespace NativeRustc.Xmss

open NativeRustc.Keccak Native.Keccak

/-- A digit of a byte: `(b >> s) & 3` for `s = 6 - 2 r`. -/
theorem digit_toNat (b : UInt8) {r : Nat} (hr : r < 4) :
    ((b >>> (6 - 2 * r).toUInt8) &&& 3).toNat = b.toNat / 4 ^ (3 - r) % 4 := by
  have h3 : ∀ n : Nat, n &&& 3 = n % 4 := fun n ↦ Nat.and_two_pow_sub_one_eq_mod n 2
  interval_cases r <;>
    simp [UInt8.toNat_and, UInt8.toNat_shiftRight, Nat.toUInt8, UInt8.toNat_ofNat, h3,
      Nat.shiftRight_eq_div_pow]

/-- **The statement's digit `i`** of a 32-byte hash, a 2-bit digit of byte `i / 4`, is `digits`'. -/
theorem digit_eq (h : List UInt8) (hh : h.length = 32) {i : Nat} (hi : i < 80) :
    _root_.HashSig.ofBigEndian h / 2 ^ (256 - 2 * (i + 1)) % 4 =
      ((digits h)[i]'(by simp [digits]; omega)).toNat := by
  have hb := NativeRustc.Sphincs.ofBigEndian_div_mod h hh (q := i / 4) (by omega)
  rw [show 32 - 1 - i / 4 = 31 - i / 4 by omega] at hb
  have hs : 256 - 2 * (i + 1) = 8 * (31 - i / 4) + 2 * (3 - i % 4) := by omega
  simp only [digits, List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (show i / 4 < h.length by omega), Option.getD_some]
  rw [digit_toNat _ (Nat.mod_lt _ (by omega)), ← hb, hs, pow_add, pow_mul, pow_mul,
    ← Nat.div_div_eq_div_mul]
  have h256 : (2 : Nat) ^ 8 = 256 := rfl
  rw [h256, show (2 : Nat) ^ 2 = 4 from rfl]
  generalize _root_.HashSig.ofBigEndian h / 256 ^ (31 - i / 4) = X
  have hk : 3 - i % 4 ≤ 3 := by omega
  generalize 3 - i % 4 = k at hk ⊢
  interval_cases k <;> norm_num <;> omega

/-- **`digits`' digits are the statement's** `base2b` of a 32-byte hash. -/
theorem digits_eq_hash (h : List UInt8) (hh : h.length = 32) :
    _root_.HashSig.base2b h 2 _root_.LeanXmss.chainCount = (digits h).map UInt8.toNat := by
  rw [show _root_.LeanXmss.chainCount = 80 from rfl]
  apply List.ext_getElem (by simp [digits, _root_.HashSig.base2b])
  intro i h1 h2
  have hi : i < 80 := by simpa [_root_.HashSig.base2b] using h1
  simp only [_root_.HashSig.base2b, hh, List.getElem_map, List.getElem_range]
  exact digit_eq h hh hi

/-- **`codeword` is the statement's test** that the digits sum to `T`. -/
theorem codeword_eq (h : List UInt8) (hh : h.length = 32) :
    codeword h = if (_root_.HashSig.base2b h 2 _root_.LeanXmss.chainCount).sum = _root_.LeanXmss.targetSum
      then some (digits h) else none := by
  rw [digits_eq_hash h hh, codeword]
  simp only [_root_.LeanXmss.targetSum, beq_iff_eq]
  split_ifs <;> simp_all

end NativeRustc.Xmss
