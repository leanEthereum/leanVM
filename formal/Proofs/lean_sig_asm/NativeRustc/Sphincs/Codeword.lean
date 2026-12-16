module

public import NativeRustc.Sphincs.Address

/-!
# `digits` and `codeword` are the statement's

The statement's `v` digits of a 32-byte hash (`base2b`) are `digits`' nibbles (`digits_eq_hash`,
by `NativeRustc.ofBigEndian_div_mod`), so the codeword test is the statement's (`codeword_eq`).
-/

@[expose] public section

namespace NativeRustc.Sphincs

open NativeRustc.Keccak Native.Keccak

/-! ## The digits -/

/-- A nibble of a byte: `(b >> s) & 15` for `s = 4 - 4 r`. -/
theorem nibble_toNat (b : UInt8) (r : Nat) (hr : r < 2) :
    ((b >>> (4 - 4 * r).toUInt8) &&& 15).toNat = b.toNat / 2 ^ (4 - 4 * r) % 16 := by
  have h15 : ∀ n : Nat, n &&& 15 = n % 16 := fun n ↦ Nat.and_two_pow_sub_one_eq_mod n 4
  interval_cases r <;>
    simp [UInt8.toNat_and, UInt8.toNat_shiftRight, Nat.toUInt8, UInt8.toNat_ofNat, h15, Nat.shiftRight_eq_div_pow]

/-- **The statement's digit `i`** of a 32-byte hash, as a nibble of byte `i / 2`. -/
theorem digit_eq (h : List UInt8) (hh : h.length = 32) {i : Nat} (hi : i < 40) :
    _root_.HashSig.ofBigEndian h / 2 ^ (256 - 4 * (i + 1)) % 16 =
      ((digits h)[i]'(by simp [digits]; omega)).toNat := by
  have hb := ofBigEndian_div_mod h hh (q := i / 2) (by omega)
  rw [show 32 - 1 - i / 2 = 31 - i / 2 by omega] at hb
  have hs : 256 - 4 * (i + 1) = 8 * (31 - i / 2) + (4 - 4 * (i % 2)) := by omega
  simp only [digits, List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (show i / 2 < h.length by omega), Option.getD_some]
  rw [nibble_toNat _ _ (Nat.mod_lt _ (by omega)), ← hb, hs, pow_add, pow_mul,
    ← Nat.div_div_eq_div_mul]
  have h256 : (2 : Nat) ^ 8 = 256 := rfl
  rw [h256]
  generalize _root_.HashSig.ofBigEndian h / 256 ^ (31 - i / 2) = X
  rcases Nat.mod_two_eq_zero_or_one i with h2 | h2
  · rw [h2]; simp; omega
  · rw [h2]; simp

/-- **The statement's digits** of a 32-byte hash, its first 40 digits of 4 bits, are `digits`'
nibbles. -/
theorem digits_eq_hash (h : List UInt8) (hh : h.length = 32) :
    _root_.HashSig.base2b h 4 40 = (digits h).map UInt8.toNat := by
  apply List.ext_getElem (by simp [digits, _root_.HashSig.base2b])
  intro i h1 h2
  have hi : i < 40 := by simpa [_root_.HashSig.base2b] using h1
  simp only [_root_.HashSig.base2b, hh, List.getElem_map, List.getElem_range]
  exact digit_eq h hh hi

/-- **`codeword` is the statement's test** that the digits sum to `T`. -/
theorem codeword_eq (h : List UInt8) (hh : h.length = 32) :
    codeword h = if (_root_.HashSig.base2b h 4 40).sum = _root_.Sphincs.targetSum
      then some (digits h) else none := by
  rw [digits_eq_hash h hh, codeword]
  rfl

end NativeRustc.Sphincs
