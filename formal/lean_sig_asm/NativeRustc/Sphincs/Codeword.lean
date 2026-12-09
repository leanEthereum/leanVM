module

public import NativeRustc.Sphincs.Address
public import NativeRustc.Digest18

/-!
# `codeword` is the statement's `base_2b` test

On the bytes of a digest, `digits`' chunks are `TargetSum.base2bDigits`' (`getD_digits`), and the
codeword test is the statement's (`codeword_eq`); only a digest's first 18 bytes are read
(`digits_take`).
-/

@[expose] public section

namespace NativeRustc.Sphincs

open _root_.Sphincs
open HashSig (digitSum winternitzBits)

/-- Two bits `6 - 2 r` of byte `q` of a number. -/
theorem div_pow_mod4 (d q r : Nat) (hr : r < 4) :
    d / 2 ^ (8 * q + (6 - 2 * r)) % 4 = d / 256 ^ q % 256 / 2 ^ (6 - 2 * r) % 4 := by
  rw [pow_add, pow_mul, ← Nat.div_div_eq_div_mul, show (2 : Nat) ^ 8 = 256 from rfl]
  generalize d / 256 ^ q = y
  interval_cases r <;> simp <;> omega

/-- **Chunk `i` of a digest's bytes** is `base2bDigits`' digit `i`. -/
theorem getD_digits (D : Digest) {i : Nat} (hi : i < 72) :
    ((digits (le18s D)).getD i 0).toNat = (TargetSum.base2bDigits D ⟨i, hi⟩).val := by
  have hl := length_le18s D
  have hq : i / 4 < 18 := by omega
  have hr : 6 - 2 * (i % 4) < 8 := by omega
  rw [TargetSum.base2bDigits, BitVec.val_toFin, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow,
    winternitzBits, ← leNat_le18s,
    show 8 * (i / 4) + 6 - 2 * (i % 4) = 8 * (i / 4) + (6 - 2 * (i % 4)) by omega,
    div_pow_mod4 _ _ _ (Nat.mod_lt _ (by omega)), leNat_div_mod _ (by omega)]
  rw [digits, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
  simp only [Option.map_some, Option.getD_some]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  rw [UInt8.toNat_and, UInt8.toNat_shiftRight, Nat.toUInt8_eq, UInt8.toNat_ofNat',
    Nat.mod_eq_of_lt (by omega : 6 - 2 * (i % 4) < 2 ^ 8), Nat.mod_eq_of_lt hr,
    Nat.shiftRight_eq_div_pow]
  simp only [UInt8.reduceToNat, show (3 : Nat) = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

/-- `digits` reads only a digest's first 18 bytes. -/
theorem digits_take (e : List UInt8) : digits (e.take 18) = digits e := by
  apply List.ext_getElem (by simp [digits])
  intro i h1 h2
  have hi : i < 72 := by simpa [digits] using h1
  simp only [digits, List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
    List.getElem?_take, show i / 4 < 18 by omega, ↓reduceIte]

/-- **`codeword` of a digest's bytes is `TargetSum.decodeDigest`'s test.** -/
theorem codeword_eq (D : Digest) :
    codeword (le18s D) =
      if TargetSum.Valid (TargetSum.base2bDigits D) then some (digits (le18s D)) else none := by
  have hsum : ((digits (le18s D)).map UInt8.toNat).sum = digitSum (TargetSum.base2bDigits D) := by
    rw [HashSig.digitSum]
    congr 1
    apply List.ext_getElem (by simp [digits, chainCount])
    intro i h₁ h₂
    have hi : i < 72 := by simpa [chainCount] using h₂
    rw [List.getElem_ofFn, List.getElem_map, ← getD_digits D hi, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simpa using h₁), Option.getD_some]
  rw [codeword, hsum]
  rfl

end NativeRustc.Sphincs
