module

public import NativeRustc.Sphincs.Model
public import NativeRustc.Digest
public import Statement.LeanSphincs

/-!
# The address is FIPS 205's

`u32::to_be_bytes` and `u64::to_be_bytes` are `bigEndianBytes` (`be32_eq`, `be64_eq`); every
address the Rust code builds (`adrs`) is the statement's `Address.toBytes` of the address of its
words (`adrs_eq`).
-/

@[expose] public section

namespace NativeRustc.Sphincs

open _root_.Sphincs
open HashSig (bigEndianBytes)

/-! ## Big-endian bytes -/

/-- **`u32::to_be_bytes`** is `bigEndianBytes 4`. -/
theorem be32_eq (x : UInt32) : be32 x = bigEndianBytes 4 (BitVec.ofNat 32 x.toNat) := by
  have hx := x.toNat_lt
  apply List.ext_getElem (by simp [be32, bigEndianBytes])
  intro i h1 h2
  have hi : i < 4 := by simpa [be32] using h1
  apply UInt8.toNat_inj.mp
  interval_cases i <;>
    simp [be32, bigEndianBytes, UInt8.toNat_ofBitVec, BitVec.extractLsb'_toNat,
      UInt32.toNat_toUInt8, UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow]

/-- **`u64::to_be_bytes`** is `bigEndianBytes 8`. -/
theorem be64_eq (x : UInt64) : be64 x = bigEndianBytes 8 (BitVec.ofNat 64 x.toNat) := by
  have hx := x.toNat_lt
  apply List.ext_getElem (by simp [be64, bigEndianBytes])
  intro i h1 h2
  have hi : i < 8 := by simpa [be64] using h1
  apply UInt8.toNat_inj.mp
  interval_cases i <;>
    simp [be64, bigEndianBytes, UInt8.toNat_ofBitVec, BitVec.extractLsb'_toNat,
      UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]

/-- The layer's byte. -/
theorem be8_eq (layer : Nat) : bigEndianBytes 1 (BitVec.ofNat 8 layer) = [layer.toUInt8] := by
  apply List.ext_getElem (by simp [bigEndianBytes])
  intro i h1 h2
  have hi : i = 0 := by simpa [bigEndianBytes] using h1
  subst hi
  apply UInt8.toNat_inj.mp
  simp [bigEndianBytes, Nat.toUInt8_eq, UInt8.toNat_ofNat']
  exact UInt8.toNat_ofNat' (n := layer)

/-- **The address's bytes are the statement's** for the words' numbers. -/
theorem adrs_eq {layer : Nat} {tree : UInt64} {t : UInt8} {kp w2 w3 : UInt32} {aty : AddressType}
    {treeN kpN w2N w3N : Nat} (ht : t.toNat = aty.word) (htr : tree.toNat = treeN)
    (hkp : kp.toNat = kpN) (hw2 : w2.toNat = w2N) (hw3 : w3.toNat = w3N) :
    adrs layer tree t kp w2 w3 = (makeAddress layer treeN aty kpN w2N w3N).toBytes := by
  subst htr hkp hw2 hw3
  have hty : t = UInt8.ofNat aty.word := by
    apply UInt8.toNat_inj.mp
    rw [ht, UInt8.toNat_ofNat', Nat.mod_eq_of_lt]
    rw [← ht]; exact t.toNat_lt
  rw [adrs, Address.toBytes, makeAddress, be32_eq, be32_eq, be64_eq, be32_eq, be8_eq, hty]
  simp only [List.cons_append, List.nil_append, List.append_assoc]

end NativeRustc.Sphincs
