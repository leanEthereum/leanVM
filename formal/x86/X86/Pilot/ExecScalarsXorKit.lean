module

public import X86.Pilot.ExecScalarsDec
public import X86.Sym.ByteChain

/-!
# `cpu::execute::execute_scalars`: word halves and byte tests

A mapped word's low half is the `u32` at its address and its high half the `u32` four bytes on (`trunc_word`,
`shr_word`); `testb r, r` on a register whose low byte is zero (`tst8`).
-/

namespace X86.Pilot.ExecScalarsXorKit

open X86 X86.Sym X86.Pilot.ExecScalarsDec

@[expose] public section

/-- A mapped 4-byte value: the little-endian value of its bytes. -/
theorem wordN4_eq {d : DataMem} {a : BitVec 64} (h : Mapped d a 4) :
    wordN d a 4 =
      BitVec.ofNat 64 (Nat.ofBytes ((List.range 4).map fun t => (d.get? (a + BitVec.ofNat 64 t)).getD 0)) := by
  have hget : ∀ i < 4, d.get? (a + BitVec.ofNat 64 i) = some ((d.get? (a + BitVec.ofNat 64 i)).getD 0) := by
    intro i hi
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (h i hi)
    rw [hy]
    rfl
  unfold wordN
  rw [loadInt_of_get? _ _ 4 _ hget, Option.getD_some, ofBytes_natCast, BitVec.ofInt_natCast]

/-- **A word's halves**: the `u32`s at its address and four bytes on. -/
theorem word_halves {d : DataMem} {a : BitVec 64} (h : Mapped d a 8) :
    word d a = BitVec.ofNat 64 (u32 d a + 2 ^ 32 * u32 d (at' a 4)) := by
  have h4 : Mapped d (at' a 4) 4 := fun i hi => by
    unfold at'
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact h (4 + i) (by omega)
  unfold u32
  rw [word_eq h, wordN4_eq (fun i hi => h i (by omega)), wordN4_eq h4]
  unfold at'
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
    List.cons_append, Nat.ofBytes, List.foldr_cons, List.foldr_nil, BitVec.toNat_ofNat, BitVec.add_assoc,
    Nat.reduceAdd, ← BitVec.ofNat_add]
  apply congrArg
  have := fun t => ((d.get? (a + BitVec.ofNat 64 t)).getD 0).toNat_lt
  have b0 := this 0
  have b1 := this 1
  have b2 := this 2
  have b3 := this 3
  have b4 := this 4
  have b5 := this 5
  have b6 := this 6
  have b7 := this 7
  omega

theorem u32_lt {d : DataMem} {a : BitVec 64} (h : Mapped d a 4) : u32 d a < 2 ^ 32 := by
  unfold u32
  rw [wordN4_eq h]
  have := natOfBytes_lt ((List.range 4).map fun t => (d.get? (a + BitVec.ofNat 64 t)).getD 0)
  simp only [List.length_map, List.length_range] at this
  simp only [BitVec.toNat_ofNat]
  omega

/-- The low half of a mapped word. -/
theorem trunc_word {d : DataMem} {a : BitVec 64} (h : Mapped d a 8) :
    UnOp.apply .trunc .W32 (word d a) = BitVec.ofNat 64 (u32 d a) := by
  have l1 : u32 d a < 2 ^ 32 := u32_lt fun i hi => h i (by omega)
  have l2 : u32 d (at' a 4) < 2 ^ 32 := u32_lt fun i hi => by
    unfold at'
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact h (4 + i) (by omega)
  rw [word_halves h]
  apply BitVec.eq_of_toNat_eq
  simp only [UnOp.apply, ext, low, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Width.bits]
  omega

/-- The high half of a mapped word. -/
theorem shr_word {d : DataMem} {a : BitVec 64} (h : Mapped d a 8) :
    word d a >>> 32 = BitVec.ofNat 64 (u32 d (at' a 4)) := by
  have l1 : u32 d a < 2 ^ 32 := u32_lt fun i hi => h i (by omega)
  have l2 : u32 d (at' a 4) < 2 ^ 32 := u32_lt fun i hi => by
    unfold at'
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact h (4 + i) (by omega)
  rw [word_halves h]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]
  rw [Nat.shiftRight_eq_div_pow]
  omega

/-- **`testb r, r`** on a register by its low byte. -/
theorem tst8 (x : BitVec 64) (n : Nat) (h : low .W8 x = low .W8 (BitVec.ofNat 64 n)) :
    CmpOp.apply .eq .W8 (BinOp.apply .and .W8 x x) (BitVec.ofNat 64 0) = (low .W8 (BitVec.ofNat 64 n) ==
      low .W8 (BitVec.ofNat 64 0)) := by
  simp only [CmpOp.apply, BinOp.apply, BitVec.and_self, low_ext, h]

end

end X86.Pilot.ExecScalarsXorKit
