module

public import X86.Pilot.PBitsDefs

/-!
# `put_bits`: the bit the binary writes

The binary takes bit `j` of `v = hi * 2^64 + lo` as `(j & 64 ? hi : lo) >> (j mod 64) & 1` (`shrx`, `cmovne`):
`bit_eval` equates it with `bitOf`, `v >> (j mod 128) & 1`.
-/

namespace X86.Pilot.PBits

open X86 X86.Sym

@[expose] public section

theorem bitOf_lo {lo hi : BitVec 64} {j : Nat} (h : j % 128 < 64) : bitOf lo hi j = lo.toNat / 2 ^ (j % 64) % 2 := by
  unfold bitOf
  have e : j % 128 = j % 64 := by omega
  rw [e]
  have hs : j % 64 < 64 := Nat.mod_lt _ (by decide)
  have e2 : hi.toNat * 2 ^ 64 + lo.toNat = 2 ^ (j % 64) * (hi.toNat * 2 ^ (64 - j % 64)) + lo.toNat := by
    rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ (j % 64)), Nat.mul_assoc, ← Nat.pow_add,
      Nat.add_sub_cancel' (Nat.le_of_lt hs)]
  rw [e2, Nat.mul_add_div (Nat.two_pow_pos _), Nat.add_mod]
  have h2 : hi.toNat * 2 ^ (64 - j % 64) % 2 = 0 := by
    obtain ⟨t, ht⟩ : ∃ t, 64 - j % 64 = t + 1 := ⟨64 - j % 64 - 1, by omega⟩
    rw [ht, Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_mod_left]
  rw [h2, Nat.zero_add, Nat.mod_mod]

theorem bitOf_hi {lo hi : BitVec 64} {j : Nat} (h : 64 ≤ j % 128) : bitOf lo hi j = hi.toNat / 2 ^ (j % 64) % 2 := by
  unfold bitOf
  have e : j % 128 = 64 + j % 64 := by omega
  rw [e, Nat.pow_add, ← Nat.div_div_eq_div_mul, Nat.mul_comm, Nat.mul_add_div (Nat.two_pow_pos _),
    Nat.div_eq_of_lt lo.isLt, Nat.add_zero]

theorem and64 : ∀ x < 256, (x &&& 64 = 0 ↔ x % 128 < 64) := by decide +kernel

/-- **The binary's bit** at `j < 2^32`. -/
theorem bit_eval [Labels] {E : Env} {lo hi : BitVec 64} {j : Nat} (hc : E.regs .rcx = BitVec.ofNat 64 j)
    (h14 : E.regs .r14 = hi) (h15 : E.regs .r15 = lo) (hj : j < 2 ^ 32) :
    (Sym.bin .and .W32 (.ite (.not (.cmp .eq .W8 (.bin .and .W8 (.reg .rcx) (.lit 64)) (.lit 0)))
      (.bin .shr .W64 (.reg .r14) (.reg .rcx)) (.bin .shr .W64 (.reg .r15) (.reg .rcx))) (.lit 1)).eval E =
      BitVec.ofNat 64 (bitOf lo hi j) := by
  have hs : shiftCount .W64 (BitVec.ofNat 64 j) = j % 64 := by
    unfold shiftCount shiftMask low
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, show (0x3f : Nat) = 2 ^ 6 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
    simp only [Width.bits]
    omega
  have hb : CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (BitVec.ofNat 64 j) (BitVec.ofNat 64 64))
      (BitVec.ofNat 64 0) = decide (j % 128 < 64) := by
    have e := and64 (j % 256) (Nat.mod_lt _ (by decide))
    rw [show j % 256 % 128 = j % 128 by omega] at e
    have hj64 : j % 2 ^ 64 = j := Nat.mod_eq_of_lt (by omega)
    unfold CmpOp.apply BinOp.apply low ext
    simp only [Width.bits]
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← e, ← BitVec.toNat_inj]
    simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat, hj64, Nat.reducePow, Nat.reduceMod]
    have hlt : j % 256 &&& 64 < 256 := Nat.lt_of_le_of_lt Nat.and_le_left (Nat.mod_lt _ (by decide))
    rw [Nat.mod_eq_of_lt (Nat.lt_trans hlt (by decide)), Nat.mod_eq_of_lt hlt]
  simp only [Sym.eval, SBool.eval, hc, h14, h15, hb]
  apply BitVec.eq_of_toNat_eq
  by_cases hl : j % 128 < 64
  · simp only [hl, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, bitOf_lo hl]
    simp only [BinOp.apply, low, ext, hs, Width.bits, BitVec.setWidth_eq, BitVec.ushiftRight_eq,
      BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.reducePow,
      Nat.reduceMod, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
    omega
  · simp only [hl, decide_false, Bool.not_false, ↓reduceIte, bitOf_hi (Nat.le_of_not_lt hl)]
    simp only [BinOp.apply, low, ext, hs, Width.bits, BitVec.setWidth_eq, BitVec.ushiftRight_eq,
      BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.reducePow,
      Nat.reduceMod, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
    omega

end

end X86.Pilot.PBits
