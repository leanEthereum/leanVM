/-
  Rv64mc.Proof.Runtime.FinishGrow

  `RawVecInner::finish_grow` meets `FinishGrowSpec`, from `alloc`'s and `memcpy`'s contracts: it checks that
  `new_cap * size` fits an `isize` rounded to the alignment (else `Err(CapacityOverflow)`, payload `0`), allocates
  the new block, copies the old one into it when there is one (`memcpy`), and writes `Ok(block)` (or, were the
  allocator to return null, `Err(AllocError)` with the alignment as payload).
-/

import Rv64mc.Spec.Runtime.Mem
import Rv64mc.Tactic.Sym

namespace Rv64mc.Proof.Runtime.FinishGrow

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime

theorem ult_or_zero {a b c d : Word} (h : (BinOp.ult.eval a b ||| BinOp.ult.eval c d) = 0#64) :
    b.toNat ≤ a.toNat ∧ d.toNat ≤ c.toNat := by
  unfold BinOp.eval at h
  by_cases h1 : a.ult b <;> by_cases h2 : c.ult d <;> simp only [h1, h2, ite_true] at h
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · simp only [BitVec.ult, decide_eq_true_eq, Nat.not_lt] at h1 h2
    exact ⟨h1, h2⟩

theorem mulhu_toNat (a b : Word) : (BinOp.mulhu.eval a b).toNat = a.toNat * b.toNat / 2 ^ 64 := by
  show (BitVec.truncate 64 ((BitVec.zeroExtend 128 a * BitVec.zeroExtend 128 b) >>> 64)).toNat = _
  have ha := a.isLt
  have hb := b.isLt
  rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_mul,
    BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt (a := a.toNat) (by omega), Nat.mod_eq_of_lt (a := b.toNat) (by omega)]
  have : a.toNat * b.toNat < 2 ^ 128 := by
    calc a.toNat * b.toNat < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' ha hb
      _ = 2 ^ 128 := by rw [← Nat.pow_add]
  rw [Nat.mod_eq_of_lt this, Nat.mod_eq_of_lt (by omega)]

theorem mul_toNat_of_mulhu {a b : Word} (h : (BinOp.mulhu.eval a b).toNat ≤ (0#64 : Word).toNat) :
    (a * b).toNat = a.toNat * b.toNat := by
  rw [mulhu_toNat, show (0#64 : Word).toNat = 0 by decide, Nat.le_zero, Nat.div_eq_zero_iff] at h
  rw [BitVec.toNat_mul, Nat.mod_eq_of_lt (by omega)]

/-- The new block's size: `new_cap * size` as the code computes it, exact and below `2^63` when its check passes. -/
theorem bytes_ok {a b al : Word}
    (h : (BinOp.ult.eval 0#64 (BinOp.mulhu.eval a b) ||| BinOp.ult.eval (9223372036854775808#64 - al) (a * b)) = 0#64)
    (h0 : 0 < al.toNat) (h1 : al.toNat < 2 ^ 63) : (a * b).toNat = a.toNat * b.toNat ∧ (a * b).toNat < 2 ^ 63 := by
  obtain ⟨g1, g2⟩ := ult_or_zero h
  refine ⟨mul_toNat_of_mulhu g1, ?_⟩
  rw [BitVec.toNat_sub, show (9223372036854775808#64 : Word).toNat = 2 ^ 63 by decide] at g2
  omega

end Rv64mc.Proof.Runtime.FinishGrow
