/-
  Rv64mc.Proof.Hash.KeccakHashT

  The arithmetic of `verifier::hash::keccak_hash(data)`'s block count: the full blocks' bytes computed by `mulhu` by
  the reciprocal of `136` (`full_toNat`, through `mulhu_eval'` and `div136`).

  ## Main results

  * `mulhu_eval'`, `div136`, `full_toNat`
-/

import Rv64mc.Proof.Hash.KeccakFT
import Rv64mc.Spec.Runtime.Mem

namespace Rv64mc.Proof.Hash.KeccakHashT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Hash

/-- `mulhu` as the quotient of the product. -/
theorem mulhu_eval' (a c : Word) : BinOp.mulhu.eval a c = BitVec.ofNat 64 (a.toNat * c.toNat / 2 ^ 64) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.eval, BitVec.truncate_eq_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_mul,
    BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  have ha := a.isLt; have hc := c.isLt
  have h : a.toNat * c.toNat < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' ha hc
  have e : (2 : Nat) ^ 64 * 2 ^ 64 = 2 ^ 128 := by rw [← Nat.pow_add]
  rw [Nat.mod_eq_of_lt (show a.toNat < 2 ^ 128 by omega), Nat.mod_eq_of_lt (show c.toNat < 2 ^ 128 by omega),
    Nat.mod_eq_of_lt (show a.toNat * c.toNat < 2 ^ 128 by omega)]

/-- The quotient by `136` as a product by its reciprocal. -/
theorem div136 {j : Nat} (hj : j < 2 ^ 64) : j * 17361641481138401521 / 2 ^ 64 / 2 ^ 7 = j / 136 := by
  rw [Nat.div_div_eq_div_mul, show (2 : Nat) ^ 64 * 2 ^ 7 = 2361183241434822606848 from rfl]
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 136 ∧ j = 136 * q + r :=
    ⟨j / 136, j % 136, Nat.mod_lt _ (by omega), (Nat.div_add_mod j 136).symm⟩
  rw [show (136 * q + r) / 136 = q by omega]
  apply Nat.div_eq_of_lt_le <;> omega

/-- The bytes of the full blocks, computed by `mulhu`: `136` times the blocks. -/
theorem full_toNat (len : Word) :
    ((BinOp.mulhu.eval len 17361641481138401521#64 &&& 18446744073709551488#64) +
      (BinOp.mulhu.eval len 17361641481138401521#64 >>> 4 &&& 18446744073709551608#64)).toNat =
      136 * (len.toNat / 136) := by
  rw [show (18446744073709551488#64 : Word) = BitVec.allOnes 64 <<< 7 by decide,
    show (18446744073709551608#64 : Word) = BitVec.allOnes 64 <<< 3 by decide,
    ← BitVec.shiftLeft_ushiftRight, ← BitVec.shiftLeft_ushiftRight, mulhu_eval',
    show (17361641481138401521#64 : Word).toNat = 17361641481138401521 from rfl]
  have hl := len.isLt
  have hq := div136 hl
  have h1 : len.toNat * 17361641481138401521 / 2 ^ 64 < 2 ^ 64 := by omega
  generalize len.toNat * 17361641481138401521 / 2 ^ 64 = h at hq h1 ⊢
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight,
    BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1]
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
    Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, show (2 : Nat) ^ 4 * 2 ^ 3 = 2 ^ 7 from rfl, hq]
  have : len.toNat / 136 < 2 ^ 58 := by omega
  omega

end Rv64mc.Proof.Hash.KeccakHashT
