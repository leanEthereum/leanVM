/-
  Rv64mc.Proof.Hash.KeccakF.Tables

  What the `π` loop reads of `keccak_f`'s constant tables, as `Model.keccakPiRust` and `Model.keccakRhoRust`: the `π`
  table's doublewords times eight (`pi_word`), injective (`pi_inj`); the `ρ` table's sign-extended 32-bit words
  (`rho_word`); and the loop's rotation by a register (`rot_reg`).

  ## Main results

  * `pi_word`, `pi_inj`, `pi_lt`, `rho_word`, `rot_reg`
-/

import Rv64mc.Proof.Hash.KeccakF.Round
import Rv64mc.Core.ReprBytes
import Rv64mc.Gen.Tmpl.Verifier.Hash.KeccakF

namespace Rv64mc.Proof.Hash.KeccakF

open RiscvZkvm.Rv64 Lprog Rv64mc.Gen.Verifier.Hash.KeccakF

theorem pi_word : ∀ i < 25,
    d_c200_f4afdee4_words.getD i 0 <<< 3 = BitVec.ofNat 64 (8 * Model.keccakPiRust.getD i 0) := by
  decide

theorem pi_lt : ∀ i < 25, Model.keccakPiRust.getD i 0 < 25 := by decide

theorem pi_inj : ∀ i < 25, ∀ j < 25, i ≠ j → Model.keccakPiRust.getD i 0 ≠ Model.keccakPiRust.getD j 0 := by
  decide

theorem rho_lt : ∀ i < 25, Model.keccakRhoRust.getD i 0 < 64 := by decide

theorem rho_word : ∀ i < 25,
    (UnOp.sext .b4).eval (dwLoad .b4 (d_c100_179d68cc_words.getD (i / 2) 0) (4 * (i % 2))) =
      BitVec.ofNat 64 (Model.keccakRhoRust.getD i 0) := by
  decide

/-- The `π` loop's rotation, by `n` and `-n` masked to six bits. -/
theorem rot_reg (x : BitVec 64) {n : Nat} (hn : n < 64) :
    x <<< (BitVec.ofNat 64 n &&& 63#64).toNat ||| x >>> ((0#64 - BitVec.ofNat 64 n) &&& 63#64).toNat =
      x.rotateLeft n := by
  have h1 : (BitVec.ofNat 64 n &&& 63#64).toNat = n := by
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, show (63#64).toNat = 2 ^ 6 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]; omega
  have h2 : ((0#64 - BitVec.ofNat 64 n) &&& 63#64).toNat = (64 - n) % 64 := by
    rw [BitVec.toNat_and, show (63#64).toNat = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      BitVec.toNat_sub, BitVec.toNat_ofNat]; simp only [BitVec.toNat_ofNat]; omega
  rw [h1, h2, BitVec.rotateLeft_def, Nat.mod_eq_of_lt hn]
  rcases Nat.eq_zero_or_pos n with rfl | h
  · have : x >>> 64 = 0#64 := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
      rw [Nat.div_eq_of_lt x.isLt]
    simp [this]
  · rw [Nat.mod_eq_of_lt (by omega)]

end Rv64mc.Proof.Hash.KeccakF
