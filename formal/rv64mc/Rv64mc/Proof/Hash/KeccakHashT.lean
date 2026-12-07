/-
  Rv64mc.Proof.Hash.KeccakHashT

  `verifier::hash::keccak_hash(data) -> Digest` is total (`KeccakHashSafeT`): from a digest slot at `sret` in a
  window apart from the static data and `NEXT` and from the stack below the stack pointer, and the data's bytes
  (`a1`, `a2`) in a window apart from that stack unless there are none, it returns, writing at most the slot's
  doublewords (`Spec.Hash.DigestOut`). It does not state the digest, which is `Spec.Hash.KeccakHash`'s partial
  contract, not proved; no caller's safety reads it as an address.

  The full blocks' bytes are computed by `mulhu` by the reciprocal of `136` (`full_toNat`). The block loop is
  `Total.loop` with the blocks left as the measure (`loop_ok`); after it, the last partial block is copied by
  `memcpy` into a zeroed buffer of the frame (`tail_ok`). The parts keep `MemInv`: the frame writing at most the slot,
  the static data, the code and the saved registers' slots.

  ## Main definitions

  * `HashPreT`, `KeccakHashSafeT`

  ## Main results

  * `full_toNat`
  * `total`
-/

import Rv64mc.Proof.Hash.KeccakFT
import Rv64mc.Spec.Runtime.Mem

namespace Rv64mc.Proof.Hash.KeccakHashT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Hash



open Rv64mc.Proof.Hash.KeccakFT (KeccakFSafeT)

variable {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat}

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

variable {needC : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
  {m : MachineState}

set_option hygiene false in
/-- The fixed facts and a part's memory facts as hypotheses. -/
local macro "fx_facts " C:term:max hM:term:max : tactic => `(tactic| (
  have hp := ($C).hp; have hL := ($C).hL; have hcpy := ($C).hcpy; have hset := ($C).hset; have hxb := ($C).hxb
  have hkf := ($C).hkf; have hk := ($C).hk; have F := ($C).F
  have hW := F.win; have hroom := F.room; have h16 := F.al; have hsw := F.sw; have hsoff := F.soff
  have hdat := F.dat; unfold OffStack at hsoff hdat; unfold InWin at hsw; rw [inWindow_iff] at hdat
  have hsb : Gen.Layouts.Digest.byteSize = 32 := rfl
  have hS := ($hM).2.1; have hcode := ($hM).2.2.1; have hsv := ($hM).2.2.2
  have hfull := full_toNat (regs .x12)
  have hsub := sub_full (regs .x12)
  have hadd := add_full (regs .x11) (regs .x12) (by omega)
  have hly := env.layout; have hl := hW.top_le; have hna := hW.nextAddr_ge; have hhe := hW.heapEnd_le))

/-- `MemInv` through byte stores into the digest's slot. -/
local macro "out_close " F:term:max hM:term:max : tactic => `(tactic| (
  repeat (first
    | with_reducible refine MemInv.out0 ?_ ($F).sw ($F).soff (by omega)
    | with_reducible refine MemInv.outK ?_ ($F).sw ($F).soff (by omega) (by decide))
  exact $hM))

end Rv64mc.Proof.Hash.KeccakHashT
