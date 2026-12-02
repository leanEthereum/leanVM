/-
  Rv64mcFaithful.ProofF.Hash.KeccakHash.Pad

  `keccak_hash`'s last block, second part (labels 517 to 582): `0x01` XORed into the byte after the tail, `0x80`
  into the buffer's last byte (`Model.padBlockRust`, `pad_words`), the padded block's seventeen words XORed into the
  state `St bs q`, from `Buf` to `PadIn`.

  ## Main results

  * `pad_ok`
-/

import Rv64mcFaithful.ProofF.Hash.KeccakHash.Defs

namespace Rv64mc.ProofF.Hash.KeccakHash

open RiscvZkvm.Rv64 Lprog Lprog.RiscV
open Rv64mc.GenF.Verifier.Hash.KeccakHash (Link tmpl)
open Rv64mc.Proof.Hash.KeccakHashP (St)
set_option maxHeartbeats 700000 in -- one executor run: 66 instructions, loads through two byte stores
set_option rv_sym.heap true in
/-- **The last block padded and XORed in** (labels 517 to 582), from `Buf` to `PadIn`. -/
theorem pad_ok {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (C : Ctx env top regs m)
    (hk : ∀ R M, PadIn env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1166, ret, top⟩ :: rest, R, M⟩)
    {R : Reg → Word} {M : MachineState} (hB : Buf env ret top regs m R M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1034, ret, top⟩ :: rest, R, M⟩ := by
  obtain ⟨hK, h2, h8, h18, h19, ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, s9, s10, s11, s12, s13, s14⟩, hl, hb⟩ := hB
  have hW := C.win
  have hroom := C.room
  have hal := C.al
  have hst := hK.2.2.1
  have hcode := hK.2.2.2
  have hFR : env.stackLimit.toNat + 0x1f0 ≤ top.toNat := hroom
  have hremN : (BitVec.ofNat 64 ((regs .x12).toNat % 136)).toNat = (regs .x12).toNat % 136 := by
    rw [BitVec.toNat_ofNat]; have := (regs .x12).isLt; omega
  have hrem : (regs .x12).toNat % 136 < 136 := Nat.mod_lt _ (by decide)
  have e3 : (top + 18446744073709551376#64).toNat = top.toNat - 0xf0 := toNat_add_neg' rfl (by omega)
  have hlen := length_bytesFrom m (regs .x11) (regs .x12).toNat
  unfold PadIn at hk
  set bs := bytesFrom m (regs .x11) (regs .x12).toNat with hbs
  clear_value bs
  have htl : (bs.drop (136 * ((regs .x12).toNat / 136))).length = (regs .x12).toNat % 136 := by
    rw [List.length_drop, hlen]; omega
  rw [← htl] at hb
  generalize hrw : BitVec.ofNat 64 ((regs .x12).toNat % 136) = rw at h18 hremN
  obtain ⟨hw16, hw17⟩ := pad_words (b := top + 18446744073709551376#64) (r := rw) (by omega)
    (by rw [htl]; exact hrw.symm) (by rw [e3]; omega) (by rw [e3]; omega) hb rfl
  rw [show top + 18446744073709551376#64 + 128#64 = top + 18446744073709551504#64 by rw [BitVec.add_assoc]; rfl,
    show top + 18446744073709551376#64 + 135#64 = top + 18446744073709551511#64 by rw [BitVec.add_assoc]; rfl]
    at hw17
  have hw16' : ∀ c, 18446744073709551376 ≤ c → c < 18446744073709551504 → c % 8 = 0 →
      (M.setByte (top + 18446744073709551376#64 + rw) (BitVec.truncate 8 (BitVec.zeroExtend 64
        (M.getByte (top + 18446744073709551376#64 + rw)) ^^^ 1#64))).getMem (top + BitVec.ofNat 64 c) =
      Model.fromLeBytes (((Model.padBlockRust (bs.drop (136 * ((regs .x12).toNat / 136)))).drop
        (8 * ((c - 18446744073709551376) / 8))).take 8) := fun c h1 h2 h3 => by
    obtain ⟨k, rfl⟩ : ∃ k, c = 18446744073709551376 + 8 * k := ⟨(c - 18446744073709551376) / 8, by omega⟩
    rw [Nat.add_sub_cancel_left, Nat.mul_div_cancel_left _ (by decide), BitVec.ofNat_add, ← BitVec.add_assoc]
    exact hw16 k (by omega)
  have hA : (top + 18446744073709551376#64 + rw).toNat = top.toNat - 0xf0 + rw.toNat := by
    rw [BitVec.toNat_add, e3]; have := hW.top_le; omega
  have hR := And.intro h2 (And.intro h8 (And.intro h18 (And.intro h19 (And.intro r0 (And.intro r1 (And.intro r2
    (And.intro r3 (And.intro r4 (And.intro r5 (And.intro r6 (And.intro r7 r8)))))))))))
  rv_introT hR
  rv_symTH hp stop [1166]
  refine hk _ _ ⟨Kept.body hroom hK ?fr ?st ?code, rfl, rfl, fun l hl' => ?_⟩
  case fr => rv_frameTH
  case st => rv_staticTH
  case code => simp only [MachineState.code_setMem, MachineState.code_setByte]
  interval_cases l
  all_goals
    have e := hl _ hl'
    simp only [laneA, Nat.reduceMul, Nat.reduceAdd] at e ⊢
    rv_mem
    simp (disch := decide) only [hw16', hw17, s9, s10, s11, s12, s13, s14, e]
    rw [padSt, xor_getD (by rw [Proof.Hash.KeccakHashP.length_St]; decide)]
    simp only [xl, Nat.reduceLT, ite_true, ite_false, Nat.reduceMul, Nat.reduceSub, Nat.reduceDiv]

end Rv64mc.ProofF.Hash.KeccakHash
