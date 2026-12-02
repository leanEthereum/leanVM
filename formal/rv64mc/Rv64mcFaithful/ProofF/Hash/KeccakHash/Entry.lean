/-
  Rv64mcFaithful.ProofF.Hash.KeccakHash.Entry

  `keccak_hash`'s entry (labels 0 to 50): the prologue's saves, `memset` of the state to zero, the full blocks'
  bytes `136 q` computed by `mulhu` by the reciprocal of `136` (the legacy `KeccakHashT.full_toNat`), the tail's
  length `n % 136` stored at `sp + 0x30`; to the absorb loop's head with no block absorbed (`Head`, `q > 0`) or,
  with no full block, to the join with the state zero in memory and in registers (`Join`).

  ## Main results

  * `entry_ok`
-/

import Rv64mcFaithful.ProofF.Hash.KeccakHash.Defs

namespace Rv64mc.ProofF.Hash.KeccakHash

open RiscvZkvm.Rv64 Lprog Lprog.RiscV
open Rv64mc.GenF.Verifier.Hash.KeccakHash (Link tmpl)
open Rv64mc.Proof.Hash.KeccakHashP (St)
open Rv64mc.Proof.Runtime.SavedT (Saved)
open Rv64mc.ProofF.RingSwitch (slotOffs slotVals getMem_setMem_off)
open Rv64mc.ProofF.Shared (MemsetGH)

set_option maxHeartbeats 330000 in -- one executor run: 51 instructions, a call, the zero state read through memset
set_option rv_sym.heap true in
/-- **The entry** (labels 0 to 50): to `Head` with no block absorbed, or to `Join` with no full block. -/
theorem entry_ok {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {needS : Nat} (hset : MemsetGH env p L.memset.idx needS)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (h1 : regs .x1 = ret) (h2 : regs .x2 = top) (C : Ctx env top regs m)
    (hneed : env.stackLimit.toNat + (FRAME + needS) ≤ top.toNat) (hst : env.Static m)
    (hhead : ∀ R M, Head env ret top regs m 0 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 102, ret, top⟩ :: rest, R, M⟩)
    (hjoin : ∀ R M, Join env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 992, ret, top⟩ :: rest, R, M⟩) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 0, ret, top⟩ :: rest, regs, m⟩ := by
  have hR : regs .x2 = top := h2
  have hW := C.win
  have hroom := C.room
  have hal := C.al
  have hFR : env.stackLimit.toNat + 0x1f0 ≤ top.toNat := hroom
  have hfull := Proof.Hash.KeccakHashT.full_toNat (regs .x12)
  have hx18 : regs .x11 + ((BinOp.mulhu.eval (regs .x12) 17361641481138401521#64 &&&
      18446744073709551488#64) + (BinOp.mulhu.eval (regs .x12) 17361641481138401521#64 >>> 4 &&&
      18446744073709551608#64)) = regs .x11 + BitVec.ofNat 64 (136 * ((regs .x12).toNat / 136)) := by
    congr 1
    apply BitVec.eq_of_toNat_eq
    rw [hfull, BitVec.toNat_ofNat]
    have := (regs .x12).isLt
    omega
  have hx30 : regs .x12 - ((BinOp.mulhu.eval (regs .x12) 17361641481138401521#64 &&&
      18446744073709551488#64) + (BinOp.mulhu.eval (regs .x12) 17361641481138401521#64 >>> 4 &&&
      18446744073709551608#64)) = BitVec.ofNat 64 ((regs .x12).toNat % 136) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, hfull, BitVec.toNat_ofNat]
    have := (regs .x12).isLt
    omega
  rv_introT hR
  rv_symTH hp stop [102, 992] with [hL] using [hset]
  all_goals have hz := lanes_zero (by omega) (by omega) hret1_16
  all_goals
    have hK : Kept env ret top regs m m1 := by
      have e1 : (top + 18446744073709551120#64).toNat = top.toNat - 0x1f0 := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have e2 : (top + 18446744073709551176#64).toNat = top.toNat - 0x1b8 := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have hf := hret1_14
      simp only [StackW, e1, e2, show (200#64 : Word).toNat = 200 from rfl] at hf
      refine ⟨Rv64mc.ProofF.RingSwitch.saved_frame ?_ hf fun c hc h => ?_, ?_, hret1_15, ?_⟩
      · simp (disch := decide) only [Saved, getMem_setMem_off, MachineState.getMem_setMem_eq, and_true, h1]
      · have := Rv64mc.ProofF.RingSwitch.slot_toNat (top := top) (by omega) hc; omega
      · refine FrameW.trans ?_ hf fun a h => ?_
        · rv_frameTH
        · unfold StackW; omega
      · rw [hret1_18]; simp only [MachineState.code_setMem]
  · have hq : (regs .x12).toNat / 136 = 0 := by
      have := BitVec.lt_def.1 hc; simp only [BitVec.toNat_ofNat] at this; omega
    refine hjoin _ _ ?_
    refine ⟨Kept.body hroom hK ?fr ?st ?code, ⟨rfl, rfl, ?x18, ?h30⟩, ?lanes, ?regs⟩
    case fr => kh_frame hroom
    case st => rv_staticTH
    case code => simp only [MachineState.code_setMem]
    case x18 => exact hx18
    case h30 => rv_mem; exact hx30
    case lanes =>
      intro l hl
      simp (disch := omega) only [getMem_setMem_lane]
      rw [hz l hl, xl, hq, St_zero_getD]
      rfl
    case regs =>
      simp only [JRegs, Tactic.rf, hq, St_zero_getD]
      and_intros <;> rfl
  · have hq : 0 < (regs .x12).toNat / 136 := by
      have := BitVec.le_def.1 hc; simp only [BitVec.toNat_ofNat] at this; omega
    refine hhead _ _ ?_
    refine ⟨Kept.body hroom hK ?fr ?st ?code, ⟨rfl, rfl, ?x18, ?h30⟩, hq, ?x19, ?lanes⟩
    case fr => kh_frame hroom
    case st => rv_staticTH
    case code => simp only [MachineState.code_setMem]
    case x18 => exact hx18
    case h30 => rv_mem; exact hx30
    case x19 => simp [Tactic.rf]
    case lanes =>
      intro l hl
      simp (disch := omega) only [getMem_setMem_lane]
      rw [hz l hl, xl, St_zero_getD]
      rfl

end Rv64mc.ProofF.Hash.KeccakHash
