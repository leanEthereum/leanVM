/-
  Rv64mcFaithful.ProofF.Hash.KeccakHash.Tail

  `keccak_hash`'s last block, first part (labels 496 to 516): the lanes `9` to `14` spilled to the frame, the buffer
  at `sp + 0x100` zeroed by `memset` and the tail `bs.drop (136 q)` copied into it by `memcpy`, to `Buf`.

  ## Main results

  * `tail_ok`
-/

import Rv64mcFaithful.ProofF.Hash.KeccakHash.Defs

namespace Rv64mc.ProofF.Hash.KeccakHash

open RiscvZkvm.Rv64 Lprog Lprog.RiscV
open Rv64mc.GenF.Verifier.Hash.KeccakHash (Link tmpl)
open Rv64mc.Proof.Hash.KeccakHashP (St)
open Rv64mc.ProofF.Shared (MemsetGH MemcpyGH)

set_option rv_sym.heap true in
/-- **The tail copied into the zeroed buffer** (labels 496 to 516), from `Join` to `Buf`. -/
theorem tail_ok {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {needS needC : Nat} (hset : MemsetGH env p L.memset.idx needS)
    (hcpy : MemcpyGH env p L.memcpy.idx needC)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (C : Ctx env top regs m) (hneed : env.stackLimit.toNat + (FRAME + max needS needC) ≤ top.toNat)
    (hk : ∀ R M, Buf env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1034, ret, top⟩ :: rest, R, M⟩)
    {R : Reg → Word} {M : MachineState} (hJ : Join env ret top regs m R M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 992, ret, top⟩ :: rest, R, M⟩ := by
  obtain ⟨hK, ⟨h2, h8, h18, h30⟩, hl, ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14⟩⟩ :=
    hJ
  have hW := C.win
  have hroom := C.room
  have hal := C.al
  have hst := hK.2.2.1
  have hcode := hK.2.2.2
  have hFR : env.stackLimit.toNat + 0x1f0 ≤ top.toNat := hroom
  have hmax1 := Nat.le_max_left needS needC
  have hmax2 := Nat.le_max_right needS needC
  have hR := And.intro h2 (And.intro h8 (And.intro h18 (And.intro r0 (And.intro r1 (And.intro r2 (And.intro r3
    (And.intro r4 (And.intro r5 (And.intro r6 (And.intro r7 (And.intro r8 (And.intro r9 (And.intro r10
    (And.intro r11 (And.intro r12 (And.intro r13 r14))))))))))))))))
  have hq := Nat.div_add_mod (regs .x12).toNat 136
  have hn64 := (regs .x12).isLt
  have hdq : (regs .x11 + BitVec.ofNat 64 (136 * ((regs .x12).toNat / 136))).toNat =
      (regs .x11).toNat + 136 * ((regs .x12).toNat / 136) := by
    rcases Nat.eq_zero_or_pos (regs .x12).toNat with h0 | h0
    · rw [show (regs .x12).toNat / 136 = 0 by omega]; simp
    · obtain ⟨hw, -⟩ := C.data (by omega); exact toNat_add_ofNat (by omega)
  have hremN : (BitVec.ofNat 64 ((regs .x12).toNat % 136)).toNat = (regs .x12).toNat % 136 := by
    rw [BitVec.toNat_ofNat]; omega
  have e1 : (top + 18446744073709551120#64).toNat = top.toNat - 0x1f0 := toNat_add_neg' rfl (by omega)
  have e3 : (top + 18446744073709551376#64).toNat = top.toNat - 0xf0 := toNat_add_neg' rfl (by omega)
  have htop := hW.top_le
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  rv_introT hR
  rv_symTH hp stop [1034] with [hL] using [hset, hcpy]
  -- `memcpy`'s arguments: the tail readable, the buffer in the frame, the two apart
  · rw [h30, hremN]
    rcases Nat.eq_zero_or_pos ((regs .x12).toNat % 136) with h0 | h0
    · exact .inl h0
    obtain ⟨hw, hs⟩ := C.raw (by omega)
    refine .inr ⟨?_, ?_⟩
    · rw [inWindow_iff, BitVec.toNat_ofNat, hdq, Nat.mod_eq_of_lt (by omega)]; omega
    · rw [hdq, e1]; omega
  · rw [h30, hremN, e3, hdq]
    rcases Nat.eq_zero_or_pos ((regs .x12).toNat % 136) with h0 | h0
    · omega
    obtain ⟨hw, hs⟩ := C.raw (by omega)
    omega
  rw [h30, hremN] at hret2_14 hret2_16 hret2_17
  rw [show (136#64 : Word).toNat = 136 from rfl] at hret1_14 hret1_16 hret1_17
  have hrem : (regs .x12).toNat % 136 < 136 := Nat.mod_lt _ (by decide)
  have hW1 : ∀ a, StackW env (top + 18446744073709551120#64) (fun a =>
      (top + 18446744073709551376#64).toNat / 8 * 8 ≤ a.toNat ∧
        a.toNat < (top + 18446744073709551376#64).toNat + 136)
      a → BodyW env top a := fun a h => by unfold StackW at h; rw [e1, e3] at h; unfold BodyW; omega
  have hW2 : ∀ a, StackW env (top + 18446744073709551120#64) (fun a =>
      (top + 18446744073709551376#64).toNat / 8 * 8 ≤ a.toNat ∧
        a.toNat < (top + 18446744073709551376#64).toNat + (regs .x12).toNat % 136) a → BodyW env top a :=
    fun a h => by unfold StackW at h; rw [e1, e3] at h; unfold BodyW; omega
  have hF1 : FrameW (BodyW env top) M m1 := FrameW.trans (by kh_frame hroom) hret1_14 hW1
  have hF2 : FrameW (BodyW env top) M m2 := hF1.trans hret2_14 hW2
  have hK1 : Kept env ret top regs m m1 :=
    Kept.body hroom hK hF1 hret1_15 (by rw [hret1_18]; simp only [MachineState.code_setMem])
  have hK2 : Kept env ret top regs m m2 := Kept.body hroom hK hF2 hret2_15 (by
    rw [hret2_18, hret1_18]; simp only [MachineState.code_setMem])
  have k2 := fun a (h1 : top.toNat - 0x1f0 ≤ a.toNat) (h2 : a.toNat < top.toNat - 0xf0) =>
    hret2_14 a (by unfold StackW; rw [e1, e3]; omega)
  have k1 := fun a (h1 : top.toNat - 0x1f0 ≤ a.toNat) (h2 : a.toNat < top.toNat - 0xf0) =>
    hret1_14 a (by unfold StackW; rw [e1, e3]; omega)
  have sl : ∀ c : Nat, c < 2 ^ 64 → 0xf0 < 2 ^ 64 - c → 2 ^ 64 - c ≤ 0x1f0 →
      top.toNat - 0x1f0 ≤ (top + BitVec.ofNat 64 c).toNat ∧ (top + BitVec.ofNat 64 c).toNat < top.toNat - 0xf0 :=
    fun c h1 h2 h3 => by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  refine hk _ _ ⟨hK2, rfl, rfl, h30, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    fun l hl' => ?_, ?bytes⟩
  case bytes =>
    have hlenB : ((bytesFrom m (regs .x11) (regs .x12).toNat).drop (136 * ((regs .x12).toNat / 136)) ++
        (List.replicate 136 (0 : BitVec 8)).drop ((regs .x12).toNat % 136)).length = 136 := by
      simp only [List.length_append, List.length_drop, length_bytesFrom, List.length_replicate]; omega
    refine ⟨by rw [hlenB, e3]; omega, fun k hk => ?_⟩
    have ek : (top + 18446744073709551376#64 + BitVec.ofNat 64 k).toNat = top.toNat - 0xf0 + k := by
      rw [toNat_add_ofNat (by rw [e3]; omega), e3]
    rw [hlenB] at hk
    by_cases hkr : k < (regs .x12).toNat % 136
    · rw [hret2_16 k hkr, BitVec.add_assoc, ← BitVec.ofNat_add, data_byte C hK1.2.1 (by omega),
        List.getElem_append_left (by simp only [List.length_drop, length_bytesFrom]; omega), List.getElem_drop]
      simp only [bytesFrom, List.getElem_map, List.getElem_range]
    · rw [hret2_17 _ (by rw [ek, e3]; omega) (by rw [ek, e1]; omega), hret1_16 k hk,
        List.getElem_append_right (by simp only [List.length_drop, length_bytesFrom]; omega), List.getElem_drop,
        List.getElem_replicate]
      rfl
  · have h := sl 18446744073709551120 (by decide) (by decide) (by decide)
    rw [k2 _ h.1 h.2, k1 _ h.1 h.2]
    rv_mem
    rfl
  · have h := sl 18446744073709551128 (by decide) (by decide) (by decide)
    rw [k2 _ h.1 h.2, k1 _ h.1 h.2]
    rv_mem
    rfl
  · have h := sl 18446744073709551136 (by decide) (by decide) (by decide)
    rw [k2 _ h.1 h.2, k1 _ h.1 h.2]
    rv_mem
    rfl
  · have h := sl 18446744073709551144 (by decide) (by decide) (by decide)
    rw [k2 _ h.1 h.2, k1 _ h.1 h.2]
    rv_mem
    rfl
  · have h := sl 18446744073709551152 (by decide) (by decide) (by decide)
    rw [k2 _ h.1 h.2, k1 _ h.1 h.2]
    rv_mem
    rfl
  · have h := sl 18446744073709551160 (by decide) (by decide) (by decide)
    rw [k2 _ h.1 h.2, k1 _ h.1 h.2]
    rv_mem
    rfl
  · have h := laneA_toNat (top := top) (by omega) hl'
    rw [k2 (laneA top l) (by rw [h]; omega) (by rw [h]; omega), k1 (laneA top l) (by rw [h]; omega)
      (by rw [h]; omega)]
    simp (disch := omega) only [getMem_setMem_lane]
    exact hl l hl'

end Rv64mc.ProofF.Hash.KeccakHash
