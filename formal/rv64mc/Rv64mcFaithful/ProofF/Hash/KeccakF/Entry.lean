/-
  Rv64mcFaithful.ProofF.Hash.KeccakF.Entry

  `keccak_f`'s entry (labels 0 to 57): the prologue's saves (`saves`), `memcpy` of the round constants from the
  static data to `sp + 0x90` (`entry_call`, to `Copied`: the copy is the legacy `RCAt`, `copied_of`), then the
  state's lanes loaded into the round loop's registers and slots and the tables' addresses set (`entry_load`, to
  `Head` with `24` rounds left).

  ## Main definitions

  * `Copied`, `saves`

  ## Main results

  * `saves_getMem`, `copied_of`, `entry_call`, `entry_load`
-/

import Rv64mcFaithful.ProofF.Hash.KeccakF.Cut

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Rv64mc.ProofF.Hash.KeccakF

open RiscvZkvm.Rv64 Lprog Lprog.RiscV
open Rv64mc.GenF.Verifier.Hash.KeccakF (Link tmpl d_c192_f8e6964a_words d_c200_f4afdee4_words
  d_c100_179d68cc_words)
open Rv64mc.Proof.Hash.KeccakF (stAt RCAt thetaR piR rcAt_of_copy)
open Rv64mc.Proof.Runtime.SavedT (Saved)
open Rv64mc.ProofF.RingSwitch (slotOffs slotVals saved_frame getMem_setMem_off slot_toNat)
open Rv64mc.ProofF.BytecodeNew (MemcpyGH)

/-- **After `memcpy`** (label 21): the round constants' copy made, the state's lanes `ws` in place. -/
def Copied (env : EnvH) (ret top : Word) (regs : Reg → Word) (m : MachineState) (ws : List Word) (R : Reg → Word)
    (M : MachineState) : Prop :=
  Kept env ret top regs m M ∧ R .x2 = top + 0xfffffffffffffd80#64 ∧ R .x8 = regs .x10 ∧ RCAt top M ∧
    ∀ j < 25, M.getMem (regs .x10 + BitVec.ofNat 64 (8 * j)) = ws.getD j 0

/-- The prologue's memory: `ra` and `s0` to `s11` at `top - 8` to `top - 0x68` (labels 1 to 13). -/
def saves (top : Word) (regs : Reg → Word) (m : MachineState) : MachineState :=
  ((((((((((((m.setMem (top + 18446744073709551608#64) (regs .x1)).setMem (top + 18446744073709551600#64)
    (regs .x8)).setMem (top + 18446744073709551592#64) (regs .x9)).setMem (top + 18446744073709551584#64)
    (regs .x18)).setMem (top + 18446744073709551576#64) (regs .x19)).setMem (top + 18446744073709551568#64)
    (regs .x20)).setMem (top + 18446744073709551560#64) (regs .x21)).setMem (top + 18446744073709551552#64)
    (regs .x22)).setMem (top + 18446744073709551544#64) (regs .x23)).setMem (top + 18446744073709551536#64)
    (regs .x24)).setMem (top + 18446744073709551528#64) (regs .x25)).setMem (top + 18446744073709551520#64)
    (regs .x26)).setMem (top + 18446744073709551512#64) (regs .x27)

/-- A word outside the 104 bytes below `top` is kept by the prologue. -/
theorem saves_getMem {top a : Word} {regs : Reg → Word} {m : MachineState} (ht : 104 ≤ top.toNat)
    (ha : a.toNat < top.toNat - 104 ∨ top.toNat ≤ a.toNat) : (saves top regs m).getMem a = m.getMem a := by
  have hne : ∀ c ∈ slotOffs, a ≠ top + c := fun c hc h => by
    have := slot_toNat ht hc; rw [← h] at this; omega
  simp only [slotOffs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hne
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13⟩ := hne
  simp only [saves, MachineState.getMem_setMem_ne n1, MachineState.getMem_setMem_ne n2,
    MachineState.getMem_setMem_ne n3, MachineState.getMem_setMem_ne n4, MachineState.getMem_setMem_ne n5,
    MachineState.getMem_setMem_ne n6, MachineState.getMem_setMem_ne n7, MachineState.getMem_setMem_ne n8,
    MachineState.getMem_setMem_ne n9, MachineState.getMem_setMem_ne n10, MachineState.getMem_setMem_ne n11,
    MachineState.getMem_setMem_ne n12, MachineState.getMem_setMem_ne n13]

/-- **`Copied` from `memcpy`'s postcondition** after the prologue. -/
theorem copied_of {env : EnvH} {L : Link} {ret top : Word} {regs R : Reg → Word} {m m1 : MachineState}
    {ws : List Word} (h1 : regs .x1 = ret) (C : Ctx env L top regs m) (hst : env.Static m)
    (hrcd : DataWords env (L.d_c192_f8e6964a.hi + L.d_c192_f8e6964a.lo) d_c192_f8e6964a_words)
    (hr1 : (L.d_c192_f8e6964a.hi + L.d_c192_f8e6964a.lo).toNat % 8 = 0)
    (hr3 : (L.d_c192_f8e6964a.hi + L.d_c192_f8e6964a.lo).toNat + 192 ≤ env.stackLimit.toNat)
    (hws : ∀ j < 25, m.getMem (regs .x10 + BitVec.ofNat 64 (8 * j)) = ws.getD j 0)
    (hf : ∀ a, ¬ StackW env (top + 18446744073709550976#64)
      (fun a => (top + 18446744073709551120#64).toNat / 8 * 8 ≤ a.toNat ∧
        a.toNat < (top + 18446744073709551120#64).toNat + (192#64).toNat) a →
      m1.getMem a = (saves top regs m).getMem a)
    (hs : env.Static m1)
    (hcp : ∀ k < (192#64).toNat, m1.getByte (top + 18446744073709551120#64 + BitVec.ofNat 64 k) =
      (saves top regs m).getByte (L.d_c192_f8e6964a.hi + L.d_c192_f8e6964a.lo + BitVec.ofNat 64 k))
    (hc : m1.code = (saves top regs m).code) (h2 : R .x2 = top + 0xfffffffffffffd80#64)
    (h8 : R .x8 = regs .x10) : Copied env ret top regs m ws R m1 := by
  have hW := C.win
  have hroom := C.room
  have hal := C.al
  have hdst := C.dst
  have hsl := hW.stackLimit_ge
  have hly := env.layout
  have htop := hW.top_le
  have hfit : (regs .x10).toNat + 200 < 2 ^ 64 := by omega
  have e280 : (top + 18446744073709550976#64).toNat = top.toNat - 0x280 := toNat_neg rfl (by omega)
  have e1f0 : (top + 18446744073709551120#64).toNat = top.toNat - 0x1f0 := toNat_neg rfl (by omega)
  have t192 : (192#64 : Word).toNat = 192 := rfl
  simp only [StackW, e280, e1f0, t192] at hf
  rw [t192] at hcp
  -- the state is outside the frame
  have hst8 : ∀ j < 25, m1.getMem (regs .x10 + BitVec.ofNat 64 (8 * j)) = ws.getD j 0 := fun j hj => by
    have e : (regs .x10 + BitVec.ofNat 64 (8 * j)).toNat = (regs .x10).toNat + 8 * j := toNat_add_ofNat (by omega)
    rw [hf _ (by rw [e]; omega), saves_getMem (by omega) (by rw [e]; omega)]
    exact hws j hj
  refine ⟨⟨?sv, ?fr, hs, by rw [hc]; simp only [saves, MachineState.code_setMem]⟩, h2, h8, ?rc, hst8⟩
  case sv =>
    refine saved_frame (X := saves top regs m) ?_ hf fun c hc' => ?_
    · simp (disch := decide) only [Saved, saves, getMem_setMem_off,
        MachineState.getMem_setMem_eq, and_true, h1]
    · have := slot_toNat (top := top) (by omega) hc'; beta_reduce; omega
  case fr =>
    intro a ha
    have hs1 : ¬ (top.toNat - 104 ≤ a.toNat ∧ a.toNat < top.toNat) := fun h => ha (.inl ⟨by omega, h.2⟩)
    rw [hf _ (fun h => ha (by unfold StackW stateW; omega)), saves_getMem (by omega) (by omega)]
  case rc =>
    have hN : env.Static (saves top regs m) := by
      unfold saves
      rv_staticTH
    refine rcAt_of_copy (by rw [e1f0]; omega) (by rw [e1f0]; omega) hr1 (by omega) hcp fun c hc' => ?_
    have hm := hrcd c (by simp [d_c192_f8e6964a_words]; omega)
    rw [env.static_data _ hN _ hm, ← List.getD_eq_getElem _ 0, rc_words c hc']

set_option rv_sym.heap true in
/-- **The prologue and `memcpy`** (labels 0 to 20): to label 21 with `Copied`. -/
theorem entry_call {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {needC : Nat} (hcpy : MemcpyGH env p L.memcpy.idx needC)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {ws : List Word} (h1 : regs .x1 = ret) (h2 : regs .x2 = top) (C : Ctx env L top regs m)
    (hneed : env.stackLimit.toNat + (640 + needC) ≤ top.toNat) (hst : env.Static m)
    (hrcd : DataWords env (L.d_c192_f8e6964a.hi + L.d_c192_f8e6964a.lo) d_c192_f8e6964a_words)
    (hrc : (L.d_c192_f8e6964a.hi + L.d_c192_f8e6964a.lo).toNat % 8 = 0 ∧
      inWindow (L.d_c192_f8e6964a.hi + L.d_c192_f8e6964a.lo) 192 = true ∧
      (L.d_c192_f8e6964a.hi + L.d_c192_f8e6964a.lo).toNat + 192 ≤ env.stackLimit.toNat)
    (hws : ∀ j < 25, m.getMem (regs .x10 + BitVec.ofNat 64 (8 * j)) = ws.getD j 0)
    (hk : ∀ R M, Copied env ret top regs m ws R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 42, ret, top⟩ :: rest, R, M⟩) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 0, ret, top⟩ :: rest, regs, m⟩ := by
  have hR : regs .x2 = top := h2
  have hW := C.win
  have hroom := C.room
  have hal := C.al
  have hsal := C.sal
  have hdst := C.dst
  obtain ⟨hr1, hr2, hr3⟩ := hrc
  rv_introT hR
  rv_symTH hp stop [42] with [hL] using [hcpy]
  · rw [show (192#64 : Word).toNat = 192 from rfl]
    refine .inr ⟨?_, .inl ?_⟩
    · rw [show (L.d_c192_f8e6964a.hi + L.d_c192_f8e6964a.lo).toNat / 8 * 8 =
        (L.d_c192_f8e6964a.hi + L.d_c192_f8e6964a.lo).toNat by omega, BitVec.ofNat_toNat, BitVec.setWidth_eq,
        show ((L.d_c192_f8e6964a.hi + L.d_c192_f8e6964a.lo).toNat + 192 + 7) / 8 * 8 -
          (L.d_c192_f8e6964a.hi + L.d_c192_f8e6964a.lo).toNat = 192 by omega]
      exact hr2
    · omega
  exact hk _ _ (copied_of h1 C hst hrcd hr1 hr3 hws hret1_14 hret1_15 hret1_16 hret1_18 rfl rfl)

set_option maxHeartbeats 410000 in -- one executor run: 37 instructions, the 25 lanes read
set_option rv_sym.heap true in
/-- **The lanes loaded** (labels 21 to 57): from `Copied` to the round loop's head with `24` rounds left. -/
theorem entry_load {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {ws : List Word} (C : Ctx env L top regs m)
    (hhead : ∀ R M, Head env L ret top regs m ws 24 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 116, ret, top⟩ :: rest, R, M⟩)
    {R : Reg → Word} {M : MachineState} (hc : Copied env ret top regs m ws R M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 42, ret, top⟩ :: rest, R, M⟩ := by
  obtain ⟨hK, h2, h8, hrc, hst8⟩ := hc
  obtain ⟨hS, hF, hst, hcode⟩ := hK
  have hW := C.win
  have hroom := C.room
  have hal := C.al
  have hsal := C.sal
  have hdst := C.dst
  obtain ⟨hsep, hfit, htop⟩ := C.sep
  have hR : R .x2 = top + 0xfffffffffffffd80#64 ∧ R .x8 = regs .x10 := ⟨h2, h8⟩
  rv_introT hR
  rv_symTH hp stop [116]
  have w0 : M.getMem (regs .x10) = ws.getD 0 0 := by
    have := hst8 0 (by decide); simpa using this
  have w1 : M.getMem (regs .x10 + 8#64) = ws.getD 1 0 := by
    have := hst8 1 (by decide); simpa using this
  have w2 : M.getMem (regs .x10 + 16#64) = ws.getD 2 0 := by
    have := hst8 2 (by decide); simpa using this
  have w3 : M.getMem (regs .x10 + 24#64) = ws.getD 3 0 := by
    have := hst8 3 (by decide); simpa using this
  have w4 : M.getMem (regs .x10 + 32#64) = ws.getD 4 0 := by
    have := hst8 4 (by decide); simpa using this
  have w5 : M.getMem (regs .x10 + 40#64) = ws.getD 5 0 := by
    have := hst8 5 (by decide); simpa using this
  have w6 : M.getMem (regs .x10 + 48#64) = ws.getD 6 0 := by
    have := hst8 6 (by decide); simpa using this
  have w7 : M.getMem (regs .x10 + 56#64) = ws.getD 7 0 := by
    have := hst8 7 (by decide); simpa using this
  have w8 : M.getMem (regs .x10 + 64#64) = ws.getD 8 0 := by
    have := hst8 8 (by decide); simpa using this
  have w9 : M.getMem (regs .x10 + 72#64) = ws.getD 9 0 := by
    have := hst8 9 (by decide); simpa using this
  have w10 : M.getMem (regs .x10 + 80#64) = ws.getD 10 0 := by
    have := hst8 10 (by decide); simpa using this
  have w11 : M.getMem (regs .x10 + 88#64) = ws.getD 11 0 := by
    have := hst8 11 (by decide); simpa using this
  have w12 : M.getMem (regs .x10 + 96#64) = ws.getD 12 0 := by
    have := hst8 12 (by decide); simpa using this
  have w13 : M.getMem (regs .x10 + 104#64) = ws.getD 13 0 := by
    have := hst8 13 (by decide); simpa using this
  have w14 : M.getMem (regs .x10 + 112#64) = ws.getD 14 0 := by
    have := hst8 14 (by decide); simpa using this
  have w15 : M.getMem (regs .x10 + 120#64) = ws.getD 15 0 := by
    have := hst8 15 (by decide); simpa using this
  have w16 : M.getMem (regs .x10 + 128#64) = ws.getD 16 0 := by
    have := hst8 16 (by decide); simpa using this
  have w17 : M.getMem (regs .x10 + 136#64) = ws.getD 17 0 := by
    have := hst8 17 (by decide); simpa using this
  have w18 : M.getMem (regs .x10 + 144#64) = ws.getD 18 0 := by
    have := hst8 18 (by decide); simpa using this
  have w19 : M.getMem (regs .x10 + 152#64) = ws.getD 19 0 := by
    have := hst8 19 (by decide); simpa using this
  have w20 : M.getMem (regs .x10 + 160#64) = ws.getD 20 0 := by
    have := hst8 20 (by decide); simpa using this
  have w21 : M.getMem (regs .x10 + 168#64) = ws.getD 21 0 := by
    have := hst8 21 (by decide); simpa using this
  have w22 : M.getMem (regs .x10 + 176#64) = ws.getD 22 0 := by
    have := hst8 22 (by decide); simpa using this
  have w23 : M.getMem (regs .x10 + 184#64) = ws.getD 23 0 := by
    have := hst8 23 (by decide); simpa using this
  have w24 : M.getMem (regs .x10 + 192#64) = ws.getD 24 0 := by
    have := hst8 24 (by decide); simpa using this
  refine hhead _ _ ⟨Kept.roundW C ⟨hS, hF, hst, hcode⟩ ?hRW ?st ?code,
    ⟨rfl, rfl, rfl, rfl, ?rho, rcAt_roundW C hrc ?hRW⟩, by decide, le_rfl, rfl, ?lanes⟩
  case hRW => rv_frameTH
  case st => rv_staticTH
  case code => simp only [MachineState.code_setMem]; exact hcode
  case rho => rv_mem; rfl
  case lanes =>
    simp only [Lanes, Rv64mc.Proof.Hash.KeccakF.stAt_24, Tactic.rf]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals (rv_mem; simp only [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17,
      w18, w19, w20, w21, w22, w23, w24])

end Rv64mc.ProofF.Hash.KeccakF
