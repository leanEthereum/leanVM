/-
  Rv64mc.Proof.Keccak.VerifyLayerT.Head

  The first parts of `verify_layer`'s total proof (`VerifyLayerT`): the return (`ret_ok`, instruction 433), the
  product polynomial's `next_scalars` (`p40`, its `Err` stored by `e148`), the product's header into the frame and
  the branch on `transcript.checked()` (`p58`).

  ## Main definitions

  * `Kp`, `ERegs`, `ProdV`, `G1`

  ## Main results

  * `ret_ok`, `e148`, `p40`, `p58`
-/

import Rv64mc.Proof.Keccak.VerifyLayerT.Base

namespace Rv64mc.Proof.Keccak.VerifyLayerT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.SumcheckRoundPolyT (HdrV)
open Rv64mc.Gen.Verifier.Keccak.VerifyLayer (Link tmpl)

/-- The registers the first parts keep: the stack pointer (`top - 720`), the claim, the step, the depth, the log of
    the steps, the transcript, the result. -/
def Kp (top : Word) (regs : Reg → Word) (R : Reg → Word) : Prop :=
  R .x2 = top + 18446744073709550896#64 ∧ R .x27 = regs .x15 ∧ R .x22 = regs .x14 ∧ R .x9 = regs .x13 ∧
    R .x20 = regs .x12 ∧ R .x25 = regs .x11 ∧ R .x23 = regs .x10

/-- The registers after the prologue (instruction 20): `Kp`, the transcript in `a1`. -/
def ERegs (top : Word) (regs : Reg → Word) (R : Reg → Word) : Prop := Kp top regs R ∧ R .x11 = regs .x11

/-- The product polynomial's header in the frame (`sp + 0x28`) a vector's. -/
def ProdV (env : Env) (top : Word) (M : MachineState) : Prop := VecT env M (top + 18446744073709550936#64) 16

/-- The state at the grind (instruction 153): the stack pointer, the result, the transcript, the claim, `BaseM`,
    `ProdV`. -/
def G1 (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  R .x2 = top + 18446744073709550896#64 ∧ R .x23 = regs .x10 ∧ R .x25 = regs .x11 ∧ R .x27 = regs .x15 ∧
    BaseM env ret top regs m M ∧ ProdV env top M

/-- `instance_weights`' result (`mu`) in the frame (`sp + 0x40`) a vector's. -/
def MuV (env : Env) (top : Word) (M : MachineState) : Prop := VecT env M (top + 18446744073709550960#64) 16

/-- `eq_z` (`sp + 0x70`) a vector's. -/
def EzV (env : Env) (top : Word) (M : MachineState) : Prop := VecT env M (top + 18446744073709551008#64) 16

/-- `eq_lane` (`sp + 0x88`) a vector's. -/
def ElV (env : Env) (top : Word) (M : MachineState) : Prop := VecT env M (top + 18446744073709551032#64) 16

/-- The state at the second `sumcheck` (instruction 215): the stack pointer, the result, the transcript, the claim,
    the first `sumcheck`'s point (`s10`, `s2`, `s1`: capacity, pointer, length), `BaseM`, `MuV`. -/
def G3 (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  R .x2 = top + 18446744073709550896#64 ∧ R .x23 = regs .x10 ∧ R .x25 = regs .x11 ∧ R .x27 = regs .x15 ∧
    HdrV env M (R .x26) (R .x18) (R .x9) ∧ BaseM env ret top regs m M ∧ MuV env top M

/-- The state at the second grind (instruction 348): the stack pointer, the result, the transcript, `t`'s
    pointer and length (`s11`, `s8`) a slice, the point (capacity `s10`, pointer `s2`, its length at `sp`), `BaseM`,
    `MuV`, `EzV`, `ElV`. -/
def G6 (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  R .x2 = top + 18446744073709550896#64 ∧ R .x23 = regs .x10 ∧ R .x25 = regs .x11 ∧
    BufT env M (R .x24) (R .x27) 16 ∧ HdrV env M (R .x26) (R .x18) (M.getMem (top + 18446744073709550896#64)) ∧
    BaseM env ret top regs m M ∧ MuV env top M ∧ EzV env top M ∧ ElV env top M

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

set_option rv_sym.heap true in
/-- **The return** (instruction 433): the saved registers back, `PostT` from `BaseM` and the result's tag. -/
theorem ret_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostT env) Out ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 720 ≤ need) (hal : top.toNat % 16 = 0)
    (hW : Windows env top m) (h2 : regs .x2 = top) :
    ∀ R M, R .x2 = top + 18446744073709550896#64 ∧ BaseM env ret top regs m M ∧
      (M.getMem (regs .x10) ≠ 18446744073709551615#64 → ClaimT env M (regs .x10)) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 866, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hR, ⟨hM, hT, hO, hP⟩, hc⟩
  have hc0 := hM.2.1
  have hn0 := hM.1.1
  rv_introT hR
  rv_introT hM
  have hlim : env.stackLimit.toNat + 720 ≤ top.toNat := by omega
  rv_symT hp with [hlim]
  exact hT.1.2.2.2

/-- The result's tag `-1` kept by stores at its other words. -/
theorem tag_keep {M : MachineState} {S : Word} {k : Nat} {v : Word} (h : M.getMem S = 18446744073709551615#64)
    (hS : S.toNat + 88 < 2 ^ 64) (hk : 0 < k) (hk' : k < 88) :
    (M.setMem (S + BitVec.ofNat 64 k) v).getMem S = 18446744073709551615#64 := by
  rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [toNat_add_ofNat (by omega)]; omega))]
  exact h

set_option rv_sym.heap true in
/-- `Err` of `next_scalars` into the result (instruction 74), to the return. -/
theorem e148 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hlim : env.stackLimit.toNat + 720 ≤ top.toNat) (hW : Windows env top m) (hC : Ctx env top regs m)
    (hret : ∀ R M, R .x2 = top + 18446744073709550896#64 ∧ BaseM env ret top regs m M ∧
      (M.getMem (regs .x10) ≠ 18446744073709551615#64 → ClaimT env M (regs .x10)) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 866, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, (R .x2 = top + 18446744073709550896#64 ∧ R .x23 = regs .x10 ∧ R .x13 = 18446744073709551615#64) ∧
      BaseM env ret top regs m M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 148, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hR, hB⟩
  have hwS := hC.wS
  have haS := hC.aS
  have hlS := hwS.lt
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  rv_introT hR
  rv_symT hp stop [866] with [hlim]
  refine hret _ _ ⟨rfl, base_out3 hB hC hlim, fun h => absurd ?_ h⟩
  rw [tag_keep (k := 16) (tag_keep (k := 8) MachineState.getMem_setMem_eq (by omega) (by omega) (by omega))
    (by omega) (by omega) (by omega)]

set_option rv_sym.heap true in
/-- The product polynomial's `next_scalars(47)` into the frame (`sp + 0xa0`, instruction 23), then the branch on its
    tag: `Err` (instruction 74) or its header in `a2`, `a1`, `a0` (29). -/
theorem p40 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needN : Nat} (hnN : 720 + needN ≤ need)
    (hns : Transcript.NextScalarsT.specT env p L.nextScalars.idx needN)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (herr : ∀ R M, (R .x2 = top + 18446744073709550896#64 ∧ R .x23 = regs .x10 ∧
      R .x13 = 18446744073709551615#64) ∧ BaseM env ret top regs m M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 148, ret, top⟩ :: rest, R, M⟩)
    (hok : ∀ R M, Kp top regs R ∧ BaseM env ret top regs m M ∧ HdrV env M (R .x12) (R .x11) (R .x10) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 58, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, ERegs top regs R ∧ BaseM env ret top regs m M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 40, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hR, hB⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  rv_introT hR
  have hlim : env.stackLimit.toNat + 720 ≤ top.toNat := by omega
  rv_symT hp stop [148, 58] with [hL, hlim] using [hns]
  · exact hB.2.1.1.2.2.2
  all_goals
    obtain ⟨hB1, -⟩ := base_call hB hC hlim hret1_14 hret1_31 hret1_15 (fun a ha => by
      simp only [NextScalar.Out, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, InRange,
        Layouts.ResultVecE.byteSize] at ha
      have e : (top + 18446744073709551056#64).toNat = top.toNat - 560 := by tn
      rcases ha with h | h | h
      · rw [e] at h; exact .inl ⟨by omega, by omega⟩
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr h))) keep1_1 ⟨hret1_16, hret1_17, hret1_18, hret1_19⟩
  · exact herr _ _ ⟨⟨rfl, rfl, rfl⟩, hB1⟩
  · have hv := Transcript.SumcheckT.hdrV_at 18446744073709551056#64 (hret1_30 hc)
    simp only [BitVec.reduceAdd] at hv
    exact hok _ _ ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hB1, hv⟩

set_option rv_sym.heap true in
/-- The product's header into the frame (`sp + 0x28`, instructions 29 to 32), then the branch on
    `transcript.checked()`: the projected sum (instruction 34) or the grind (153). -/
theorem p58 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hlim : env.stackLimit.toNat + 720 ≤ top.toNat) (hal : top.toNat % 16 = 0)
    (hW : Windows env top m) (hC : Ctx env top regs m)
    (hchk : ∀ R M, Kp top regs R ∧ BaseM env ret top regs m M ∧ ProdV env top M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 68, ret, top⟩ :: rest, R, M⟩)
    (hun : ∀ R M, G1 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 306, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, Kp top regs R ∧ BaseM env ret top regs m M ∧ HdrV env M (R .x12) (R .x11) (R .x10) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 58, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hR, hB, hv⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hlT := hB.2.1.2.1.lt
  have hwT := hB.2.1.2.1
  rv_introT hR
  have hX := PLift.up (And.intro hB hv)
  clear hB hv
  rv_symT hp stop [306, 68] with [hlim]
  all_goals
    obtain ⟨hB, hb, hcap, hl⟩ := hX.down
    obtain ⟨b1, n1⟩ := base_slot (a := top + 18446744073709550936#64) (v := R .x12) hB hC.tO hlim (by omega)
      (by tn) (by tn)
    obtain ⟨b2, n2⟩ := base_slot (a := top + 18446744073709550944#64) (v := R .x11) b1 hC.tO hlim (by omega)
      (by tn) (by tn)
    obtain ⟨b3, n3⟩ := base_slot (a := top + 18446744073709550952#64) (v := R .x10) b2 hC.tO hlim (by omega)
      (by tn) (by tn)
    have hV : ProdV env top (((M.setMem (top + 18446744073709550936#64) (R .x12)).setMem
        (top + 18446744073709550944#64) (R .x11)).setMem (top + 18446744073709550952#64) (R .x10)) := by
      have := Transcript.NextScalarsT.vecT_stores (a := top + 18446744073709550936#64)
        (Or.inr ⟨by tn, by have := hW.top_le; tn⟩) (by tn) hb hcap hl
      simpa only [ProdV, BitVec.reduceAdd, BitVec.add_assoc] using this
  · exact hun _ _ ⟨rfl, rfl, rfl, rfl, b3, hV⟩
  · exact hchk _ _ ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, b3, hV⟩

end Rv64mc.Proof.Keccak.VerifyLayerT
