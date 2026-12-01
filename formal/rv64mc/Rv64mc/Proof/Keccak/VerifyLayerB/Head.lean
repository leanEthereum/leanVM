/-
  Rv64mc.Proof.Keccak.VerifyLayerB.Head

  The first parts of `verify_layer`'s no-abort proof (`VerifyLayerB`), `VerifyLayerT.Head`'s and the first of
  `VerifyLayerT.Iota`'s with the stop `False` and the callees' second contracts: the product's `next_scalars(47)`
  (`p40B`, `NsW`: no ground challenge waiting, the stream `Placed` by `sp_at`, its `47` elements by `LenEq`), its
  `Err` (`e148B`), the branch on `transcript.checked()` (`p58B`), the projected sum (`p68B`, `SrW`: the range end `47`
  within the product, `16` within `mu`), the point's length check, refuted for a point of `log_steps - 3` elements
  (`p86B`), and the segments' `eq_kernel` of one coordinate (`p98B`, `EkW`: the point's suffix `Placed`). Each
  invariant is `VerifyLayerT`'s with `XB` (the running bound `0`, `cA`, `cB`) and, from the product's `next_scalars`
  to the projected sum, the product's length `47` (at `sp + 0x38`).

  ## Main definitions

  * `S68B`, `S98B`, `S112B`

  ## Main results

  * `e148B`, `p40B`, `p58B`, `p68B`, `p86B`, `p98B`
-/

import Rv64mc.Proof.Keccak.VerifyLayerB.Defs

namespace Rv64mc.Proof.Keccak.VerifyLayerB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.TranscriptOkB (StreamPlaced)
open Rv64mc.Proof.Transcript.SumcheckRoundPolyT (HdrV)
open Rv64mc.Proof.Keccak.VerifyLayerT (Ctx BaseM ClaimT Kp ERegs ProdV G1 SegV S98 base_call base_none base_slot
  base_slot' base_out3 sponge_keep claim_rdc claim_dw claim_out claim_keep tabW_of_vec vec_slice vec_keep3
  next_setMem_frame getMem_setMem_frame suffix_slice tag_keep frame_toNat notIn)
open Rv64mc.Gen.Verifier.Keccak.VerifyLayer (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

set_option rv_sym.heap true in
/-- `Err` of `next_scalars` into the result (`VerifyLayerT.e148`), to `ret_okB`'s return. -/
theorem e148B (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hlim : env.stackLimit.toNat + 720 ≤ top.toNat) (hW : Windows env top m) (hC : Ctx env top regs m)
    (hret : RetB env p i Q ret top rest regs m) :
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
  have ht : ∀ v : Word, (((M.setMem (regs .x10) 18446744073709551615#64).setMem (regs .x10 + 8#64) v).setMem
      (regs .x10 + 16#64) (R .x10)).getMem (regs .x10) = 18446744073709551615#64 := fun v =>
    tag_keep (k := 16) (tag_keep (k := 8) MachineState.getMem_setMem_eq (by omega) (by omega) (by omega))
      (by omega) (by omega) (by omega)
  refine hret _ _ ⟨rfl, base_out3 hB hC hlim, fun h => absurd (ht _) h, fun h => absurd (ht _) h⟩

set_option rv_sym.heap true in
/-- The product polynomial's `next_scalars(47)` with no abort (`VerifyLayerT.p40`): no ground challenge waiting,
    the stream `Placed`, within the budget; on `Ok` its `47` elements. -/
theorem p40B (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needN : Nat} (hnN : 720 + needN ≤ need) (hns : NsW env p L.nextScalars.idx needN)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env regs m)
    (herr : ∀ R M, (R .x2 = top + 18446744073709550896#64 ∧ R .x23 = regs .x10 ∧
      R .x13 = 18446744073709551615#64) ∧ BaseM env ret top regs m M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 148, ret, top⟩ :: rest, R, M⟩)
    (hok : ∀ R M, (Kp top regs R ∧ BaseM env ret top regs m M ∧ HdrV env M (R .x12) (R .x11) (R .x10)) ∧
      XB env regs m cA M ∧ (R .x10).toNat = 47 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 58, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, ERegs top regs R ∧ BaseM env ret top regs m M ∧ XB env regs m 0 M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 40, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hR, hB, hX⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hlim : env.stackLimit.toNat + 720 ≤ top.toNat := by omega
  have hsp := sp_at hCB hC hB hlim
  have hg := hX.2
  have hN := hX.1
  have hfit := hCB.fit
  have hcv := c_vals (nP regs m)
  rv_introT hR
  rv_symT hp stop [148, 58] with [hL, hlim] using [hns]
  · exact .inl hg
  · simp only [Fits, Transcript.NextScalarsB.nsBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte,
      BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    omega
  all_goals
    obtain ⟨hB1, -⟩ := base_call hB hC hlim hret1_14 hret1_34 hret1_15 (fun a ha => by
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
    have hl := hret1_32 hc
    have hn := hret1_33
    simp only [BitVec.add_assoc, BitVec.reduceAdd, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at hl
    simp only [Transcript.NextScalarsB.nsBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte,
      BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at hn
    refine hok _ _ ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hB1, hv⟩, ⟨?_, hret1_31⟩, hl⟩
    unfold cA bNs47
    omega

/-- At the projected sum (instruction 34): `Kp`, `BaseM`, `ProdV`, `XB` within `cA`, the product's `47` elements
    (its length at `sp + 0x38`). -/
def S68B (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  (Kp top regs R ∧ BaseM env ret top regs m M ∧ ProdV env top M) ∧ XB env regs m cA M ∧
    (M.getMem (top + 18446744073709550952#64)).toNat = 47

set_option rv_sym.heap true in
/-- The product's header into the frame, then the branch on `transcript.checked()` (`VerifyLayerT.p58`). -/
theorem p58B (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hlim : env.stackLimit.toNat + 720 ≤ top.toNat) (hal : top.toNat % 16 = 0)
    (hW : Windows env top m) (hC : Ctx env top regs m)
    (hchk : ∀ R M, S68B env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 68, ret, top⟩ :: rest, R, M⟩)
    (hun : ∀ R M, G1B env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 306, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, (Kp top regs R ∧ BaseM env ret top regs m M ∧ HdrV env M (R .x12) (R .x11) (R .x10)) ∧
      XB env regs m cA M ∧ (R .x10).toNat = 47 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 58, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨hR, hB, hv⟩, hX, hl⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hlT := hB.2.1.2.1.lt
  have hwT := hB.2.1.2.1
  rv_introT hR
  have hY := PLift.up (And.intro hB (And.intro hv (And.intro hX hl)))
  clear hB hv hX hl
  rv_symT hp stop [306, 68] with [hlim]
  all_goals
    obtain ⟨hB, ⟨hb, hcap, hl0⟩, hX, hl⟩ := hY.down
    obtain ⟨b1, n1⟩ := base_slot (a := top + 18446744073709550936#64) (v := R .x12) hB hC.tO hlim (by omega)
      (by tn) (by tn)
    obtain ⟨b2, n2⟩ := base_slot (a := top + 18446744073709550944#64) (v := R .x11) b1 hC.tO hlim (by omega)
      (by tn) (by tn)
    obtain ⟨b3, n3⟩ := base_slot (a := top + 18446744073709550952#64) (v := R .x10) b2 hC.tO hlim (by omega)
      (by tn) (by tn)
    have hV : ProdV env top (((M.setMem (top + 18446744073709550936#64) (R .x12)).setMem
        (top + 18446744073709550944#64) (R .x11)).setMem (top + 18446744073709550952#64) (R .x10)) := by
      have := Transcript.NextScalarsT.vecT_stores (a := top + 18446744073709550936#64)
        (Or.inr ⟨by tn, by have := hW.top_le; tn⟩) (by tn) hb hcap hl0
      simpa only [ProdV, BitVec.reduceAdd, BitVec.add_assoc] using this
    have hX3 := xb_store (c := 18446744073709550952#64) (v := R .x10) hC b2 hlim (by decide)
      (xb_store (c := 18446744073709550944#64) (v := R .x11) hC b1 hlim (by decide)
        (xb_store (c := 18446744073709550936#64) (v := R .x12) hC hB hlim (by decide) hX))
  · exact hun _ _ ⟨⟨rfl, rfl, rfl, rfl, b3, hV⟩, xb_mono hX3 (by unfold cB; omega)⟩
  · exact hchk _ _ ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, b3, hV⟩, hX3,
      by rw [MachineState.getMem_setMem_eq]; exact hl⟩

/-- `Placed` through a store into the frame. -/
private theorem placed_set_hd {env : Env} {M : MachineState} {top c v a : Word} {n : Nat}
    (hc : 18446744073709550896 ≤ c.toNat) (hlim : env.stackLimit.toNat + 720 ≤ top.toNat) :
    Runtime.WinB.Placed env (M.setMem (top + c) v) a n = Runtime.WinB.Placed env M a n := by
  unfold Runtime.WinB.Placed
  rw [next_setMem_frame hc hlim]

set_option hygiene false in
/-- The projected sum's precondition read through the iterator's stores. -/
local macro "rd68" : tactic => `(tactic| (
  simp (disch := first | decide | omega | exact hlim | (apply claim_out hC hlim hnx; decide)) only [
    BitVec.add_assoc, BitVec.reduceAdd, Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq,
    getMem_setMem_frame, placed_set_hd]))

-- `rv_symT` over the iterator's four stores and the call, with `Room`'s reads through them, exceeds the default.
set_option maxHeartbeats 650000 in
set_option rv_sym.heap true in
/-- The projected sum with no abort (`VerifyLayerT.p68`): the range end `47` within the product, `16` within
    `mu`, both buffers `Placed`. -/
theorem p68B (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needR : Nat} (hnR : 720 + needR ≤ need)
    (hsr : SrW env p L.sumMapRangeUsizeVerifyLayerClosure0.idx needR)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env regs m)
    (hok : ∀ R M, (Kp top regs R ∧ BaseM env ret top regs m M ∧ ProdV env top M) ∧ XB env regs m cA M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 86, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, S68B env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 68, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨hR, hB, hV⟩, hX, hl47⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hlim : env.stackLimit.toNat + 720 ≤ top.toNat := by omega
  have hCl := claim_keep hB hC (by omega)
  have hmu := tabW_of_vec hCl.2.2.1 hnM
  have hpr := tabW_of_vec hV hnM
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpr
  have hnx : (env.next m).toNat ≤ env.heapEnd.toNat := le_trans hn0 hnM
  have hmu16 : (M.getMem (regs .x15 + 16#64)).toNat = 16 := by
    rw [claim_rdc hB hC (by omega) (c := 16#64) (by decide)]; exact hCB.mu
  have hmuP := (vec_placed hCl.2.2.1 hnM (le_refl _)).resolve_left (by omega)
  have hprP := vec_placed hV hnM (le_refl _)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hprP
  rv_introT hR
  have hY := PLift.up (And.intro hB (And.intro hV (And.intro hmu (And.intro hpr (And.intro hX
    (And.intro hmu16 (And.intro hmuP hprP)))))))
  clear hB hV hCl hmu hpr hX hmu16 hmuP hprP
  rv_symT hp stop [86] with [hL, hlim] using [hsr]
  all_goals obtain ⟨hB, hV, hmu, hpr, hX, hmu16, hmuP, hprP⟩ := hY.down
  · rd68
    exact hmu
  · rd68
    exact hpr
  · rd68
    simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    omega
  · rd68
    omega
  · rd68
    exact hmuP
  · rd68
    exact hprP
  have htop : 720 ≤ top.toNat := by omega
  have hB4 := base_slot' (v := 47#64) (base_slot' (v := 0#64) (base_slot' (v := top + 18446744073709550936#64)
    (base_slot' (v := regs .x15) hB hC.tO hlim hnx (a := top + 18446744073709551056#64) (by tn) (by tn))
    hC.tO hlim hnx (a := top + 18446744073709551064#64) (by tn) (by tn)) hC.tO hlim hnx
    (a := top + 18446744073709551072#64) (by tn) (by tn)) hC.tO hlim hnx (a := top + 18446744073709551080#64)
    (by tn) (by tn)
  have hg := keep1_2 _ (tag_lt hC hB4 htop)
  rw [tag_store hC hB hlim (by decide), tag_store hC hB hlim (by decide), tag_store hC hB hlim (by decide),
    tag_store hC hB hlim (by decide)] at hg
  obtain ⟨hB1, rd⟩ := base_none hB4 hC hlim hret1_14 hret1_17 hret1_15 keep1_1 keep1_2
  have hn4 : (env.next M).toNat ≤ (env.next m1).toNat := by
    have := hret1_14.1
    simp (disch := first | exact hlim | decide) only [next_setMem_frame] at this
    exact this
  exact hok _ _ ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hB1, vec_keep3 hV hn4
    (by kept rd) (by kept rd) (by kept rd)⟩, ⟨by have := hX.1; omega, hg.trans hX.2⟩⟩

/-- `VerifyLayerT.S98` and `XB` within `cA`. -/
def S98B (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  S98 env ret top regs m R M ∧ XB env regs m cA M

-- The point's length facts the executor's `omega` needs to prune `slice_index_fail` exceed the default.
set_option maxHeartbeats 450000 in
set_option rv_sym.heap true in
/-- The point's length against `pack_bits` (`VerifyLayerT.p86`): `slice_index_fail` refuted for a point of
    `log_steps - 3` elements. -/
theorem p86B (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needF : Nat} (hnF : 720 + needF ≤ need)
    (hsf : Runtime.Aborts env p L.sliceIndexFail.idx needF)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', False → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env regs m)
    (hok : ∀ R M, S98B env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 98, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, (Kp top regs R ∧ BaseM env ret top regs m M ∧ ProdV env top M) ∧ XB env regs m cA M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 86, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨hR, hB, hV⟩, hX⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hlim : env.stackLimit.toNat + 720 ≤ top.toNat := by omega
  have hnx : (env.next m).toNat ≤ env.heapEnd.toNat := le_trans hn0 hnM
  have h40 := claim_rdc hB hC (by omega) (c := 40#64) (by decide)
  obtain ⟨w40, a40⟩ := claim_dw hC hW (c := 40#64) (by decide) (by decide)
  have hpl : (M.getMem (regs .x15 + 40#64)).toNat + 3 = (regs .x12).toNat := by rw [h40]; exact hCB.pl
  have hl4 := hCB.l4
  rv_introT hR
  have hY := PLift.up (And.intro hB (And.intro hV hX))
  clear hB hV hX
  rv_symT hp stop [98] with [hL, hlim] using [hsf]
  obtain ⟨hB, hV, hX⟩ := hY.down
  refine hok _ _ ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, h40, rfl, hc,
    base_slot' (base_slot' hB hC.tO hlim hnx (by tn) (by tn)) hC.tO hlim hnx (by tn) (by tn),
    vec_keep3 hV (by simp (disch := first | exact hlim | decide) only [next_setMem_frame]; exact le_refl _)
      (by simp (disch := decide) only [Transcript.getMem_setMem_off])
      (by simp (disch := decide) only [BitVec.add_assoc, BitVec.reduceAdd, Transcript.getMem_setMem_off])
      (by simp (disch := decide) only [BitVec.add_assoc, BitVec.reduceAdd, Transcript.getMem_setMem_off])⟩,
    xb_store hC hB hlim (by decide) (xb_store hC hB hlim (by decide) hX)⟩

/-- At the segment count (instruction 56): `Kp`, `BaseM`, `ProdV`, `SegV`, `XB` within `cB`. -/
def S112B (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  (Kp top regs R ∧ BaseM env ret top regs m M ∧ ProdV env top M ∧ SegV env top M) ∧ XB env regs m cB M

-- `rv_symT` over the call with `eq_kernel`'s second contract (its `Fits` and `Placed` conjuncts) exceeds the default.
set_option maxHeartbeats 500000 in
set_option rv_sym.heap true in
/-- The segments' `eq_kernel` with no abort (`VerifyLayerT.p98`): one coordinate, the point's suffix `Placed`. -/
theorem p98B (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needE : Nat} (hnE : 720 + needE ≤ need) (hek : OpenB.EkW env p L.eqKernel.idx needE)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env regs m)
    (hok : ∀ R M, S112B env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 112, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, S98B env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 98, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨hR, h12, h10, hle, hB, hV⟩, hX⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hlim : env.stackLimit.toNat + 720 ≤ top.toNat := by omega
  have hnx : (env.next m).toNat ≤ env.heapEnd.toNat := le_trans hn0 hnM
  have h32 := claim_rdc hB hC (by omega) (c := 32#64) (by decide)
  obtain ⟨w32, a32⟩ := claim_dw hC hW (c := 32#64) (by decide) (by decide)
  have hpt := vec_slice hC.cC.2.2.2.1 hnx
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpt
  have hsl := suffix_slice (q := m.getMem (regs .x15 + 32#64)) (l := m.getMem (regs .x15 + 40#64)) (k := R .x10)
    (hpt.imp_right fun h => h.2) (by rw [← h12]; exact BitVec.le_def.1 hle)
  rw [← h32, ← h12] at hsl
  have hl1 : (R .x12 - R .x10).toNat = 1 := by
    rw [h10, h12]; exact OpenB.len1 hCB.pl hCB.l4
  have hfit := hCB.fit
  have hcv := c_vals (nP regs m)
  rv_introT hR
  have hY := PLift.up (And.intro hB (And.intro hV (And.intro hsl (And.intro hX (And.intro hl1
    (And.intro hfit (And.intro hcv (And.intro hpt (And.intro h12 (And.intro hle h32))))))))))
  clear hB hV hpt hsl hX hl1 hfit hcv h12 h10 hle h32
  rv_symT hp stop [112] with [hL, hlim] using [hek]
  all_goals obtain ⟨hB, hV, hsl, hX, hl1, hfit, hcv, hpt, h12, hle, h32⟩ := hY.down
  · exact hsl
  · simp only [Multilinear.EqKernelB.eqBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
    rw [hl1]
    have := hX.1
    have := hcv.1
    have := hcv.2.2.2.2.2.2.2.2.2.2
    simp only [Field.ScaledNewB.scaledBudget]
    omega
  · rcases hpt with h0 | ⟨hlv, -, -⟩
    · left
      have e := BitVec.toNat_sub_of_le hle
      have := BitVec.le_def.1 hle
      rw [h12] at this e ⊢
      omega
    · right
      rw [h32, h12]
      exact OpenB.suffix_placed hlv hn0 (by rw [← h12]; exact BitVec.le_def.1 hle)
  have htop : 720 ≤ top.toNat := by omega
  have hsout : ∀ a, Spec.Whir.SretOut Layouts.Vec.byteSize (updReg (Tactic.rf (R .x0) L.s2.hi
      (top + 18446744073709550896#64) (R .x3) (R .x4) (R .x5) (R .x6) (R .x7) (R .x8) (regs .x13)
      (top + 18446744073709551480#64) (M.getMem (regs .x15 + 32#64) + R .x10 <<< 4) (R .x12 - R .x10)
      (R .x10 <<< 4) (R .x14) (R .x15) (R .x16) (R .x17) (R .x18) (R .x19) (regs .x12) (R .x21) (regs .x14)
      (regs .x10) (R .x24) (regs .x11) (R .x26) (regs .x15) (R .x28) (R .x29) (R .x30) (R .x31)) .x1
      (L.base + 224#64)) M a → InRange (top + 18446744073709551480#64) 24 a := fun a ha => by
    simp only [Spec.Whir.SretOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte,
      Layouts.Vec.byteSize] at ha
    exact ha
  have hg := keep1_2 _ (tag_lt hC hB htop) fun h => tag_notIn (c := 18446744073709551480#64) (n := 24) hC hB hlim
    (by decide) (by decide) (hsout _ h)
  have hn := hret1_24
  simp only [Multilinear.EqKernelB.eqBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at hn
  rw [hl1] at hn
  obtain ⟨hB1, rd⟩ := base_call hB hC hlim hret1_14 hret1_25 hret1_15 (fun a ha => by
      have e : (top + 18446744073709551480#64).toNat = top.toNat - 136 := by tn
      have := hsout a ha
      unfold InRange at this
      rw [e] at this
      exact .inl ⟨by omega, by omega⟩) keep1_1
    (sponge_keep hB hC hlim (fun a h1 h2 => keep1_2 a h1 h2) fun a ha => by
      have e : (top + 18446744073709551480#64).toNat = top.toNat - 136 := by tn
      have := hsout a ha
      unfold InRange at this
      rw [e] at this
      exact .inl ⟨by omega, by omega⟩)
  refine hok _ _ ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hB1, vec_keep3 hV hret1_14.1
    (by keptS rd) (by keptS rd) (by keptS rd),
    ⟨hret1_16, ⟨hret1_17, hret1_18, hret1_19, hret1_20⟩, hret1_21⟩⟩, ⟨?_, hg.trans hX.2⟩⟩
  have := hX.1
  have := hcv.1
  have := hcv.2.1
  simp only [Field.ScaledNewB.scaledBudget] at hn
  omega

end Rv64mc.Proof.Keccak.VerifyLayerB
