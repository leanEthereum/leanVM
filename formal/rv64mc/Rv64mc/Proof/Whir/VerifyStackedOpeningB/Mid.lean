/-
  Rv64mc.Proof.Whir.VerifyStackedOpeningB.Mid

  `verify_stacked_opening` (66) with no abort from `sample` to the return (`VerifyStackedOpeningT.midA`'s and
  `midB`'s): `sample` with no abort leaves no ground challenge waiting (`SampleB.PostB`), `powers(gamma, n)` with
  `pwN n` of the heap left (`MInvB`), `dot` over the scales and the values (one length, `n`), and `verify_whir` with no
  abort (`VerifyWhirB.specB`): its `CtxB` from the stream `Placed` (`sp_base66`), the tag `sample` left, the claims'
  weights (`sc_base66`, at most `512` claims) and the heap left (`vwBudget`, `PInvB`).

  ## Main results

  * `midAB`, `midBB`, `midB'`
-/

import Rv64mc.Proof.Whir.VerifyStackedOpeningB.Defs
import Rv64mc.Proof.Whir.VerifyWhirB.MidG

namespace Rv64mc.Proof.Whir.VerifyStackedOpeningB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Proof.Multilinear.OwnSliceT (OwnSlice)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.TranscriptOkB (Ground StreamPlaced)
open Rv64mc.Proof.Whir.VerifyStackedOpeningT (BaseM MInv PInv tr_sample base_call tr_frame base_slot exit_ok
  own_next callV_of)
open Rv64mc.Proof.Whir.VerifyWhirB (SaW PwW vwN qsOf pwN pwN_eq)
open Rv64mc.Gen.Verifier.VerifyStackedOpening (Link tmpl)

set_option rv_sym.heap true in
/-- **`sample` and `powers` with no abort** (steps 59 to 70): to `PInvB`, the tag `sample` left kept by `powers`. -/
theorem midAB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need nS nW : Nat} (hnS : 128 + nS ≤ need) (hnW : 128 + nW ≤ need)
    (hsa : SaW env p L.sample.idx nS) (hpw : PwW env p L.powers.idx nW)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0)
    (hW : Windows env top m) (hre : regs .x2 = top)
    (hpre : VerifyStackedOpeningT.PreT env regs m) {q : Word}
    (hnext : ∀ R M, PInvB env ret top regs m q R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 142, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, MInvB env ret top regs m q R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 118, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hI, hfit⟩
  have hlay := env.layout
  have hlim : env.stackLimit.toNat + 128 ≤ top.toNat := by omega
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, h512, hB, hq⟩ := hI
  have hr := hfit
  unfold rest66 at hr
  simp only [h512, ↓reduceIte] at hr
  have hpwf : (env.next M).toNat + pwN (regs .x15).toNat ≤ env.heapEnd.toNat := by
    generalize vwN (regs .x12).toNat (regs .x15).toNat (qsOf (regs .x12).toNat (regs .x13).toNat) = V at hr
    generalize pwN (regs .x15).toNat = P at hr ⊢
    omega
  have hBc := hB.1.2.1
  have hBn := hB.1.1.1
  have hBe := hB.1.1.2.1
  have hBs := hB.1.2.2.1
  have hBL := PLift.up hB
  have hqL := PLift.up hq
  have hP' := PLift.up hpre
  have hrL := PLift.up hr
  clear hB hq hpre hr hfit
  have hR := And.intro r1 (And.intro r2 (And.intro r3 (And.intro r4 (And.intro r5 (And.intro r6 (And.intro r7
    (And.intro r8 (And.intro r9 (And.intro r10 (And.intro r11 (And.intro r12 r13)))))))))))
  clear r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13
  rv_introT hR
  have hsp : SpongeT env M (regs .x10) := hBL.down.2.1.1
  obtain ⟨s1, s2, s3, s4⟩ := hsp
  obtain ⟨o1, o2⟩ := hBL.down.2.2.1.sponge
  have hsp128 : (top + 18446744073709551488#64).toNat = top.toNat - 128 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have o1' : (regs .x10).toNat + Layouts.Sponge.byteSize ≤ (env.next M).toNat ∨
      (top + 18446744073709551488#64).toNat ≤ (regs .x10).toNat := by omega
  clear o1
  rv_symT hp stop [142] with [hL, hlim] using [hsa, hpw]
  · rw [pwN_eq (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; rfl)]
    have := hret1_21
    omega
  have hpre := hP'.down
  have htr : top.toNat ≤ (regs .x10).toNat := hre ▸ hpre.2.2.1
  have hro : top.toNat ≤ (regs .x11).toNat := hre ▸ hpre.2.2.2.2.2.2.1
  have hO : OwnedT env m top (regs .x10) := hre ▸ hpre.2.1
  have hse := hlay.2.2.2
  have hs1 : ∀ a, Sample.Out (updReg (Tactic.rf (R Reg.x0) L.s3.hi (top + 18446744073709551488#64) (R Reg.x3)
      (R Reg.x4) (R Reg.x5) (R Reg.x6) (R Reg.x7) (regs Reg.x11) (regs Reg.x13) (regs Reg.x10) (R Reg.x11)
      (R Reg.x12) (R Reg.x13) (R Reg.x14) (R Reg.x15) (R Reg.x16) (R Reg.x17) (regs Reg.x12) (regs Reg.x10)
      (regs Reg.x15) (regs Reg.x14) q (regs Reg.x15) (regs Reg.x15) (regs Reg.x25) (regs Reg.x26) (regs Reg.x27)
      (R Reg.x28) (R Reg.x29) (R Reg.x30) (R Reg.x31)) Reg.x1 (L.base + 248#64)) M a →
      InRange (regs .x10) Layouts.Sponge.byteSize a := fun a h => h
  obtain ⟨hT1, hP1⟩ := tr_sample hBL.down hlim htr hs1 ⟨hret1_16, hret1_17, hret1_18, hret1_19⟩ keep1_2
  obtain ⟨hB1, -⟩ := base_call hBL.down hlim htr hro hret1_14 hret1_22 hret1_15 (fun a h => by
    have := hs1 a h; unfold InRange at this ⊢; simp only [Layouts.Sponge.byteSize, Layouts.Transcript.byteSize] at *
    omega) keep1_1 hT1 hP1
  have hn2 := hret2_14.1
  have hout2 : ∀ a, Spec.Whir.SretOut Layouts.Vec.byteSize (updReg (Tactic.rf (r1 Reg.x0) L.s4.hi
      (top + 18446744073709551488#64) (r1 Reg.x3) (r1 Reg.x4) (r1 Reg.x5) (r1 Reg.x6) (r1 Reg.x7) (regs Reg.x11)
      (regs Reg.x13) (top + 18446744073709551488#64) (r1 Reg.x10) (r1 Reg.x11) (regs Reg.x15) (r1 Reg.x14)
      (r1 Reg.x15) (r1 Reg.x16) (r1 Reg.x17) (regs Reg.x12) (regs Reg.x10) (regs Reg.x15) (regs Reg.x14) q
      (regs Reg.x15) (top + 18446744073709551488#64) (regs Reg.x25) (regs Reg.x26) (regs Reg.x27) (r1 Reg.x28)
      (r1 Reg.x29) (r1 Reg.x30) (r1 Reg.x31)) Reg.x1 (L.base + 284#64)) m1 a →
      top.toNat - 128 ≤ a.toNat ∧ a.toNat + 80 < top.toNat := fun a h => by
    have h' : InRange (top + 18446744073709551488#64) 24 a := h
    unfold InRange at h'; omega
  have hnm := hB1.1.1.1
  obtain ⟨hT2, hP2⟩ := tr_frame hB1 hO (by omega : (top + 18446744073709551488#64).toNat ≤ top.toNat) (by omega)
    hret2_14 fun a h => by have := hout2 a h; have := env.stackLimit.isLt; omega
  obtain ⟨hB2, -⟩ := base_call hB1 hlim htr hro hret2_14 hret2_26 hret2_15 (fun a h => .inl (hout2 a h))
    keep2_1 hT2 hP2
  have hq := hqL.down
  have hb2 := hret2_25
  rw [pwN_eq (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; rfl)] at hb2
  have hr := hrL.down
  refine hnext _ _ ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hB2,
    (hq.frame hret1_14 (Nat.le_refl _)).frame hret2_14 (Nat.le_refl _), hret2_23, ?_⟩, ?_, ?_, ?_⟩
  · exact OwnSlice.of_bufT hret2_20 (by rw [← hret2_23]; exact hret2_22) hret2_14.2.1
  · unfold Ground
    rw [keep2_1 _ (Tactic.le_of_toNat (by omega)) fun h => by have := hout2 _ h; omega]
    exact hret1_20
  · exact h512
  · have := hret1_21
    generalize vwN (regs .x12).toNat (regs .x15).toNat (qsOf (regs .x12).toNat (regs .x13).toNat) = V at hr ⊢
    generalize pwN (regs .x15).toNat = P at hr hb2
    omega

/-- `verify_whir`'s no-abort precondition, sealed so that the executor leaves it whole at the call. -/
@[irreducible] def CallVB (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  VerifyWhirB.PreB env regs m

/-- `verify_whir`'s postcondition, sealed likewise. -/
@[irreducible] def PostVB (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) :
    Prop :=
  VerifyWhirT.PostT env regs m r' m'

theorem callVB {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : VerifyWhirB.specB env p i need) :
    HoldsT env p i need (CallVB env) (PostVB env) VerifyWhirT.Out := by
  unfold CallVB PostVB; exact h

set_option rv_sym.heap true in
/-- **`dot` and `verify_whir` with no abort** (steps 71 to 88), then the exit. -/
theorem midBB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need nD nV : Nat} (hnD : 128 + nD ≤ need) (hnV : 128 + nV ≤ need)
    (hdot : HoldsT env p L.dot.idx nD (Multilinear.DotSliceSafeT.PreO env)
      (fun _ m _ m' => True ∧ (env.next m').toNat ≤ (env.next m).toNat + 0))
    (hvw : VerifyWhirB.specB env p L.verifyWhirVerifyStackedOpeningClosure1.idx nV)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (VerifyStackedOpeningT.PostT env) VerifyStackedOpeningT.Out ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0)
    (hW : Windows env top m) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat) (hre : regs .x2 = top)
    (hpre : PreB env regs m) {q : Word} :
    ∀ R M, PInvB env ret top regs m q R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 142, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hI, hg, h512, hfit⟩
  have hlay := env.layout
  have hlim : env.stackLimit.toNat + 128 ≤ top.toNat := by omega
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, hB, hq, hl, hs⟩ := hI
  have hBc := hB.1.2.1
  have hBn := hB.1.1.1
  have hBe := hB.1.1.2.1
  have hBs := hB.1.2.2.1
  have hBL := PLift.up hB
  have hP' := PLift.up hpre
  have hX := PLift.up (And.intro hg hfit)
  clear hB hpre hg hfit
  obtain ⟨-, -, -, hp', hl'⟩ := Runtime.SavedT.hdr_at top 18446744073709551488#64 M
  rw [hl', show (18446744073709551488#64 : Word) + 16#64 = 18446744073709551504#64 from rfl] at hl
  rw [hp', show (18446744073709551488#64 : Word) + 8#64 = 18446744073709551496#64 from rfl] at hs
  have hR := And.intro r1 (And.intro r2 (And.intro r3 (And.intro r4 (And.intro r5 (And.intro r6 (And.intro r7
    (And.intro r8 (And.intro r9 (And.intro r10 (And.intro r11 (And.intro r12 r13)))))))))))
  clear r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13
  rv_introT hR
  have hvw' := callVB hvw
  rv_symT hp stop [178] with [hL, hlim, hl] using [hdot, hvw']
  all_goals
    have hpre := hP'.down
    have htr : top.toNat ≤ (regs .x10).toNat := hre ▸ hpre.1.2.2.1
    have hro : top.toNat ≤ (regs .x11).toNat := hre ▸ hpre.1.2.2.2.2.2.2.1
    have hO : OwnedT env m top (regs .x10) := hre ▸ hpre.1.2.1
    have t512 : (top + 18446744073709551512#64).toNat = top.toNat - 104 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have t520 : (top + 18446744073709551520#64).toNat = top.toNat - 96 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have t528 : (top + 18446744073709551528#64).toNat = top.toNat - 88 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have t488 : (top + 18446744073709551488#64).toNat = top.toNat - 128 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    obtain ⟨b1, n1⟩ := base_slot hBL.down hO hlim hnx (a := top + 18446744073709551512#64) (v := regs .x14)
      (by omega) (by omega)
    obtain ⟨b2, n2⟩ := base_slot b1 hO hlim hnx (a := top + 18446744073709551520#64) (v := regs .x15)
      (by omega) (by omega)
    obtain ⟨b3, n3⟩ := base_slot b2 hO hlim hnx (a := top + 18446744073709551528#64)
      (v := top + 18446744073709551488#64) (by omega) (by omega)
    obtain ⟨hT1, hP1⟩ := tr_frame b3 hO (by omega) (by omega) hret1_14 fun a h => h.elim
    obtain ⟨B3, -⟩ := base_call b3 hlim htr hro hret1_14 hret1_17 hret1_15 (fun a h => h.elim)
      (fun a ha _ => keep1_1 a ha) hT1 hP1
  · have rd : ∀ c : Word, top + 18446744073709551488#64 ≤ top + c → m1.getMem (top + c) =
        (((M.setMem (top + 18446744073709551512#64) (regs Reg.x14)).setMem (top + 18446744073709551520#64)
          (regs Reg.x15)).setMem (top + 18446744073709551528#64) (top + 18446744073709551488#64)).getMem (top + c) :=
      fun c h => keep1_1 _ h
    have t496 : (top + 18446744073709551496#64).toNat = top.toNat - 120 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have t504 : (top + 18446744073709551504#64).toNat = top.toNat - 112 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have w0 : m1.getMem (top + 18446744073709551512#64) = regs .x14 := by
      rw [rd _ (Tactic.le_of_toNat (by omega))]
      simp (disch := decide) only [Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq]
    have w8 : m1.getMem (top + 18446744073709551512#64 + 8#64) = regs .x15 := by
      rw [BitVec.add_assoc, show (18446744073709551512#64 : Word) + 8#64 = 18446744073709551520#64 from rfl,
        rd _ (Tactic.le_of_toNat (by omega))]
      simp (disch := decide) only [Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq]
    have w16 : m1.getMem (top + 18446744073709551512#64 + 16#64) = top + 18446744073709551488#64 := by
      rw [BitVec.add_assoc, show (18446744073709551512#64 : Word) + 16#64 = 18446744073709551528#64 from rfl,
        rd _ (Tactic.le_of_toNat (by omega))]
      rw [MachineState.getMem_setMem_eq]
    have w2 : m1.getMem (top + 18446744073709551488#64 + 16#64) = regs .x15 := by
      rw [BitVec.add_assoc, show (18446744073709551488#64 : Word) + 16#64 = 18446744073709551504#64 from rfl,
        rd _ (Tactic.le_of_toNat (by omega))]
      simp (disch := decide) only [Transcript.getMem_setMem_off]
      exact hl
    have hn1 : (env.next M).toNat ≤ (env.next m1).toNat := by
      have h := hret1_14.1
      rw [n3, n2, n1] at h
      exact h
    have w3 : OwnSlice env m1 (top + 18446744073709551488#64) (m1.getMem (top + 18446744073709551488#64 + 8#64))
        (regs .x15).toNat := by
      rw [BitVec.add_assoc, show (18446744073709551488#64 : Word) + 8#64 = 18446744073709551496#64 from rfl,
        rd _ (Tactic.le_of_toNat (by omega))]
      simp (disch := decide) only [Transcript.getMem_setMem_off]
      exact own_next hs hn1 (by omega)
    have hc := callV_of B3 hpre.1 hre hnx hlim hW.top_le hal (r := updReg (Tactic.rf (r1 Reg.x0) L.s6.hi
      (top + 18446744073709551488#64) (r1 Reg.x3) (r1 Reg.x4) (r1 Reg.x5) (r1 Reg.x6) (r1 Reg.x7) (regs Reg.x11)
      (regs Reg.x13) (regs Reg.x10) (regs Reg.x12) (regs Reg.x13) (r1 Reg.x10) (r1 Reg.x11) (regs Reg.x11)
      (top + 18446744073709551512#64) (r1 Reg.x17) (regs Reg.x12) (regs Reg.x10) (regs Reg.x15) (regs Reg.x14) q
      (regs Reg.x15) (top + 18446744073709551488#64) (regs Reg.x25) (regs Reg.x26) (regs Reg.x27) (r1 Reg.x28)
      (r1 Reg.x29) (r1 Reg.x30) (r1 Reg.x31)) Reg.x1 (L.base + 356#64)) rfl rfl rfl rfl w0 w8 w16 w2 w3
    unfold VerifyStackedOpeningT.CallV at hc
    obtain ⟨hg, hfit⟩ := hX.down
    unfold CallVB VerifyWhirB.PreB
    refine ⟨hc, ⟨?_, ?_, ?_, ?_⟩⟩ <;>
      (try simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, VerifyWhirB.LOf, VerifyWhirB.nOf])
    · exact sp_base66 B3 hpre.1 hre hnx (by omega) hpre.2.1
    · unfold Ground at hg ⊢
      rw [keep1_1 _ (Tactic.le_of_toNat (by omega)), MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
      exact hg
    · rw [w0, w8]
      exact sc_base66 B3 hpre.1 hre hnx (by omega) (hpre.2.2.1 h512)
    · unfold Fits VerifyWhirB.vwBudget
      simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, VerifyWhirB.LOf, VerifyWhirB.nOf]
      rw [w8]
      have := hret1_16
      omega
  · have hpv := hret2_16
    unfold PostVB VerifyWhirT.PostT at hpv
    obtain ⟨hT2, -, hP2⟩ := hpv
    obtain ⟨B4, -⟩ := base_call B3 hlim htr hro hret2_14 hret2_17 hret2_15 (fun a h => .inr h) keep2_1 hT2 hP2
    exact exit_ok env p i L hp hk hstk (by omega) hal hW hre _ _ ⟨⟨rfl, rfl, rfl, rfl⟩, B4⟩

end Rv64mc.Proof.Whir.VerifyStackedOpeningB
