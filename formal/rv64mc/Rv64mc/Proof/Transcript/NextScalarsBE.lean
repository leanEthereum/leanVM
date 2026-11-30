/-
  Rv64mc.Proof.Transcript.NextScalarsBE

  `Transcript::next_scalars` with no abort and an `Err`'s error word not `usize::MAX` (`specBE`): `NextScalarsB.specBL`
  with `ErrOk` (`NextScalarsBE.Loop`) besides, where the slot holds `Err` (`usize::MAX` in its first word), its second
  word, the error's first, is not `usize::MAX`, `Result<(), VerifierError>`'s `Ok` niche. The proof is
  `NextScalarsB.totalL`'s, the exit and the loop from `NextScalarsBE.Loop`, the first call and the assembly copied
  with `PostKBE` for `PostKB`.

  ## Main definitions

  * `PostBE`, `specBE`

  ## Main results

  * `first_okBE`, `keptBE`, `totalE`
-/

import Rv64mc.Proof.Transcript.NextScalarsBE.Loop

namespace Rv64mc.Proof.Transcript.NextScalarsBE

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Runtime.AllocB (allocBudget)
open Rv64mc.Proof.Runtime.ReserveB (ReserveSpecBW reserveBudget)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.TranscriptOkB (Ground StreamPlaced)
open Rv64mc.Proof.Transcript.NextScalarsT (PreT PostT OkVec PostK Ctx BaseR BaseM Base Shunt Hdr LInv SInv FinInv
  CallInv not_iterOut iter_keep baseM_iter tr_words baseM_store baseM_callF hdr_words growOut_hdr vecT_hdr hdr_of_vecT
  baseM_callS sret_spongeT vecT_stores rd_heap2)
open Rv64mc.Gen.Verifier.Transcript.Transcript.NextScalars (Link tmpl)
open Rv64mc.Proof.Transcript.NextScalarsB (nsAt nsBudget PreB PostB PostBL LenOk PostKB IterW LInvB SInvB CallInvB
  FinInvB nsAt_mono nsAt_step nsAt_le le_nsBudget nsAt_one sret_tag store_ok sp_frame)
/-- `NextScalarsB.PostBL` and `ErrOk`. -/
def PostBE (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  NextScalarsB.PostBL env regs m r' m' ∧ ErrOk regs m'

/-- **`Transcript::next_scalars` with no abort, its length bounded and an `Err`'s error not `Ok`'s niche**:
    `NextScalarsB.PreB` to `PostBE`. -/
def specBE (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (NextScalarsB.PreB env) (PostBE env) (NextScalar.Out Layouts.ResultVecE.byteSize)
set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

set_option hygiene false in
/-- `NEXT` read through stores into the frame and into the buffer. -/
local macro "next_thru" : tactic => `(tactic| (
  repeat (rw [Tactic.next_setMem]; rotate_left; exact Tactic.ne_of_toNat (by
    first | (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) | ((try rw [h8b]); omega)))))

-- the iterator's call, `alloc` and the eleven stores before the loop do not fit the default
set_option maxHeartbeats 600000 in
set_option rv_sym.heap true in
/-- The iterator's first call. -/
theorem first_okBE (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needI needA needH needR : Nat} (hnI : 192 + needI ≤ need) (hnA : 192 + needA ≤ need)
    (hnH : 192 + needH ≤ need) (hnR : 192 + needR ≤ need) (hsi : IterW env p L.next.idx needI)
    (hres : ReserveSpecBW env 8 16 p L.reserve.idx needR)
    (hac : HoldsT env p L.alloc.idx needA (fun regs m => AllocPre regs m ∧ Fits env allocBudget regs m)
      (fun regs m r' m' => AllocPost env regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + allocBudget regs m))
    (hhe : Aborts env p L.handleError.idx needH)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostKBE env) (NextScalar.Out Layouts.ResultVecE.byteSize) ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hal : top.toNat % 16 = 0) (hW : Windows env top m) (hC : Ctx env top regs m)
    (hSP : ∀ M, env.Frame top (NextScalar.Out Layouts.ResultVecE.byteSize regs m) m M → StreamPlaced env M (regs .x11))
    (hfit : Fits env nsBudget regs m) :
    ∀ R M, CallInvB env ret top regs m R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 36, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hinv
  have hBM := hinv.1.1.2
  have hg := hinv.2.1
  have hn0 := hinv.2.2
  have hspl := hSP M hBM.1
  have hfit' := hfit
  unfold Fits nsBudget at hfit'
  rv_introT hinv
  rw [← hinv_40] at hinv_19 hinv_20 hinv_21 hinv_22 hinv_23 hinv_24 hinv_25
  rw [← hinv_40] at hinv_26 hinv_27 hinv_28 hinv_29 hinv_30 hinv_31 hg hspl
  have hnM := hinv_9.1
  rv_symT hp stop [40] with [hL, (by omega : env.stackLimit.toNat + 192 ≤ top.toNat)] using [hsi]
  have hlay := env.layout
  have hsp : (top + 18446744073709551424#64).toNat = top.toNat - 192 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hT1 : TranscriptAtT env m1 (regs .x11) :=
    hinv_40 ▸ ⟨⟨hret1_16, hret1_17, hret1_18, hret1_19⟩, hret1_20, hret1_21, hret1_22, hret1_23, hret1_24⟩
  have hB1 : BaseM env ret top regs m m1 := baseM_iter hBM (by omega) hret1_14 hret1_33 hret1_15 hT1
    (by rw [← hinv_40]; exact hret1_29)
    (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; exact hinv_40)
    (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; rw [BitVec.add_assoc]; exact hinv_43)
  have hg1 : m1.getMem (regs .x11) = 0#64 := by
    have h := hret1_31
    rw [hinv_40] at h
    exact h
  have hn1 : (env.next m1).toNat ≤ (env.next M).toNat := by have := hret1_32; omega
  have hAdv := hret1_30
  have hF1 := hret1_14
  have hnM1 := hret1_14.1
  rv_symT hp stop [104, 146] with [hL, (by omega : env.stackLimit.toNat + 192 ≤ top.toNat)] using [hac, hhe]
  · refine fin_okBE env p i L hp hk hstk (by omega) hnx hal hW hC _ _
      ⟨⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hB1⟩, ?_, ?_, ?_⟩, hg1, ?ln⟩
    case ln => simp only [Tactic.rf]; exact Nat.zero_le _
    iterate 8 · rv_closeT
    · exact Or.inl (by simp only [Tactic.rf]; rw [hc]; rfl)
    · simp only [Tactic.rf]; rw [hc]; decide
    · simp only [Tactic.rf]; rw [hc]
  -- `alloc`'s budget
  · simp only [allocBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte,
      show (64#64 : Word).toNat = 64 from rfl]
    omega
  -- `alloc`'s null: below `NEXT`, not returned
  · exfalso
    have := hW.next_ge
    have h0 := congrArg BitVec.toNat hc
    rw [show (0#64 : Word).toNat = 0 from rfl] at h0
    omega
  · have hB2 : BaseM env ret top regs m m1 :=
      baseM_callF hB1 (by rw [hsp]; omega) (by rw [hsp]; omega) hret1_14 hret1_20 hret1_15
    have hadv0 := hAdv hc_1
    rw [BitVec.add_assoc, BitVec.add_assoc, show (18446744073709551448#64 : Word) + 8#64 = 18446744073709551456#64
      from by decide, show (18446744073709551448#64 : Word) + 16#64 = 18446744073709551464#64 from by decide,
      hinv_41, hinv_42] at hadv0
    refine loopBE env p i L hp hL hnI hnR hsi hres hk hstk hnx hal hW hC hSP hfit ((regs .x12).toNat - 1) _ _
      ⟨⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩, ?tg, ?cn, ?hh⟩
    case cn =>
      have h0 := hadv0.1
      rw [show (0#64 : Word).toNat = 0 from rfl] at h0
      simp only [Tactic.rf, show (1#64 : Word).toNat = 1 from rfl]
      omega
    case hh =>
      have hb0 : (env.next m).toNat ≤ (r1 .x10).toNat := by have := hF1.1; omega
      have hb1 := hret1_18
      rw [show (64#64 : Word).toNat = 64 from rfl] at hb1
      have h8b : (r1 .x10 + 8#64).toNat = (r1 .x10).toNat + 8 := toNat_add_ofNat (by omega)
      have hr := hret1_19
      simp only [allocBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte,
        show (64#64 : Word).toNat = 64 from rfl] at hr
      simp only [Tactic.rf, show (1#64 : Word).toNat = 1 from rfl, nsAt_one]
      next_thru
      omega
    case tg =>
      have hown := TranscriptOkB.owned_lt hC.tO.1 (by decide)
      have hb0 : (env.next m).toNat ≤ (r1 .x10).toNat := by have := hF1.1; omega
      have hb1 := hret1_18
      rw [show (64#64 : Word).toNat = 64 from rfl] at hb1
      have hb2 := hret1_14.2.1
      have h8b : (r1 .x10 + 8#64).toNat = (r1 .x10).toNat + 8 := toNat_add_ofNat (by omega)
      have hnm := hB1.1.1
      simp (disch := exact Tactic.ne_of_toNat (by
        first | (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) | (rw [h8b]; omega) | omega))
        only [MachineState.getMem_setMem_ne]
      rw [keep1_2 _ (by rw [hsp]; omega)]
      exact hg1
    all_goals
      have hb0 : (env.next m).toNat ≤ (r1 .x10).toNat := by have := hF1.1; omega
      have hb1 : (r1 .x10).toNat + 64 = (env.next m1).toNat := hret1_18
      have hb2 := hret1_14.2.1
      have hbna : r1 .x10 ≠ env.nextAddr := Tactic.ne_of_toNat (by omega)
      have h8b : (r1 .x10 + 8#64).toNat = (r1 .x10).toNat + 8 := toNat_add_ofNat (by omega)
      have hO := hBM.2.2.2.2.2.2.2.2.2.2.2.1
      have hk_ := fun (a : Word) (h1 : top.toNat - 192 ≤ a.toNat) (h2 : a.toNat < top.toNat)
        (h3 : a.toNat < top.toNat - 112 ∨ top.toNat - 88 ≤ a.toNat) (h4 : top.toNat - 160 ≠ a.toNat)
        (h5 : a.toNat < top.toNat - 184 ∨ top.toNat - 168 ≤ a.toNat) =>
        iter_keep (a := a) hF1 (by omega) hBM.1.2.1 h1 h2
          (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
              rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
          (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
              rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega)
          h5 (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; exact hinv_40) hO.1
          (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; rw [BitVec.add_assoc]
              exact hinv_43)
      try simp (disch := decide) only [getMem_setMem_off, MachineState.getMem_setMem_eq, Tactic.rf]
    · repeat (refine baseM_store ?_ hC.tO (by omega) ?_)
      · exact hB2
      all_goals first
        | (left; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
        | (right; (try rw [Tactic.next_setMem hbna]); (try rw [h8b]); omega)
    · refine Or.inr ⟨by have := hW.next_ge; omega, ?_, hret1_17⟩
      unfold Env.Live
      next_thru
      rw [show (4#64 : Word).toNat = 4 from rfl]; omega
    · decide
    · decide
    · exact hb0
    · decide
    · decide
    · rw [hk_ _ (by tn) (by tn) (by tn) (by tn) (by tn)]; exact hinv_40
    · rw [hk_ _ (by tn) (by tn) (by tn) (by tn) (by tn)]; exact hinv_42
    · rw [hk_ _ (by tn) (by tn) (by tn) (by tn) (by tn)]; exact hinv_43
    · have h0 := hadv0.1
      rw [hadv0.2, show (0#64 + 1#64 : Word) = 1#64 from by decide, show (1#64 : Word).toNat = 1 from rfl]
      rw [show (0#64 : Word).toNat = 0 from rfl] at h0
      omega


set_option rv_sym.heap true in
/-- **`Transcript::next_scalars` returns `PostKBE`.** -/
theorem keptBE (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needI needA needR needH : Nat} (hnI : 192 + needI ≤ need) (hnA : 192 + needA ≤ need)
    (hnR : 192 + needR ≤ need) (hnH : 192 + needH ≤ need) (hsi : IterW env p L.next.idx needI)
    (hac : HoldsT env p L.alloc.idx needA (fun regs m => AllocPre regs m ∧ Fits env allocBudget regs m)
      (fun regs m r' m' => AllocPost env regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + allocBudget regs m))
    (hres : ReserveSpecBW env 8 16 p L.reserve.idx needR) (hhe : Aborts env p L.handleError.idx needH) :
    HoldsT env p i need (fun regs m => PreT env regs m ∧ m.getMem (regs .x11) = 0#64 ∧
      StreamPlaced env m (regs .x11) ∧ Fits env nsBudget regs m) (PostKBE env)
      (NextScalar.Out Layouts.ResultVecE.byteSize) := by
  rv_autoT hp stop [2] with [hL, (by omega : env.stackLimit.toNat + 192 ≤ top.toNat)]
  have hC : Ctx env top regs m := hpre_2 ▸
    ⟨⟨⟨hpre_6, hpre_7, hpre_8, hpre_9⟩, hpre_10, hpre_11, hpre_12, hpre_13, hpre_14⟩,
    ⟨⟨hpre_15, hpre_16⟩, ⟨hpre_17, hpre_18⟩⟩, hpre_19, hpre_20, ⟨hpre_23, hpre_24⟩, hpre_21, hpre_22⟩
  have hP : NextSafeT.PreT env regs m := ⟨hC.tT, hpre_2 ▸ hC.tO, hC.wS, hC.aS, hC.apST, hC.apSP⟩
  have hSP := sp_frame hP hC.tO hpre_26 hpre_5 (by omega)
  clear hpre_6 hpre_7 hpre_8 hpre_9 hpre_10 hpre_11 hpre_12 hpre_13 hpre_14 hpre_15 hpre_16 hpre_17 hpre_18 hpre_19
    hpre_20 hpre_21 hpre_22 hpre_23 hpre_24 hP
  have hown := TranscriptOkB.owned_lt hC.tO.1 (by decide)
  rv_symT hp stop [36] with [hL, (by omega : env.stackLimit.toNat + 192 ≤ top.toNat)]
  refine first_okBE env p i L hp hL hnI hnA hnH hnR hsi hres hac hhe hk hpre_3 hpre_5 hpre_28 hpre_29 hC hSP hpre_27 _ _
    ⟨⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?tg, ?nx⟩
  case tg =>
    simp (disch := first | decide | assumption | omega) only [TranscriptOkB.getMem_setMem_frame (k := 192)]
    exact hpre_25
  case nx =>
    have hlay := env.layout
    next_thru
  iterate 8 · rv_closeT
  · iterate 5 (refine baseM_store ?_ hC.tO (by omega) ?_)
    · refine ⟨by rv_closeT, by rv_closeT, by rv_closeT, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      iterate 7 simp (disch := decide) only [getMem_setMem_off, MachineState.getMem_setMem_eq]
      · exact (hC.tT.frameF hC.tO (by rv_closeT) hpre_5 (by omega)).1
      · exact (hC.tT.frameF hC.tO (by rv_closeT) hpre_5 (by omega)).2.1
      · exact (hC.tT.frameF hC.tO (by rv_closeT) hpre_5 (by omega)).2.2
    all_goals (left; constructor <;> tn)
  all_goals simp (disch := decide) only [getMem_setMem_off, MachineState.getMem_setMem_eq, Tactic.rf]

/-- **`Transcript::next_scalars` never aborts with no ground challenge waiting and the heap holding its budget**,
    returns at most `count` elements and an `Err` whose error is not `Ok`'s niche, from `keptBE` and `NextScalar.Out`'s
    frame (`TranscriptAtT.frameS`). -/
theorem totalE (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needI needA needR needH : Nat} (hnI : 192 + needI ≤ need) (hnA : 192 + needA ≤ need)
    (hnR : 192 + needR ≤ need) (hnH : 192 + needH ≤ need) (hsi : IterW env p L.next.idx needI)
    (hac : HoldsT env p L.alloc.idx needA (fun regs m => AllocPre regs m ∧ Fits env allocBudget regs m)
      (fun regs m r' m' => AllocPost env regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + allocBudget regs m))
    (hres : ReserveSpecBW env 8 16 p L.reserve.idx needR) (hhe : Aborts env p L.handleError.idx needH) :
    specBE env p i need :=
  Isa.TContract.mono (keptBE env p i L hp hL hnI hnA hnR hnH hsi hac hres hhe) (fun _ _ _ _ h => h)
    (fun _ top regs m _ _ ⟨⟨he, hs, _, hn, hP, _⟩, _⟩ ⟨⟨ha, hf, hst', ⟨⟨hK, hV⟩, hg, hl⟩, he'⟩, hc⟩ => by
      have hT := hP.1.1.1.frameS hK (he.2 ▸ hP.1.1.2.1) hf hn (by omega) (NextScalarT.out_miss hP.1.1).1
        (NextScalarT.out_miss hP.1.1).2
      exact ⟨⟨ha, hf, hst', ⟨⟨⟨hT.1, he.2 ▸ hT.2.1, hT.2.2, hV⟩, hg⟩, hl⟩, he'⟩, hc⟩)
    fun _ _ _ _ _ _ _ h => h

end Rv64mc.Proof.Transcript.NextScalarsBE

/-- info: 'Rv64mc.Proof.Transcript.NextScalarsBE.totalE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Transcript.NextScalarsBE.totalE
