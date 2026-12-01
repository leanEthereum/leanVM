/-
  Rv64mc.Proof.Transcript.NextScalarsEB

  `Transcript::next_scalars` with no abort and an `Ok` vector of exactly `count` elements (`specE`):
  `NextScalarsB.specB`'s pre- and postcondition with `LenEq` besides, unless the slot holds `Err`, the vector's length
  the count. The loop stops at the iterator's first `None`; by its exit (`ScalarsIterEB.IterEnd`) the range was then
  exhausted, the length the count by the loop's `len + left = count`, or the residual holds `2`, which the exit
  turns into `Err` (`Ok`'s niche in the residual is `-1`). The proof is `NextScalarsB.totalL`'s, the iterator through
  `ScalarsIterEB` (`IterWE`), the exit's invariant carrying that disjunction (`FinInvE`); the element's store
  (`NextScalarsB.store_ok`) is reused.

  ## Main definitions

  * `LenEq`, `PostE`, `specE`, `PostKE`, `IterWE`, `FinInvE`

  ## Main results

  * `fin_okE`, `loopE`, `first_okE`, `keptE`, `totalE`
-/

import Rv64mc.Proof.Transcript.NextScalarsB
import Rv64mc.Proof.Transcript.ScalarsIterEB

namespace Rv64mc.Proof.Transcript.NextScalarsEB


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
open Rv64mc.Proof.Transcript.NextScalarsB (nsAt nsBudget PreB PostB PostKB LInvB SInvB CallInvB nsAt_mono nsAt_step
  nsAt_le le_nsBudget nsAt_one sret_tag store_ok sp_frame)
open Rv64mc.Proof.Transcript.ScalarsIterEB (IterEnd)

/-- Unless the slot holds `Err`, the vector's length the count. -/
def LenEq (regs : Reg → Word) (m' : MachineState) : Prop :=
  m'.getMem (regs .x10) ≠ 18446744073709551615#64 → (m'.getMem (regs .x10 + 16#64)).toNat = (regs .x12).toNat

/-- `NextScalarsB.PostB` and `LenEq`. -/
def PostE (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  PostB env regs m r' m' ∧ LenEq regs m'

/-- **`Transcript::next_scalars` with no abort and its length the count**: `NextScalarsB.PreB` to `PostE`. -/
def specE (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreB env) (PostE env) (NextScalar.Out Layouts.ResultVecE.byteSize)

/-- What the run gives: `NextScalarsT.PostK`, the tag `None`'s, `LenEq`. -/
def PostKE (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  PostK env regs m r' m' ∧ m'.getMem (regs .x11) = 0#64 ∧ LenEq regs m'

/-- The iterator's contract as taken here: `NextScalarsB.IterW`'s with the slot apart from the residual in the
    precondition and `ScalarsIterEB.IterEnd` in the postcondition (`ScalarsIterEB.totalPE` through
    `HoldsT.within`). -/
def IterWE (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need
    (fun regs m => (((ScalarsIterT.PreT env regs m ∧ m.getMem (m.getMem (regs .x11)) = 0#64) ∧
      Apart (regs .x10) Layouts.OptionE.byteSize (m.getMem (regs .x11 + 24#64)) 16) ∧
      StreamPlaced env m (m.getMem (regs .x11))))
    (fun regs m r' m' => ((ScalarsIterT.PostT env regs m r' m' ∧ m'.getMem (m.getMem (regs .x11)) = 0#64) ∧
      IterEnd regs m m') ∧ (env.next m').toNat ≤ (env.next m).toNat + 0) ScalarsIter.Out

/-- `NextScalarsB.FinInvB`, and the length the count unless the residual (at `sp + 8`) holds `2`. -/
def FinInvE (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word)
    (M : MachineState) : Prop :=
  NextScalarsB.FinInvB env ret top regs m R M ∧
    ((R .x19).toNat = (regs .x12).toNat ∨ M.getMem (top + 18446744073709551432#64) = 2#64)

set_option rv_sym.heap true in
/-- From the exit: `Ok` of the vector or the residual's error into the slot, the return. -/
theorem fin_okE (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostKE env) (NextScalar.Out Layouts.ResultVecE.byteSize) ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 192 ≤ need) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hal : top.toNat % 16 = 0) (hW : Windows env top m) (hC : Ctx env top regs m) :
    ∀ R M, FinInvE env ret top regs m R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 146, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hinv
  obtain ⟨hinv, hcnt⟩ := hinv
  have hBM := hinv.1.1.2
  have hbuf := hinv.1.2
  rv_introT hinv
  have hwS := hC.wS
  have haS := hC.aS
  have hoS := hC.oS
  rv_symT hp with [(by omega : env.stackLimit.toNat + 192 ≤ top.toNat)]
  all_goals
    have hlS := hwS.lt
    have hlT := hC.tT.2.1.lt
    have hsT : SpongeT env M (regs .x11) := ⟨hinv_19, hinv_20, hinv_21, hinv_22⟩
    have o0 : NextScalar.Out Layouts.ResultVecE.byteSize regs m (regs .x10) :=
      Or.inl ⟨Nat.le_refl _, by simp only [Layouts.ResultVecE.byteSize]; omega⟩
    have o8 : NextScalar.Out Layouts.ResultVecE.byteSize regs m (regs .x10 + 8#64) := Or.inl (by
      simp only [InRange, Layouts.ResultVecE.byteSize]; rw [toNat_add_ofNat (by omega)]; omega)
    have o16 : NextScalar.Out Layouts.ResultVecE.byteSize regs m (regs .x10 + 16#64) := Or.inl (by
      simp only [InRange, Layouts.ResultVecE.byteSize]; rw [toNat_add_ofNat (by omega)]; omega)
    have n0 : regs .x10 ≠ env.nextAddr := hwS.ne_next (Nat.le_refl _) (by omega)
    have n8 : regs .x10 + 8#64 ≠ env.nextAddr := hwS.ne_next_add (o := 8) (by omega)
    have n16 : regs .x10 + 16#64 ≠ env.nextAddr := hwS.ne_next_add (o := 16) (by omega)
  · exact Tactic.frame_out (Tactic.frame_out (Tactic.frame_out hinv_9 o0 n0) o8 n8) o16 n16
  · exact (sret_spongeT hwS hsT hC.apST hlT).2.2.1
  · exact (sret_spongeT hwS hsT hC.apST hlT).2.2.2
  · intro _; exact vecT_stores hwS haS hinv_33 hinv_34 hinv_35
  · rw [sret_tag hwS hC.apST]; exact hinv_36
  · intro _
    exact hcnt.resolve_right fun h => absurd (h.symm.trans hc) (by decide)
  · exact Tactic.frame_out (Tactic.frame_out (Tactic.frame_out hinv_9 o0 n0) o8 n8) o16 n16
  · exact (sret_spongeT hwS hsT hC.apST hlT).2.2.1
  · exact (sret_spongeT hwS hsT hC.apST hlT).2.2.2
  · exact fun h => absurd rfl h
  · rw [sret_tag hwS hC.apST]; exact hinv_36
  · exact fun h => absurd rfl h

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

set_option hygiene false in
/-- `NEXT` read through stores into the frame and into the buffer. -/
local macro "next_thru" : tactic => `(tactic| (
  repeat (rw [Tactic.next_setMem]; rotate_left; exact Tactic.ne_of_toNat (by
    first | (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) | ((try rw [h8b]); omega)))))

-- the iterator's call and the three exits, one through `reserve`, do not fit the default
set_option maxHeartbeats 800000 in
set_option rv_sym.heap true in
/-- **The loop**, from its head: the iterator's call, then the exit, or the element stored (after `reserve` where
    the vector is full) and back to the head, one item fewer left. -/
theorem loopE (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needI needR : Nat} (hnI : 192 + needI ≤ need) (hnR : 192 + needR ≤ need)
    (hsi : IterWE env p L.next.idx needI) (hres : ReserveSpecBW env 8 16 p L.reserve.idx needR)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostKE env) (NextScalar.Out Layouts.ResultVecE.byteSize) ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hal : top.toNat % 16 = 0) (hW : Windows env top m) (hC : Ctx env top regs m)
    (hSP : ∀ M, env.Frame top (NextScalar.Out Layouts.ResultVecE.byteSize regs m) m M → StreamPlaced env M (regs .x11))
    (hfit : Fits env nsBudget regs m) :
    ∀ k R M, LInvB env ret top regs m k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 104, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (LInvB env ret top regs m) fun k R M hI ih => ?_
  have hBM := hI.1.1.2
  have hH := hI.1.2.1
  have hS := hI.1.2.2
  have hg := hI.2.1
  have hcnt := hI.2.2.1
  have hheap := hI.2.2.2
  have hspl := hSP M hBM.1
  have hfit' := hfit
  unfold Fits nsBudget at hfit'
  have hEnd := hW.heapEnd_le
  have hcb := le_nsBudget (regs .x12).toNat
  rv_introT hI
  rw [← hI_41] at hI_19 hI_20 hI_21 hI_22 hI_23 hI_24 hI_25
  rw [← hI_41] at hI_26 hI_27 hI_28 hI_29 hI_30 hI_31 hg hspl
  have hnM := hI_9.1
  rv_symT hp stop [112] with [hL, (by omega : env.stackLimit.toNat + 192 ≤ top.toNat)] using [hsi]
  have hlay := env.layout
  have hsp : (top + 18446744073709551424#64).toNat = top.toNat - 192 := by tn
  have hT1 : TranscriptAtT env m1 (regs .x11) :=
    hI_41 ▸ ⟨⟨hret1_16, hret1_17, hret1_18, hret1_19⟩, hret1_20, hret1_21, hret1_22, hret1_23, hret1_24⟩
  have hB1 : BaseM env ret top regs m m1 := baseM_iter hBM (by omega) hret1_14 hret1_34 hret1_15 hT1
    (by rw [← hI_41]; exact hret1_29)
    (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; tn)
    (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; tn)
    (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; tn)
    (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; tn)
    (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; exact hI_41)
    (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; rw [BitVec.add_assoc]; exact hI_43)
  have hg1 : m1.getMem (regs .x11) = 0#64 := by
    have h := hret1_31
    rw [hI_41] at h
    exact h
  have hn1 : (env.next m1).toNat ≤ (env.next M).toNat := by have := hret1_33; omega
  have hOw := hBM.2.2.2.2.2.2.2.2.2.2.2.1
  have hk_ := fun (a : Word) (h1 : top.toNat - 192 ≤ a.toNat) (h2 : a.toNat < top.toNat)
      (h3 : a.toNat < top.toNat - 80 ∨ top.toNat - 56 ≤ a.toNat) (h4 : top.toNat - 104 ≠ a.toNat)
      (h5 : a.toNat < top.toNat - 184 ∨ top.toNat - 168 ≤ a.toNat) =>
    iter_keep (a := a) hret1_14 (by omega) hBM.1.2.1 h1 h2
      (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
          rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
      (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
          rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega)
      h5 (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; exact hI_41) hOw.1
      (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; rw [BitVec.add_assoc]
          exact hI_43)
  have e136 := hk_ (top + 18446744073709551480#64) (by tn) (by tn) (by tn) (by tn) (by tn)
  have e128 := hk_ (top + 18446744073709551488#64) (by tn) (by tn) (by tn) (by tn) (by tn)
  have e120 := hk_ (top + 18446744073709551496#64) (by tn) (by tn) (by tn) (by tn) (by tn)
  have e112 := hk_ (top + 18446744073709551504#64) (by tn) (by tn) (by tn) (by tn) (by tn)
  have e96 := hk_ (top + 18446744073709551520#64) (by tn) (by tn) (by tn) (by tn) (by tn)
  have e88 := hk_ (top + 18446744073709551528#64) (by tn) (by tn) (by tn) (by tn) (by tn)
  have hAdv := hret1_30
  rw [BitVec.add_assoc, BitVec.add_assoc, show (18446744073709551504#64 : Word) + 8#64 = 18446744073709551512#64
    from by decide, show (18446744073709551504#64 : Word) + 16#64 = 18446744073709551520#64 from by decide,
    hI_42] at hAdv
  obtain ⟨hx9, hlen, hbuf, hc16, hlc, hnp, hl1, hx18⟩ := hH
  have hV : VecT env m1 (top + 18446744073709551480#64) 16 :=
    vecT_hdr (by omega) hW.top_le hal (by rw [e136, e128]; exact hbuf.mono (by have := hret1_14.1; omega))
      (by rw [e136]; exact hc16) (by rw [e136, e120, hlen]; exact hlc)
  have hnM1 := hret1_14.1
  have hst : ∀ hc1 : m1.getMem (top + 18446744073709551536#64) ≠ 0#64,
      (m1.getMem (top + 18446744073709551512#64)).toNat + (k - 1) = (regs .x12).toNat ∧ 1 ≤ k := fun hc1 => by
    obtain ⟨hlt, heq⟩ := hAdv hc1
    have := hI_44
    rw [heq, toNat_add_ofNat (by omega)]
    omega
  obtain ⟨-, -, -, h4⟩ := hdr_words top
  have hlen1 : (m1.getMem (top + 18446744073709551496#64)).toNat = (R .x19).toNat := by rw [e120, hlen]
  have hcap1 : (m1.getMem (top + 18446744073709551480#64)).toNat = (M.getMem (top + 18446744073709551480#64)).toNat :=
    by rw [e136]
  have hres' : HoldsT env p L.reserve.idx needR
      (fun regs m => Runtime.ReserveB.ReservePreB env 8 16 regs m)
      (fun regs m r' m' => Runtime.ReserveB.ReservePostB env 16 regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + reserveBudget 16 regs m) GrowOut := hres
  rv_symT hp stop [92, 146] with [hL, (by omega : env.stackLimit.toNat + 192 ≤ top.toNat)] using [hres']
  -- the exit: `None`
  · refine fin_okE env p i L hp hk hstk (by omega) hnx hal hW hC _ _
      ⟨⟨⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hB1⟩, ?_, ?_, ?_⟩, hg1, ?ln⟩, ?cnt⟩
    case ln => simp only [Tactic.rf]; omega
    case cnt =>
      simp only [Tactic.rf]
      rw [show top + 18446744073709551504#64 + 8#64 = top + 18446744073709551512#64 by rw [BitVec.add_assoc]; rfl,
        show top + 18446744073709551504#64 + 16#64 = top + 18446744073709551520#64 by rw [BitVec.add_assoc]; rfl,
        show top + 18446744073709551504#64 + 24#64 = top + 18446744073709551528#64 by rw [BitVec.add_assoc]; rfl,
        hI_42, hI_43] at hret1_32
      rcases hret1_32 hc with h | h
      · left; omega
      · exact Or.inr h
    iterate 8 · rv_closeT
    all_goals simp only [Tactic.rf]
    · exact (hdr_of_vecT hV).1
    · exact (hdr_of_vecT hV).2.1
    · rw [e136]; exact hlc
  -- the element stored: the vector has room
  · obtain ⟨hs1, hs2⟩ := hst hc_1
    refine store_ok env p i L hp hstk (by omega) hal hW hC (k := k - 1)
      (fun R' M' h => ih (k - 1) R' M' (by omega) h) _ _
      ⟨⟨⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hB1⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, hs1⟩⟩, ?_⟩,
        hg1, ?cn, ?hh⟩
    case cn => simp only [Tactic.rf]; omega
    case hh => simp only [Tactic.rf]; have := nsAt_mono (R .x19).toNat; omega
    iterate 8 · rv_closeT
    all_goals (try simp only [Tactic.rf])
    · exact e128.symm
    · rw [e120, hlen]
    · exact (hdr_of_vecT hV).1
    · exact (hdr_of_vecT hV).2.1
    · rw [e136]; exact hlc
    · rw [e128]; exact hnp
    · exact hl1
    · exact hx18
    · rw [e112, hI_41]
    · rw [e96, hI_42]
    · rw [e88, hI_43]
    · have : (R .x19).toNat ≠ (m1.getMem (top + 18446744073709551480#64)).toNat := fun h =>
        hc (BitVec.eq_of_toNat_eq h)
      rw [e136] at this ⊢
      omega
  -- `reserve`'s budget: the heap used so far and its charge at length and capacity `L` within `nsBudget`
  · obtain ⟨hs1, hs2⟩ := hst hc_1
    have hcap := congrArg BitVec.toNat hc
    simp only [reserveBudget, vecCap, vecLen, Layouts.Vec.cap, Layouts.Vec.len, Lprog.updReg_apply, Tactic.rf,
      reduceCtorEq, ↓reduceIte, BitVec.add_assoc]
    simp only [show (18446744073709551480#64 : Word) + BitVec.ofNat 64 0 = 18446744073709551480#64 from rfl,
      show (18446744073709551480#64 : Word) + BitVec.ofNat 64 16 = 18446744073709551496#64 from rfl, hlen1, ← hcap,
      show (1#64 : Word).toNat = 1 from rfl]
    have := nsAt_step hl1
    have := nsAt_le (L := (R .x19).toNat) (c := (regs .x12).toNat) (by omega)
    omega
  -- the element stored after `reserve` grew the vector
  · obtain ⟨hs1, hs2⟩ := hst hc_1
    have hV2 : VecT env m1 (top + 18446744073709551480#64) 16 :=
      ⟨hret1_19, ⟨hret1_20, hret1_21, hret1_22, hret1_23⟩, hret1_24⟩
    obtain ⟨hb2, hc2, hl2⟩ := hdr_of_vecT hV2
    have hlenE : m1.getMem (top + 18446744073709551496#64) = R .x19 := by
      have := hret1_16
      simp only [vecLen, h4] at this
      rw [this, e120, hlen]
    have hcap := congrArg BitVec.toNat hc
    have hrb := hret1_26
    simp only [reserveBudget, vecCap, vecLen, Layouts.Vec.cap, Layouts.Vec.len, Lprog.updReg_apply, Tactic.rf,
      reduceCtorEq, ↓reduceIte, BitVec.add_assoc] at hrb
    simp only [show (18446744073709551480#64 : Word) + BitVec.ofNat 64 0 = 18446744073709551480#64 from rfl,
      show (18446744073709551480#64 : Word) + BitVec.ofNat 64 16 = 18446744073709551496#64 from rfl, hlen1, ← hcap,
      show (1#64 : Word).toNat = 1 from rfl] at hrb
    obtain ⟨hG1, hG2, -⟩ := hret1_18 (by
      simp only [vecCap, vecLen, Layouts.Vec.cap, Layouts.Vec.len, BitVec.add_assoc]
      simp only [show (18446744073709551480#64 : Word) + BitVec.ofNat 64 0 = 18446744073709551480#64 from rfl,
        show (18446744073709551480#64 : Word) + BitVec.ofNat 64 16 = 18446744073709551496#64 from rfl, hlen1, ← hcap,
        show (1#64 : Word).toNat = 1 from rfl]
      omega)
    simp only [rvCapAt, rvPtrAt, Layouts.RawVecInner.cap, Layouts.RawVecInner.ptr, vecLen, Layouts.Vec.len,
      BitVec.add_assoc] at hG1 hG2
    simp only [show (18446744073709551480#64 : Word) + BitVec.ofNat 64 0 = 18446744073709551480#64 from rfl,
      show (18446744073709551480#64 : Word) + BitVec.ofNat 64 8 = 18446744073709551488#64 from rfl,
      show (18446744073709551480#64 : Word) + BitVec.ofNat 64 16 = 18446744073709551496#64 from rfl, hlen1] at hG1 hG2
    have h192 : 192 ≤ top.toNat := by omega
    have hkr := fun (a : Word) (h1 : top.toNat - 120 ≤ a.toNat) (h2 : a.toNat + 56 ≤ top.toNat) =>
      hret1_14.getMem_above (a := a) (by omega) (by rw [hsp]; omega) fun h => by
        have := growOut_hdr h192 (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]) h
        omega
    have hOw1 := hB1.2.2.2.2.2.2.2.2.2.2.2.1
    have hown := TranscriptOkB.owned_lt hOw1.1 (by decide)
    have hnB := hB1.1.2.1
    have hg2 : m1.getMem (regs .x11) = 0#64 := by
      rcases hown with h | h
      · rw [hret1_14.getMem_below_next hnB h fun h' => by
          have := growOut_hdr h192 (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]) h'
          omega]
        exact hg1
      · rw [hret1_14.getMem_above (by omega) (by rw [hsp]; omega) fun h' => by
          have := growOut_hdr h192 (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]) h'
          omega]
        exact hg1
    refine store_ok env p i L hp hstk (by omega) hal hW hC (k := k - 1)
      (fun R' M' h => ih (k - 1) R' M' (by omega) h) _ _
      ⟨⟨⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, baseM_callS hB1 hC.tO (by rw [hsp]; omega) (by omega) (by rw [hsp]; omega)
        hret1_14 hret1_27 hret1_15 fun a h => by
          have := growOut_hdr h192 (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]) h
          omega⟩, ⟨?_, hlenE, hb2, hc2, ?_, ?_, hl1, hx18⟩, ⟨?_, ?_, ?_, ?_⟩⟩, ?_⟩, hg2, ?cn, ?hh⟩
    case cn => simp only [Tactic.rf]; omega
    case hh =>
      simp only [Tactic.rf]
      have := nsAt_step hl1
      omega
    iterate 8 · rv_closeT
    all_goals (try simp only [Tactic.rf])
    · rw [hlenE] at hl2; exact hl2
    · have := hG2.1; omega
    · rw [hkr _ (by tn) (by tn), e112, hI_41]
    · rw [hkr _ (by tn) (by tn), e96, hI_42]
    · rw [hkr _ (by tn) (by tn), e88, hI_43]
    · rw [hkr _ (by tn) (by tn)]; exact hs1
    · rw [show (1#64 : Word).toNat = 1 from rfl] at hG1; omega

-- the iterator's call, `alloc` and the eleven stores before the loop do not fit the default
set_option maxHeartbeats 400000 in
set_option rv_sym.heap true in
/-- The iterator's first call. -/
theorem first_okE (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needI needA needH needR : Nat} (hnI : 192 + needI ≤ need) (hnA : 192 + needA ≤ need)
    (hnH : 192 + needH ≤ need) (hnR : 192 + needR ≤ need) (hsi : IterWE env p L.next.idx needI)
    (hres : ReserveSpecBW env 8 16 p L.reserve.idx needR)
    (hac : HoldsT env p L.alloc.idx needA (fun regs m => AllocPre regs m ∧ Fits env allocBudget regs m)
      (fun regs m r' m' => AllocPost env regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + allocBudget regs m))
    (hhe : Aborts env p L.handleError.idx needH)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostKE env) (NextScalar.Out Layouts.ResultVecE.byteSize) ret top regs m r' m' →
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
  have hB1 : BaseM env ret top regs m m1 := baseM_iter hBM (by omega) hret1_14 hret1_34 hret1_15 hT1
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
  have hn1 : (env.next m1).toNat ≤ (env.next M).toNat := by have := hret1_33; omega
  have hAdv := hret1_30
  have hF1 := hret1_14
  have hnM1 := hret1_14.1
  rv_symT hp stop [104, 146] with [hL, (by omega : env.stackLimit.toNat + 192 ≤ top.toNat)] using [hac, hhe]
  · refine fin_okE env p i L hp hk hstk (by omega) hnx hal hW hC _ _
      ⟨⟨⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hB1⟩, ?_, ?_, ?_⟩, hg1, ?ln⟩, ?cnt⟩
    case ln => simp only [Tactic.rf]; exact Nat.zero_le _
    case cnt =>
      simp only [Tactic.rf]
      rw [show top + 18446744073709551448#64 + 8#64 = top + 18446744073709551456#64 by rw [BitVec.add_assoc]; rfl,
        show top + 18446744073709551448#64 + 16#64 = top + 18446744073709551464#64 by rw [BitVec.add_assoc]; rfl,
        show top + 18446744073709551448#64 + 24#64 = top + 18446744073709551472#64 by rw [BitVec.add_assoc]; rfl,
        hinv_41, hinv_42, hinv_43] at hret1_32
      rcases hret1_32 hc with h | h
      · left; rw [show (0#64 : Word).toNat = 0 from rfl] at h ⊢; omega
      · exact Or.inr h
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
    refine loopE env p i L hp hL hnI hnR hsi hres hk hstk hnx hal hW hC hSP hfit ((regs .x12).toNat - 1) _ _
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
/-- **`Transcript::next_scalars` returns `PostKE`.** -/
theorem keptE (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needI needA needR needH : Nat} (hnI : 192 + needI ≤ need) (hnA : 192 + needA ≤ need)
    (hnR : 192 + needR ≤ need) (hnH : 192 + needH ≤ need) (hsi : IterWE env p L.next.idx needI)
    (hac : HoldsT env p L.alloc.idx needA (fun regs m => AllocPre regs m ∧ Fits env allocBudget regs m)
      (fun regs m r' m' => AllocPost env regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + allocBudget regs m))
    (hres : ReserveSpecBW env 8 16 p L.reserve.idx needR) (hhe : Aborts env p L.handleError.idx needH) :
    HoldsT env p i need (fun regs m => PreT env regs m ∧ m.getMem (regs .x11) = 0#64 ∧
      StreamPlaced env m (regs .x11) ∧ Fits env nsBudget regs m) (PostKE env)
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
  refine first_okE env p i L hp hL hnI hnA hnH hnR hsi hres hac hhe hk hpre_3 hpre_5 hpre_28 hpre_29 hC hSP hpre_27 _ _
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
    and returns exactly `count` elements on `Ok`, from `keptE` and `NextScalar.Out`'s frame (`TranscriptAtT.frameS`). -/
theorem totalE (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needI needA needR needH : Nat} (hnI : 192 + needI ≤ need) (hnA : 192 + needA ≤ need)
    (hnR : 192 + needR ≤ need) (hnH : 192 + needH ≤ need) (hsi : IterWE env p L.next.idx needI)
    (hac : HoldsT env p L.alloc.idx needA (fun regs m => AllocPre regs m ∧ Fits env allocBudget regs m)
      (fun regs m r' m' => AllocPost env regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + allocBudget regs m))
    (hres : ReserveSpecBW env 8 16 p L.reserve.idx needR) (hhe : Aborts env p L.handleError.idx needH) :
    specE env p i need :=
  Isa.TContract.mono (keptE env p i L hp hL hnI hnA hnR hnH hsi hac hres hhe) (fun _ _ _ _ h => h)
    (fun _ top regs m _ _ ⟨⟨he, hs, _, hn, hP, _⟩, _⟩ ⟨⟨ha, hf, hst', ⟨hK, hV⟩, hg, hl⟩, hc⟩ => by
      have hT := hP.1.1.1.frameS hK (he.2 ▸ hP.1.1.2.1) hf hn (by omega) (NextScalarT.out_miss hP.1.1).1
        (NextScalarT.out_miss hP.1.1).2
      exact ⟨⟨ha, hf, hst', ⟨⟨hT.1, he.2 ▸ hT.2.1, hT.2.2, hV⟩, hg⟩, hl⟩, hc⟩)
    fun _ _ _ _ _ _ _ h => h

end Rv64mc.Proof.Transcript.NextScalarsEB

/-- info: 'Rv64mc.Proof.Transcript.NextScalarsEB.totalE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Transcript.NextScalarsEB.totalE
