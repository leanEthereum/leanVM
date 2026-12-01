/-
  Rv64mc.Proof.Bus.ShuntScalarsW

  `<GenericShunt<Map<Range<usize>, verify_gkr_grand_products::{closure}>, _> as Iterator>::next` (index 171) against
  its functional total contract (`ShuntScalarsW.FnT`, stated in `ShuntScalarsW/Defs.lean`): `ShuntScalarsT`'s run
  again, with `next_scalars` taken by its functional total contract (`NextScalarsT.specT` and
  `NextScalarsPE.specE` combined, `sealedF`), the transcript at `t` carried from the entry to the call, the size
  word's count `cntW` read in the entry's memory, and the residual's first word kept or written with the error's
  payload. `keptF` gives `PostKF` (`PostK` and `Fun`); `total` adds the frame's facts as `ShuntScalarsT.total`.

  ## Main results

  * `entryF`, `keptF`, `total`
-/

import Rv64mc.Proof.Bus.ShuntScalarsW.Body

namespace Rv64mc.Proof.Bus.ShuntScalarsW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Bus.ShuntScalarsT (PreT PostT OutT PostK Mem KeepR Ctx slots out_miss)
open Rv64mc.Gen.Core.Iter.Adapters.GenericShuntMapRangeUsizH358d5da0.AsIterator.Next (Link tmpl)

set_option rv_sym.heap true in
/-- **After the prologue** (instruction 24), with `Fun`'s facts: the transcript, the residual's first word and the
    size word kept by the prologue's stores. -/
theorem entryF (env : Env) (t : Model.TState) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link)
    (hp : p[i]? = some (tmpl L)) (hL : L.WF p) {need needS : Nat} (hnS : 112 + needS ≤ need)
    (hns : Transcript.NextScalarsT.specT env p L.nextScalars.idx needS)
    (hnsE : Transcript.NextScalarsPE.specE env p L.nextScalars.idx needS)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostKF env t) OutT ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hnx : (env.next m).toNat ≤ env.heapEnd.toNat) (hC : Ctx env top regs m) (hCF : CtxF env t top regs m) :
    ∀ R M, R .x2 = top + 18446744073709551504#64 → R .x10 = regs .x10 → R .x11 = regs .x11 → KeepR regs R →
      Mem env ret top regs m M →
      (∀ a : Word, a.toNat + 8 ≤ top.toNat - 88 ∨ top.toNat ≤ a.toNat → M.getMem a = m.getMem a) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 24, ret, top⟩ :: rest, R, M⟩ := by
  intro R M h2 h10 h11 hKR hM hK
  have hlay := env.layout
  have hlim : env.stackLimit.toNat + 112 ≤ top.toNat := by omega
  have hst := hM.2.2.1
  have hcode := hM.2.1
  have hwA := hC.oA.1
  have haA := hC.oA.2.1
  have hlA := hwA.lt
  have hoA := hC.oA.2.2.1
  have ko : ∀ o : Nat, o + 8 ≤ 40 →
      M.getMem (regs .x11 + BitVec.ofNat 64 o) = m.getMem (regs .x11 + BitVec.ofNat 64 o) :=
    fun o ho => hK _ (by rw [toNat_add_ofNat (by omega)]; rcases hoA.1 with h | h <;> omega)
  have k0 : M.getMem (regs .x11) = m.getMem (regs .x11) := by simpa using ko 0 (by omega)
  have k8 : M.getMem (regs .x11 + 8#64) = m.getMem (regs .x11 + 8#64) := ko 8 (by omega)
  have k16 : M.getMem (regs .x11 + 16#64) = m.getMem (regs .x11 + 16#64) := ko 16 (by omega)
  have k24 : M.getMem (regs .x11 + 24#64) = m.getMem (regs .x11 + 24#64) := ko 24 (by omega)
  have k32 : M.getMem (regs .x11 + 32#64) = m.getMem (regs .x11 + 32#64) := ko 32 (by omega)
  have hO := hC.tO
  obtain ⟨⟨ho1, ho2⟩, ⟨ho3, ho4⟩⟩ := id hO
  simp only [Layouts.Transcript.byteSize, Layouts.Proof.byteSize] at ho1 ho2 ho3 ho4
  have kt : ∀ (b : Word) (n o : Nat), env.Owned m top b n → o + 8 ≤ n →
      M.getMem (b + BitVec.ofNat 64 o) = m.getMem (b + BitVec.ofNat 64 o) := fun b n o h h' =>
    hK _ (by have := h.2; rw [toNat_add_ofNat (by omega)]; rcases h.1 with h | h <;> omega)
  have r328 : M.getMem (m.getMem (regs .x11) + 328#64) = m.getMem (m.getMem (regs .x11) + 328#64) :=
    kt _ 360 328 hO.1 (by omega)
  have hT := hC.tT.of_get (by simpa using kt _ 360 0 hO.1 (by omega)) (kt _ 360 320 hO.1 (by omega)) r328
    (kt _ 48 8 hO.2 (by omega)) (kt _ 48 16 hO.2 (by omega))
  have hOM := hO.of_next hM.1.1 r328
  have hTF : TranscriptAt env M (m.getMem (regs .x11)) t := by
    have hfT := hCF.fT
    have hq := hCF.pS
    unfold InFrame at hfT
    unfold ProofSafe proofAddr at hq
    simp only [Layouts.Transcript.byteSize, Layouts.Transcript.proof, Layouts.Proof.byteSize] at hfT hq
    refine hCF.tF.keep hfT.2 (fun b hb => hK b (Or.inr (by unfold InRange at hb; omega))) ?_
      ⟨hM.1.1, fun b hb => hK b (Or.inl (by omega))⟩
    intro b hb
    simp only [Layouts.Transcript.proof] at hb
    unfold InRange at hb
    simp only [Layouts.Proof.byteSize] at hb
    refine hK b ?_
    rcases hq with h | h
    · unfold Env.Live at h; exact Or.inl (by omega)
    · exact Or.inr (by omega)
  have hr0 : M.getMem (m.getMem (regs .x11 + 32#64)) = m.getMem (m.getMem (regs .x11 + 32#64)) :=
    hK _ (Or.inr hCF.tR)
  have hsw : M.getMem (m.getMem (regs .x11 + 8#64)) = m.getMem (m.getMem (regs .x11 + 8#64)) :=
    hK _ (Or.inr hCF.tC)
  have hR : R .x2 = top + 18446744073709551504#64 ∧ R .x10 = regs .x10 ∧ R .x11 = regs .x11 ∧ KeepR regs R :=
    ⟨h2, h10, h11, hKR⟩
  have hpack : PLift (Mem env ret top regs m M ∧ TranscriptAtT env M (m.getMem (regs .x11)) ∧
      OwnedT env M top (m.getMem (regs .x11))) := ⟨⟨hM, hT, hOM⟩⟩
  have hpk3 : PLift (TranscriptAt env M (m.getMem (regs .x11)) t ∧
      M.getMem (m.getMem (regs .x11 + 32#64)) = m.getMem (m.getMem (regs .x11 + 32#64)) ∧
      M.getMem (m.getMem (regs .x11 + 8#64)) = m.getMem (m.getMem (regs .x11 + 8#64))) := ⟨⟨hTF, hr0, hsw⟩⟩
  clear hM hT hOM hO ho1 ho2 ho3 ho4 kt ko hK hTF hr0 hsw
  rv_introT hR
  rv_symT hp stop [52] with [hL, hlim]
  all_goals
    obtain ⟨hM, hT, hOM⟩ := hpack.down
    obtain ⟨hTF, hr0, hsw⟩ := hpk3.down
    rw [k16, k24] at hc
  · refine bodyF env t p i L hp hL hnS hns hnsE hk hstop hstk hal hW hC hCF (mx := m.getMem (regs .x11 + 24#64))
      (.inl ⟨hc, rfl⟩) _ _ ⟨rfl, ⟨rfl, rfl⟩, rfl, rfl, ?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl, hM, hT, hOM, r328, k16⟩
      hTF hr0 hsw
    all_goals simp only [Tactic.rf]
    · exact k0
    · exact k8
    · exact k32
    · rw [k16]
    · rw [k24]
  · refine bodyF env t p i L hp hL hnS hns hnsE hk hstop hstk hal hW hC hCF (mx := m.getMem (regs .x11 + 16#64))
      (.inr ⟨fun h => absurd (BitVec.lt_def.mp h) (Nat.not_lt.mpr (BitVec.le_def.mp hc)), rfl⟩) _ _
      ⟨rfl, ⟨rfl, rfl⟩, rfl, rfl, ?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl, hM, hT, hOM, r328, k16⟩ hTF hr0 hsw
    all_goals simp only [Tactic.rf]
    · exact k0
    · exact k8
    · exact k32
    · rw [k16]
    · rw [k16]

set_option rv_sym.heap true in
/-- **The shunt's `next` returns `PostKF`.** -/
theorem keptF (env : Env) (t : Model.TState) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link)
    (hp : p[i]? = some (tmpl L)) (hL : L.WF p) {need needS : Nat} (hnS : 112 + needS ≤ need)
    (hns : Transcript.NextScalarsT.specT env p L.nextScalars.idx needS)
    (hnsE : Transcript.NextScalarsPE.specE env p L.nextScalars.idx needS) :
    HoldsT env p i need (PreF env t) (PostKF env t) OutT (Stop := AbortStop) := by
  rv_autoT hp stop [24] with [hL]
  have hC : Ctx env top regs m := hpre_2 ▸ ⟨⟨⟨hpre_6, hpre_7, hpre_8, hpre_9⟩, hpre_10, hpre_11, hpre_12, hpre_13,
    hpre_14⟩, ⟨⟨hpre_15, hpre_16⟩, ⟨hpre_17, hpre_18⟩⟩, ⟨hpre_19, hpre_20, ⟨hpre_21, hpre_22⟩, hpre_23, hpre_24⟩,
    ⟨hpre_25, hpre_26, ⟨hpre_27, hpre_28⟩, hpre_29, hpre_30⟩, hpre_31, ⟨hpre_32, hpre_33, ⟨hpre_34, hpre_35⟩, hpre_36,
    hpre_37⟩, hpre_38, hpre_39, hpre_40⟩
  have hCF : CtxF env t top regs m :=
    hpre_2 ▸ ⟨hpre_41, ⟨hpre_42, hpre_43⟩, hpre_44, hpre_45, hpre_46, hpre_47, hpre_48, hpre_49⟩
  clear hpre_6 hpre_7 hpre_8 hpre_9 hpre_10 hpre_11 hpre_12 hpre_13 hpre_14 hpre_15 hpre_16 hpre_17 hpre_18 hpre_19
    hpre_20 hpre_21 hpre_22 hpre_23 hpre_24 hpre_25 hpre_26 hpre_27 hpre_28 hpre_29 hpre_30 hpre_31 hpre_32 hpre_33
    hpre_34 hpre_35 hpre_36 hpre_37 hpre_38 hpre_39 hpre_40 hpre_41 hpre_42 hpre_43 hpre_44 hpre_45 hpre_46 hpre_47
    hpre_48 hpre_49
  refine entryF env t p i L hp hL hnS hns hnsE hk hstop hpre_3 hpre_50 hpre_51 hpre_5 hC hCF _ _ rfl rfl rfl
    ⟨rfl, rfl⟩ ?_ ?_
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;> rv_closeT
  · have hlay := env.layout
    intro a ha
    repeat rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))]

/-- **The shunt's `next` against its functional total contract**, from `keptF` and `OutT`'s frame
    (`TranscriptAtT.frameS`), as `ShuntScalarsT.total`. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needS : Nat} (hnS : 112 + needS ≤ need)
    (hns : Transcript.NextScalarsT.specT env p L.nextScalars.idx needS)
    (hnsE : Transcript.NextScalarsPE.specE env p L.nextScalars.idx needS) :
    FnT env p i need := fun t =>
  Isa.TContract.mono (keptF env t p i L hp hL hnS hns hnsE) (fun _ _ _ _ h => h)
    (fun _ top regs m _ _ ⟨⟨he, hs, _, hn, hP, _⟩, _⟩ ⟨⟨ha, hf, hst', ⟨hK, hA⟩, hFun⟩, hc⟩ => by
      have hT := hP.1.1.frameS hK (he.2 ▸ hP.1.2.1) hf hn (by omega) (out_miss hP.1).1 (out_miss hP.1).2
      exact ⟨⟨ha, hf, hst', ⟨hT.1, he.2 ▸ hT.2.1, hT.2.2, hA⟩, (fun_elim hFun).1, (fun_elim hFun).2⟩, hc⟩)
    fun _ _ _ _ _ _ _ h => h

end Rv64mc.Proof.Bus.ShuntScalarsW

/-- info: 'Rv64mc.Proof.Bus.ShuntScalarsW.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.ShuntScalarsW.total
