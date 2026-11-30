/-
  Rv64mc.Proof.Bus.ShuntScalarsW.Body

  The shunt's run from the range's check (instruction 52) to `next_scalars`' return (`ShuntScalarsT.body_ok`,
  `call_ok`) with `Fun`'s facts: the transcript at `t` up to the call, the count `cntW` of the size word kept since
  the entry, the residual's first word kept, `next_scalars`' functional contract at the call (`sealedF`).

  ## Main results

  * `callF`, `bodyF`
-/

import Rv64mc.Proof.Bus.ShuntScalarsW.Tail

namespace Rv64mc.Proof.Bus.ShuntScalarsW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Bus.ShuntScalarsT (PreT PostT OutT PostK Mem KeepR FInv TInv CInv BInv Ctx slots nsOut ex_eq)
open Rv64mc.Gen.Core.Iter.Adapters.GenericShuntMapRangeUsizH358d5da0.AsIterator.Next (Link tmpl)

set_option rv_sym.heap true in
/-- **`next_scalars` and the result**, with `Fun`. -/
theorem callF (env : Env) (t : Model.TState) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link)
    (hp : p[i]? = some (tmpl L)) (hL : L.WF p) {need needS : Nat} (hnS : 112 + needS ≤ need)
    (hns : Transcript.NextScalarsT.specT env p L.nextScalars.idx needS)
    (hnsE : Transcript.NextScalarsPE.specE env p L.nextScalars.idx needS)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostKF env t) OutT ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCF : CtxF env t top regs m) :
    ∀ R M, CInv env ret top regs m R M → R .x12 = cntW m (regs .x11) →
      TranscriptAt env M (m.getMem (regs .x11)) t →
      M.getMem (m.getMem (regs .x11 + 32#64)) = m.getMem (m.getMem (regs .x11 + 32#64)) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 66, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hI h12 hTF hr0
  have hlay := env.layout
  have hlim : env.stackLimit.toNat + 112 ≤ top.toNat := by omega
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hM, hT, hO, hO1, h328, h16, hse⟩ := id hI
  have hst := hM.2.2.1
  have hnxM := hM.1.2.1
  have hnm := hM.1.1
  have hcode := hM.2.1
  have hq : ProofSafe env M top (m.getMem (regs .x11)) := by
    have hq0 := hCF.pS
    unfold ProofSafe proofAddr at hq0 ⊢
    simp only [Layouts.Transcript.proof] at hq0 ⊢
    rw [h328]
    rcases hq0 with h | h
    · exact .inl (by unfold Env.Live at h ⊢; omega)
    · exact .inr h
  have hns' := sealedF (c := cntW m (regs .x11)) hns hnsE hT hO hO1 hnxM hlim hW.top_le hal hTF hCF.fT hq
  have hR : R .x2 = top + 18446744073709551504#64 ∧ KeepR regs R ∧ R .x8 = regs .x10 ∧ R .x9 = regs .x11 ∧
      R .x18 = m.getMem (regs .x11) ∧ R .x19 = m.getMem (regs .x11 + 32#64) ∧
      R .x24 = 18446744073709551615#64 ∧ R .x25 = 18446744073709551614#64 ∧
      R .x10 = top + 18446744073709551504#64 ∧ R .x11 = m.getMem (regs .x11) ∧ R .x12 = cntW m (regs .x11) :=
    ⟨hI.1, hI.2.1, hI.2.2.1, hI.2.2.2.1, hI.2.2.2.2.1, hI.2.2.2.2.2.1, hI.2.2.2.2.2.2.1, hI.2.2.2.2.2.2.2.1,
      hI.2.2.2.2.2.2.2.2.1, hI.2.2.2.2.2.2.2.2.2.1, h12⟩
  have hwS := hC.oS.1
  have haS := hC.oS.2.1
  have hwR := hC.oR.1
  have haR := hC.oR.2.1
  have hpack : PLift (Mem env ret top regs m M ∧ TranscriptAtT env M (m.getMem (regs .x11)) ∧
      OwnedT env M top (m.getMem (regs .x11))) := ⟨⟨hM, hT, hO⟩⟩
  have hpk2 : PLift (M.getMem (m.getMem (regs .x11 + 32#64)) = m.getMem (m.getMem (regs .x11 + 32#64)) ∧
      M.getMem (m.getMem (regs .x11) + 328#64) = m.getMem (m.getMem (regs .x11) + 328#64)) := ⟨⟨hr0, h328⟩⟩
  clear hI hM hT hO hO1 hTF hq hr0 h328
  rv_introT hR
  rv_symT hp stop [70] with [hL, hlim] using [hns']
  -- `next_scalars`' arguments
  · unfold CallPreF; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · obtain ⟨hM, hT, hO⟩ := hpack.down
    obtain ⟨hr0, h328⟩ := hpk2.down
    have hsp : (top + 18446744073709551504#64).toNat = top.toNat - 112 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hO' := hO
    obtain ⟨⟨ho1, ho2⟩, -⟩ := hO'
    simp only [Layouts.Transcript.byteSize] at ho1 ho2
    have hoA := hC.oA
    obtain ⟨hwA, -, ⟨hoA1, hoA2⟩, hapAT, -⟩ := hoA
    unfold Apart at hapAT
    simp only [Layouts.Transcript.byteSize] at hapAT
    have hlA := hwA.lt
    have hlR := hwR.lt
    have hRT := hC.oR.2.2.2.1
    unfold Apart at hRT
    simp only [Layouts.Transcript.byteSize] at hRT
    have htR := hCF.tR
    have r10 : (updReg (Tactic.rf (R .x0) L.s0.hi (top + 18446744073709551504#64) (R .x3) (R .x4) (R .x5) (R .x6)
        (R .x7) (regs .x10) (regs .x11) (top + 18446744073709551504#64) (m.getMem (regs .x11))
        (cntW m (regs .x11)) (R .x13) (R .x14) (R .x15) (R .x16) (R .x17) (m.getMem (regs .x11))
        (m.getMem (regs .x11 + 32#64)) (R .x20) (R .x21) (R .x22) (R .x23) (18446744073709551615#64)
        (18446744073709551614#64) (regs .x26) (regs .x27) (R .x28) (R .x29) (R .x30) (R .x31))
      .x1 (L.base + 140#64)) .x10 = top + 18446744073709551504#64 := rfl
    have r11 : (updReg (Tactic.rf (R .x0) L.s0.hi (top + 18446744073709551504#64) (R .x3) (R .x4) (R .x5) (R .x6)
        (R .x7) (regs .x10) (regs .x11) (top + 18446744073709551504#64) (m.getMem (regs .x11))
        (cntW m (regs .x11)) (R .x13) (R .x14) (R .x15) (R .x16) (R .x17) (m.getMem (regs .x11))
        (m.getMem (regs .x11 + 32#64)) (R .x20) (R .x21) (R .x22) (R .x23) (18446744073709551615#64)
        (18446744073709551614#64) (regs .x26) (regs .x27) (R .x28) (R .x29) (R .x30) (R .x31))
      .x1 (L.base + 140#64)) .x11 = m.getMem (regs .x11) := rfl
    have hM1 := hM.call (K := 88) slots (by omega) (by rw [hsp]; omega) hret1_14 hret1_32 hret1_15
      (fun a ha => by
        rcases nsOut r10 r11 ha with h | h | h
        · unfold InRange at h; rw [hsp] at h; exact Or.inl ⟨by omega, by omega⟩
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
      (fun a h1 h2 => keep1_1 a (Tactic.le_of_toNat (by rw [hsp]; omega)) (fun ha => by
        rcases nsOut r10 r11 ha with h | h | h
        · unfold InRange at h; rw [hsp] at h; omega
        · unfold InRange at h; rcases ho1 with h' | h' <;> omega
        · have := congrArg BitVec.toNat h
          rw [toNat_add_ofNat (by simp only [Layouts.Transcript.stream_offset]; omega)] at this
          simp only [Layouts.Transcript.stream_offset] at this
          rcases ho1 with h' | h' <;> omega))
    have h16' : m1.getMem (regs .x11 + 16#64) = m.getMem (regs .x11 + 16#64) + 1#64 := by
      have e16 : (regs .x11 + 16#64).toNat = (regs .x11).toNat + 16 := toNat_add_ofNat (by omega)
      rw [keep1_2 _ (by rw [e16, hsp]; rcases hoA1 with h | h <;> omega) (fun ha => by
        rcases nsOut r10 r11 ha with h | h | h
        · unfold InRange at h; rw [hsp, e16] at h; rcases hoA1 with h' | h' <;> omega
        · unfold InRange at h; rw [e16] at h; omega
        · have := congrArg BitVec.toNat h
          rw [e16, toNat_add_ofNat (by simp only [Layouts.Transcript.stream_offset]; omega)] at this
          simp only [Layouts.Transcript.stream_offset] at this
          omega)]
      exact h16
    have hr0' : m1.getMem (m.getMem (regs .x11 + 32#64)) = m.getMem (m.getMem (regs .x11 + 32#64)) := by
      rw [keep1_2 _ (by rw [hsp]; omega) (fun ha => by
        rcases nsOut r10 r11 ha with h | h | h
        · unfold InRange at h; rw [hsp] at h; omega
        · unfold InRange at h; omega
        · have := congrArg BitVec.toNat h
          rw [toNat_add_ofNat (by simp only [Layouts.Transcript.stream_offset]; omega)] at this
          simp only [Layouts.Transcript.stream_offset] at this
          omega)]
      exact hr0
    have hnq : NsQ env t top (m.getMem (regs .x11)) (cntW m (regs .x11)) M m1 := hret1_31
    have hp328 : m1.getMem (m.getMem (regs .x11) + 328#64) = m.getMem (m.getMem (regs .x11) + 328#64) := by
      exact hret1_29.trans h328
    exact tailF env t p i L hp hk hstk (by omega) hal hW hC hCF _ _ M
      ⟨rfl, ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, hM1, ⟨hret1_16, hret1_17, hret1_18, hret1_19⟩, hret1_30, h16', hse⟩
      ⟨hnq, hM.1.1, hr0', hp328⟩

set_option rv_sym.heap true in
/-- **The body**, with `Fun`: the exhausted range's `None`, the transcript and the residual kept; or the start
    advanced and `next_scalars` for `cntW`. -/
theorem bodyF (env : Env) (t : Model.TState) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link)
    (hp : p[i]? = some (tmpl L)) (hL : L.WF p) {need needS : Nat} (hnS : 112 + needS ≤ need)
    (hns : Transcript.NextScalarsT.specT env p L.nextScalars.idx needS)
    (hnsE : Transcript.NextScalarsPE.specE env p L.nextScalars.idx needS)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostKF env t) OutT ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCF : CtxF env t top regs m) {mx : Word}
    (hmx : (m.getMem (regs .x11 + 16#64) < m.getMem (regs .x11 + 24#64) ∧ mx = m.getMem (regs .x11 + 24#64)) ∨
      (¬ m.getMem (regs .x11 + 16#64) < m.getMem (regs .x11 + 24#64) ∧ mx = m.getMem (regs .x11 + 16#64))) :
    ∀ R M, BInv env ret top regs m mx R M → TranscriptAt env M (m.getMem (regs .x11)) t →
      M.getMem (m.getMem (regs .x11 + 32#64)) = m.getMem (m.getMem (regs .x11 + 32#64)) →
      M.getMem (m.getMem (regs .x11 + 8#64)) = m.getMem (m.getMem (regs .x11 + 8#64)) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 52, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hI hTF hr0 hsw
  have hlay := env.layout
  have hlim : env.stackLimit.toNat + 112 ≤ top.toNat := by omega
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hM, hT, hO, h328, h16⟩ := id hI
  have hst := hM.2.2.1
  have hnxM := hM.1.2.1
  have hnm := hM.1.1
  have hcode := hM.2.1
  have hR : R .x2 = top + 18446744073709551504#64 ∧ KeepR regs R ∧ R .x8 = regs .x10 ∧ R .x9 = regs .x11 ∧
      R .x18 = m.getMem (regs .x11) ∧ R .x20 = m.getMem (regs .x11 + 8#64) ∧ R .x19 = m.getMem (regs .x11 + 32#64) ∧
      R .x21 = m.getMem (regs .x11 + 16#64) + 1#64 ∧ R .x22 = 0#64 - mx ∧ R .x23 = 1#64 ∧
      R .x24 = 18446744073709551615#64 ∧ R .x25 = 18446744073709551614#64 :=
    ⟨hI.1, hI.2.1, hI.2.2.1, hI.2.2.2.1, hI.2.2.2.2.1, hI.2.2.2.2.2.1, hI.2.2.2.2.2.2.1, hI.2.2.2.2.2.2.2.1,
      hI.2.2.2.2.2.2.2.2.1, hI.2.2.2.2.2.2.2.2.2.1, hI.2.2.2.2.2.2.2.2.2.2.1, hI.2.2.2.2.2.2.2.2.2.2.2.1⟩
  have hwA := hC.oA.1
  have haA := hC.oA.2.1
  have hwS := hC.oS.1
  have haS := hC.oS.2.1
  have hwR := hC.oR.1
  have haR := hC.oR.2.1
  have hwC := hC.wC
  have haC := hC.aC
  have hpack : PLift (Mem env ret top regs m M ∧ TranscriptAtT env M (m.getMem (regs .x11)) ∧
      OwnedT env M top (m.getMem (regs .x11))) := ⟨⟨hM, hT, hO⟩⟩
  have hpk2 : PLift ((m.getMem (regs .x11 + 16#64) < m.getMem (regs .x11 + 24#64) ∧
      mx = m.getMem (regs .x11 + 24#64)) ∨
      (¬ m.getMem (regs .x11 + 16#64) < m.getMem (regs .x11 + 24#64) ∧ mx = m.getMem (regs .x11 + 16#64))) := ⟨hmx⟩
  have hpk3 : PLift (TranscriptAt env M (m.getMem (regs .x11)) t ∧
      M.getMem (m.getMem (regs .x11 + 32#64)) = m.getMem (m.getMem (regs .x11 + 32#64)) ∧
      M.getMem (m.getMem (regs .x11 + 8#64)) = m.getMem (m.getMem (regs .x11 + 8#64))) := ⟨⟨hTF, hr0, hsw⟩⟩
  clear hI hM hT hO hmx hTF hr0 hsw
  rv_introT hR
  rv_symT hp stop [98, 66] with [hL, hlim]
  all_goals
    obtain ⟨hM, hT, hO⟩ := hpack.down
    have hmx := hpk2.down
    obtain ⟨hTF, hr0, hsw⟩ := hpk3.down
    have hlS := hwS.lt
    have hlA := hwA.lt
    have hlT := hC.tT.2.1.lt
    have hlP := hC.tT.2.2.2.2.1.lt
    have hlR := hwR.lt
    have hST := hC.oS.2.2.2.1
    have hSP := hC.oS.2.2.2.2
    have hSA := hC.apSA
    have hAT := hC.oA.2.2.2.1
    have hAP := hC.oA.2.2.2.2
    have hRA := hC.apRA
    have hoS := hC.oS.2.2.1
    have hoA := hC.oA.2.2.1
    have hSR := hCF.aSR
    have htS := hCF.tS
    have htA := hCF.tA
    have htR := hCF.tR
    have hfT := hCF.fT
    unfold Apart at hST hSP hSA hAT hAP hRA hSR
    unfold InFrame at hfT
    simp only [Layouts.Transcript.byteSize, Layouts.Proof.byteSize] at hST hSP hAT hAP hlT hlP hfT
    have hnx' := hM.1.2.1
    have hnm' := hM.1.1
    have hlimS : env.stackLimit.toNat ≤ top.toNat := by omega
    have e16 := toNat_add_ofNat (a := regs .x11) (k := 16) (by omega)
    have e320 := toNat_add_ofNat (a := m.getMem (regs .x11)) (k := 320) (by omega)
    have e328 := toNat_add_ofNat (a := m.getMem (regs .x11)) (k := 328) (by omega)
    have eP8 := toNat_add_ofNat (a := m.getMem (m.getMem (regs .x11) + 328#64)) (k := 8) (by omega)
    have eP16 := toNat_add_ofNat (a := m.getMem (m.getMem (regs .x11) + 328#64)) (k := 16) (by omega)
  -- the range exhausted: `None`
  · have hM1 := ShuntScalarsT.Mem.out hM (a := regs .x10) (v := 18446744073709551615#64) (by omega)
      (hwS.sub (Nat.le_refl _) (by omega))
      (by have := hM.1.1; rcases hoS.1 with h | h <;> omega) (.inl ⟨Nat.le_refl _, by omega⟩)
    have hex := ex_eq hc
    refine finF env t p i L hp hk hstk (by omega) hal hW _ _ ⟨rfl, ⟨rfl, rfl⟩, hM1, ?_, ?_, ?_, ?_⟩ ?_
    · exact spongeT_of_get hT.1 (MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)))
        (MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)))
    · intro _; exact MachineState.getMem_setMem_eq
    · intro hlt
      rcases hmx with ⟨-, h⟩ | ⟨h, -⟩
      · rw [h] at hex; rw [hex] at hlt; exact absurd hlt (BitVec.lt_irrefl _)
      · exact absurd hlt h
    · intro h; exact absurd MachineState.getMem_setMem_eq h
    · refine fun_intro (fun hlt => ?_) (fun _ => ⟨?_, ?_⟩)
      · exfalso
        rcases hmx with ⟨-, h⟩ | ⟨h, -⟩
        · rw [h] at hex; rw [hex] at hlt; exact absurd hlt (BitVec.lt_irrefl _)
        · exact h hlt
      · have hnM : (env.next M).toNat ≤ env.heapEnd.toNat := hM.1.2.1
        refine hTF.keep (by simpa using hfT.2) (Transcript.keeps_store Transcript.keeps_refl fun h => ?_)
          (Transcript.keeps_store Transcript.keeps_refl fun h => ?_)
          (Transcript.heapKept_store Transcript.heapKept_refl hlimS htS hnM)
        · unfold InRange at h; simp only [Layouts.Transcript.byteSize] at h; omega
        · simp only [Layouts.Transcript.proof] at h
          rw [h328] at h; unfold InRange at h; simp only [Layouts.Proof.byteSize] at h; omega
      · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]; exact hr0
  -- the start advanced: `next_scalars`' call
  · have hse : m.getMem (regs .x11 + 16#64) < m.getMem (regs .x11 + 24#64) := by
      rcases hmx with ⟨h, -⟩ | ⟨-, h⟩
      · exact h
      · exact absurd (by rw [h]; bv_omega) hc
    have rd : ∀ a : Word, a.toNat + 8 ≤ (regs .x11).toNat + 16 ∨ (regs .x11).toNat + 24 ≤ a.toNat →
        (M.setMem (regs .x11 + 16#64) (m.getMem (regs .x11 + 16#64) + 1#64)).getMem a = M.getMem a := fun a ha =>
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))
    have hn1 : env.next (M.setMem (regs .x11 + 16#64) (m.getMem (regs .x11 + 16#64) + 1#64)) = env.next M :=
      Tactic.next_setMem (hwA.ne_next_add (o := 16) (by omega))
    have r328 := rd (m.getMem (regs .x11) + 328#64) (by omega)
    have hT1 := hT.of_get (rd _ (by omega)) (rd _ (by omega)) r328 (by rw [h328]; exact rd _ (by omega))
      (by rw [h328]; exact rd _ (by omega))
    have hOt := hO.of_next (by rw [hn1]) r328
    have hnM : (env.next M).toNat ≤ env.heapEnd.toNat := hM.1.2.1
    refine callF env t p i L hp hL hnS hns hnsE hk hstop hstk hal hW hC hCF _ _
      ⟨rfl, ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        ShuntScalarsT.Mem.out hM (by omega) (hwA.sub (by omega) (by omega))
          (by have := hM.1.1; rcases hoA.1 with h | h <;> omega) (.inr (.inl rfl)),
        hT1, hOt, hOt.mono (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega), by rw [r328, h328],
        MachineState.getMem_setMem_eq, hse⟩ ?_ ?_ ?_
    · show 1#64 <<< (M.getMem (m.getMem (regs .x11 + 8#64)) &&& 63#64).toNat = cntW m (regs .x11)
      rw [hsw]; rfl
    · refine hTF.keep (by simpa using hfT.2) (Transcript.keeps_store Transcript.keeps_refl fun h => ?_)
        (Transcript.keeps_store Transcript.keeps_refl fun h => ?_)
        (Transcript.heapKept_store Transcript.heapKept_refl hlimS (by omega) hnM)
      · unfold InRange at h; simp only [Layouts.Transcript.byteSize] at h; omega
      · simp only [Layouts.Transcript.proof] at h
        rw [h328] at h; unfold InRange at h; simp only [Layouts.Proof.byteSize] at h; omega
    · rw [rd _ (by omega)]; exact hr0

end Rv64mc.Proof.Bus.ShuntScalarsW
