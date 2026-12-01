/-
  Rv64mc.Proof.Transcript.NextScalarsPE

  `Transcript::next_scalars` (function 44) against its partial contract with the error's payload (`specE`):
  `Spec.Transcript.NextScalars.Post`, and on `Err` the error's first word (`slot + 8`, `Layouts.ResultVecE.Err.f0`)
  not `Result<(), VerifierError>`'s `Ok` niche (`usize::MAX`), so that a caller passing the error on returns an `Err`.
  The exit copies the residual into the slot exactly when the residual's first word is not that niche, so the branch
  condition gives the payload; the proof is `NextScalarsP.ok`'s, its parts reused, with the exit re-proved (`fin_okE`).

  ## Main definitions

  * `PostE`, `specE`

  ## Main results

  * `fin_okE`, `okE`
-/

import Rv64mc.Proof.Transcript.NextScalarsP

namespace Rv64mc.Proof.Transcript.NextScalarsPE

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Transcript Rv64mc.Spec.Transcript.NextScalars
open Rv64mc.Spec.Runtime Rv64mc.Proof.Transcript Rv64mc.Proof.Transcript.NextScalarsP
open Rv64mc.Gen.Verifier.Transcript.Transcript.NextScalars (Link tmpl)

/-- `NextScalars.Post`, and on `Err` the error's first word not `Result<(), VerifierError>`'s `Ok` niche. -/
def PostE (env : Env) (t : Model.TState) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word)
    (m' : MachineState) : Prop :=
  Post env t regs m r' m' ∧
    match (Model.TM.nextScalars (regs .x12).toNat).run t with
    | none => m'.getMem (regs .x10 + 8#64) ≠ BitVec.ofNat 64 Layouts.ResultUnit.Ok.tag
    | some _ => True

/-- **`next_scalars`' partial contract with the error's payload.** -/
def specE (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ t, Holds env p i need (Pre env t) (PostE env t) (NextScalar.Out Layouts.ResultVecE.byteSize)

variable {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link}

set_option rv_sym.heap true in
/-- **The exit**, with the error's payload: the residual's first word, copied on `Err` exactly when it is not the
    niche. -/
theorem fin_okE (hp : p[i]? = some (tmpl L)) {need : Nat} {G : State rvIsa → Prop} {n : Nat}
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t0 : Model.TState}
    (hk : ∀ r' m', Holds.post env (PostE env t0) (NOut) ret top regs m r' m' →
      rvIsa.SafeN p sp1Ctx G n Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 192 ≤ need) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hC : Ctx env top t0 regs m) :
    ∀ t cap ptr xs R M, FinInv env ret top regs m t0 t cap ptr xs R M →
      rvIsa.SafeN p sp1Ctx G n Q ⟨⟨i, 146, ret, top⟩ :: rest, R, M⟩ := by
  intro t cap ptr xs R M hinv
  obtain ⟨-, -, -, -, hB, hok, herr⟩ := id hinv
  have hF := hB.1
  rv_intro hinv
  rv_sym hp with [(by omega : env.stackLimit.toNat + 192 ≤ top.toNat)]
  all_goals
    have hlay := env.layout
    have hlim : env.stackLimit.toNat ≤ top.toNat := by omega
    obtain ⟨hSt, hSl⟩ := hC.fS
    obtain ⟨hTt, hTl⟩ := hC.fT
    have hST := hC.aST
    have hSP := hC.aSP
    unfold Apart at hST hSP
    simp only [Layouts.Transcript.byteSize, Layouts.ResultVecE.byteSize, Layouts.Proof.byteSize] at hSl hTl hST hSP
    have e8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := toNat_add_ofNat (by omega)
    have e16 : (regs .x10 + 16#64).toNat = (regs .x10).toNat + 16 := toNat_add_ofNat (by omega)
    have hnM : (env.next M).toNat ≤ env.heapEnd.toNat := hF.2.1
    have o0 : NOut regs m (regs .x10) := Or.inl ⟨Nat.le_refl _, by simp only [Layouts.ResultVecE.byteSize]; omega⟩
    have o8 : NOut regs m (regs .x10 + 8#64) := Or.inl (by
      simp only [InRange, Layouts.ResultVecE.byteSize]; rw [e8]; omega)
    have o16 : NOut regs m (regs .x10 + 16#64) := Or.inl (by
      simp only [InRange, Layouts.ResultVecE.byteSize]; rw [e16]; omega)
    have n0 : regs .x10 ≠ env.nextAddr := Tactic.ne_of_toNat (by omega)
    have n8 : regs .x10 + 8#64 ≠ env.nextAddr := Tactic.ne_of_toNat (by omega)
    have n16 : regs .x10 + 16#64 ≠ env.nextAddr := Tactic.ne_of_toNat (by omega)
    have hne8 : regs .x10 ≠ regs .x10 + 8#64 := Tactic.ne_of_toNat (by omega)
    have hne16 : regs .x10 ≠ regs .x10 + 16#64 := Tactic.ne_of_toNat (by omega)
    have hne816 : regs .x10 + 8#64 ≠ regs .x10 + 16#64 := Tactic.ne_of_toNat (by omega)
  all_goals try first
    | exact Tactic.frame_out (Tactic.frame_out (Tactic.frame_out hF o0 n0) o8 n8) o16 n16
    | (rw [herr hc]; done)
    | (rw [herr hc]; exact hc)
    | (obtain ⟨-, hrun, -⟩ := hok hc; rw [hrun]; trivial)
  obtain ⟨hTr, hrun, hlc, hcap, hfr, hel⟩ := hok hc
  rw [hrun]
  have hkS : ∀ b : Word, b.toNat < top.toNat → (((M.setMem (regs .x10) (BitVec.ofNat 64 cap)).setMem
      (regs .x10 + 8#64) ptr).setMem (regs .x10 + 16#64) (BitVec.ofNat 64 xs.length)).getMem b = M.getMem b :=
    fun b hb => by
      rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
  refine ⟨⟨ptr, cap, ⟨?_, ?_, ?_, by simpa using hlc, hcap, hel.keep fun b hb => hkS b ?_⟩, ?_⟩, ?_⟩
  · simp only [vecPtr, Layouts.Vec.ptr]
    rw [MachineState.getMem_setMem_ne hne816, MachineState.getMem_setMem_eq]
  · simp only [vecCap, Layouts.Vec.cap, BitVec.add_zero]
    rw [MachineState.getMem_setMem_ne hne16, MachineState.getMem_setMem_ne hne8, MachineState.getMem_setMem_eq]
  · simp only [vecLen, Layouts.Vec.len, List.length_map]
    rw [MachineState.getMem_setMem_eq]
  · unfold InRange at hb
    simp only [List.length_map, Layouts.E.byteSize] at hb
    rcases hfr with hfr | hfr
    · omega
    · unfold Env.Fresh at hfr; simp only [Layouts.E.byteSize] at hfr; omega
  · rcases hfr with hfr | hfr
    · exact Or.inl hfr
    · refine Or.inr ⟨hfr.1, ?_⟩
      rw [Tactic.next_setMem n16, Tactic.next_setMem n8, Tactic.next_setMem n0]
      exact hfr.2
  · have hTM := hTr.at hC hB hnx hlim
    have h328 : (regs .x11 + 328#64).toNat = (regs .x11).toNat + 328 := toNat_add_ofNat (by omega)
    have hq328 : M.getMem (regs .x11 + 328#64) = m.getMem (regs .x11 + 328#64) :=
      hF.getMem_above hlim (by omega) fun h => by
        simp only [NOut, NextScalar.Out, InRange, Layouts.ResultVecE.byteSize, Layouts.Sponge.byteSize,
          Layouts.Transcript.stream_offset] at h
        rcases h with h | h | h
        · omega
        · omega
        · have := congrArg BitVec.toNat h
          rw [h328, toNat_add_ofNat (by omega)] at this; omega
    have hnT : ∀ b : Word, b.toNat < (regs .x10).toNat + 24 → (regs .x10).toNat ≤ b.toNat →
        ¬ InRange (regs .x11) Layouts.Transcript.byteSize b := fun b h1 h2 h => by
      unfold InRange at h; simp only [Layouts.Transcript.byteSize] at h; omega
    have hnP : ∀ b : Word, b.toNat < (regs .x10).toNat + 24 → (regs .x10).toNat ≤ b.toNat →
        ¬ InRange (M.getMem (regs .x11 + BitVec.ofNat 64 Layouts.Transcript.proof)) Layouts.Proof.byteSize b :=
      fun b h1 h2 h => by
        simp only [Layouts.Transcript.proof] at h
        rw [hq328] at h; unfold InRange at h; unfold proofAddr at hSP
        simp only [Layouts.Proof.byteSize] at h; simp only [Layouts.Transcript.proof] at hSP; omega
    refine hTM.keep (by simpa using hTl) ?_ ?_ (heapKept_store (heapKept_store (heapKept_store heapKept_refl
      hlim hSt hnM) hlim (by omega) hnM) hlim (by omega) hnM)
    · exact keeps_store (keeps_store (keeps_store keeps_refl (hnT _ (by omega) (by omega)))
        (hnT _ (by omega) (by omega))) (hnT _ (by omega) (by omega))
    · exact keeps_store (keeps_store (keeps_store keeps_refl (hnP _ (by omega) (by omega)))
        (hnP _ (by omega) (by omega))) (hnP _ (by omega) (by omega))

set_option rv_sym.heap true in
/-- **`next_scalars` keeps its contract with the error's payload**: `NextScalarsP.ok` with `fin_okE`. -/
theorem okE (hp : p[i]? = some (tmpl L)) (hL : L.WF p) {need needI needA needR needH : Nat}
    (hnI : 192 + needI ≤ need) (hnA : 192 + needA ≤ need) (hnR : 192 + needR ≤ need) (hnH : 192 + needH ≤ need)
    (hhe : env.heapEnd.toNat < 2 ^ 63) (hit : ScalarsIter.spec env p L.next.idx needI)
    (hal : AllocSpec env p L.alloc.idx needA) (hR : ReserveSpecA env 8 16 p L.reserve.idx needR)
    (hhr : NoReturn env p L.handleError.idx needH) : specE env p i need := by
  intro t0
  rv_auto hp stop [48, 146] with [hL] using [hit t0]
  all_goals
    rw [hpre_2] at hpre_7 hpre_9 hpre_11
    have hC : Ctx env top t0 regs m := ⟨hpre_6, ⟨hpre_7, hpre_8⟩, ⟨hpre_9, hpre_10⟩, hpre_11, hpre_12, hpre_13⟩
    have hlay := env.layout
    have hlim : env.stackLimit.toNat ≤ top.toNat := by omega
    unfold proofAddr at hpre_11 hpre_13
    simp only [Layouts.Transcript.byteSize, Layouts.ResultVecE.byteSize, Layouts.Proof.byteSize,
      Layouts.Transcript.proof] at hpre_8 hpre_10 hpre_11 hpre_12 hpre_13
    rw [← pro.eq_1] at *
    have hpk : ∀ b : Word, b.toNat < top.toNat - 192 ∨ top.toNat ≤ b.toNat →
        (pro m top ret regs).getMem b = m.getMem b := fun b hb => pro_keep (by omega) hb
    have hpn : env.next (pro m top ret regs) = env.next m := hpk _ (Or.inl (by omega))
    have hp328 : (pro m top ret regs).getMem (regs .x11 + 328#64) = m.getMem (regs .x11 + 328#64) :=
      hpk _ (Or.inr (by rw [toNat_add_ofNat (by omega)]; omega))
    have e192 : (top + 18446744073709551424#64).toNat = top.toNat - 192 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have e504 : (top + 18446744073709551504#64).toNat = top.toNat - 112 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have e448 : (top + 18446744073709551448#64).toNat = top.toNat - 168 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have e432 : (top + 18446744073709551432#64).toNat = top.toNat - 184 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  · refine hpre_6.stack (by simpa using hpre_8) hpre_7 hC.pS hpre_5 fun b hb => hpk b ?_
    omega
  iterate 4
    · simp only [ProofSafe, Apart, ScalarsIter.shuntT, ScalarsIter.shuntRes, proofAddr, Layouts.Transcript.proof,
        Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, Layouts.OptionE.byteSize, Layouts.Proof.byteSize,
        Env.Live, pro_T, pro_R, hp328, hpn, BitVec.add_assoc, BitVec.reduceAdd, e504, e448, e432, e192]
      rcases hpre_11 with h | h <;> (try unfold Env.Live at h) <;> omega
  all_goals
    have hF1 := hret1_14
    have hn1 : (env.next m1).toNat ≤ env.heapEnd.toNat := hF1.2.1
    have hnP : (env.next (pro m top ret regs)).toNat ≤ env.heapEnd.toNat := by rw [hpn]; exact hpre_5
    have hFP : env.Frame top (NOut regs m) m (pro m top ret regs) := pro_frame (by omega) hpre_5
    have kI : ∀ b : Word, top.toNat - 192 ≤ b.toNat → (b.toNat + 8 ≤ top.toNat - 184 ∨
        (top.toNat - 168 ≤ b.toNat ∧ b.toNat + 8 ≤ top.toNat - 160) ∨
        (top.toNat - 152 ≤ b.toNat ∧ b.toNat + 8 ≤ top.toNat - 112) ∨
        (top.toNat - 88 ≤ b.toNat ∧ b.toNat < top.toNat)) →
        m1.getMem b = (pro m top ret regs).getMem b := fun b h1 h2 =>
      hF1.getMem_above (by rw [e192]; omega) (by rw [e192]; omega) fun h => by
        simp only [ScalarsIter.Out, ScalarsIter.shuntT, ScalarsIter.shuntRes, InRange, Lprog.updReg_apply,
          Tactic.rf, reduceCtorEq, ↓reduceIte, pro_T, pro_R, Layouts.OptionE.byteSize, Layouts.Sponge.byteSize,
          Layouts.Transcript.stream_offset, BitVec.add_assoc, BitVec.reduceAdd, e504, e432] at h
        rcases h with h | h | h | h | h
        · omega
        · have := congrArg BitVec.toNat h
          rw [show (top + 18446744073709551456#64).toNat = top.toNat - 160 by
            rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega] at this; omega
        · omega
        · have := congrArg BitVec.toNat h
          rw [toNat_add_ofNat (by omega)] at this; omega
        · omega
    have kF : ∀ c : Nat, 0 < c → c ≤ 192 → (c ≤ 88 ∨ 120 ≤ c ∧ c ≤ 152 ∨ c = 168 ∨ 192 ≤ c) →
        m1.getMem (top + BitVec.ofNat 64 (2 ^ 64 - c)) =
          (pro m top ret regs).getMem (top + BitVec.ofNat 64 (2 ^ 64 - c)) := fun c h1 h2 h3 => by
      have e : (top + BitVec.ofNat 64 (2 ^ 64 - c)).toNat = top.toNat - c := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      exact kI _ (by rw [e]; omega) (by rw [e]; omega)
    obtain ⟨ps1, ps2, ps3, ps4, ps5, ps6, ps7⟩ := pro_saved (m := m) (top := top) (ret := ret) (regs := regs)
    have hB1 : BaseM env ret top regs m m1 :=
      ⟨hFP.trans hF1 (by rw [e192]; omega) (fun a h => by
          simp only [ScalarsIter.Out, ScalarsIter.shuntT, ScalarsIter.shuntRes, InRange, Lprog.updReg_apply,
            Tactic.rf, reduceCtorEq, ↓reduceIte, pro_T, pro_R, Layouts.OptionE.byteSize, Layouts.Sponge.byteSize,
            BitVec.add_assoc, BitVec.reduceAdd, e504, e432] at h
          rcases h with h | h | h | h | h
          · exact Or.inl ⟨by omega, by omega⟩
          · rw [h]; exact Or.inl (by rw [show (top + 18446744073709551456#64).toNat = top.toNat - 160 by
              rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega]; omega)
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
          · exact Or.inl ⟨by omega, by omega⟩), hret1_15,
        (kF 8 (by omega) (by omega) (by omega)).trans ps1, (kF 16 (by omega) (by omega) (by omega)).trans ps2,
        (kF 24 (by omega) (by omega) (by omega)).trans ps3, (kF 32 (by omega) (by omega) (by omega)).trans ps4,
        (kF 40 (by omega) (by omega) (by omega)).trans ps5, (kF 48 (by omega) (by omega) (by omega)).trans ps6,
        (kF 56 (by omega) (by omega) (by omega)).trans ps7⟩
    have hfin := fin_okE (L := L) hp (Q := Q) (G := G) (n := n) (rest := rest) hk hpre_3 (by omega) hpre_5 hC
    simp only [ScalarsIter.shuntT, ScalarsIter.shuntStart, ScalarsIter.shuntEnd, ScalarsIter.shuntRes,
      ScalarsIter.Step, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, BitVec.add_assoc,
      BitVec.reduceAdd, pro_T, pro_S, pro_E, pro_R, pro_res] at hret1_16 hret1_17
  -- `None` at once: the count `0` (the Model's run ends) or the error (it fails); an empty vector
  · have hel0 : EListAt m1 8#64 (([] : List E).map Model.limbs) := ⟨by simp, fun k hk => absurd hk (by simp)⟩
    by_cases h0 : (regs .x12).toNat = 0
    · obtain ⟨-, hTm, hrk⟩ := hret1_17 (by rw [BitVec.le_def]; simp [h0])
      refine hfin t0 0 8#64 [] _ _ ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hc, rfl, rfl, hB1,
        fun _ => ⟨TrM.of_at (like_refl t0) hTm, ?_, by simp, by decide, Or.inl rfl, hel0⟩,
        fun h => absurd hrk h⟩
      rw [h0]; rfl
    · obtain ⟨-, hst⟩ := hret1_16 (by rw [BitVec.lt_def]; simp; omega)
      rcases hn : Model.TM.nextScalar.run t0 with _ | ⟨v, t'⟩ <;> rw [hn] at hst
      · refine hfin t0 0 8#64 [] _ _ ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hc, rfl, rfl, hB1,
          fun h => absurd h hst.2, fun _ => ?_⟩
        rw [← ext_nil ((Model.TM.nextScalars (regs .x12).toNat).run t0),
          show (regs .x12).toNat = ((regs .x12).toNat - 1) + 1 by omega, ext_fail hn]
      · simp only [OptionEAt, Layouts.OptionE.tagOffset, Layouts.OptionE.Some.tag, BitVec.add_zero] at hst
        rw [hst.1.1] at hc; exact absurd hc (by decide)
  -- `Some v`: on to `alloc` and the loop
  · have h0 : (regs .x12).toNat ≠ 0 := fun h0 => by
      obtain ⟨hnone, -, -⟩ := hret1_17 (by rw [BitVec.le_def]; simp [h0])
      simp only [OptionEAt, Layouts.OptionE.tagOffset, Layouts.OptionE.None.tag, BitVec.add_zero] at hnone
      exact hc hnone
    obtain ⟨hst1, hst⟩ := hret1_16 (by rw [BitVec.lt_def]; simp; omega)
    rcases hn : Model.TM.nextScalar.run t0 with _ | ⟨v, t1⟩ <;> rw [hn] at hst
    · simp only [OptionEAt, Layouts.OptionE.tagOffset, Layouts.OptionE.None.tag, BitVec.add_zero] at hst
      exact absurd hst.1 hc
    obtain ⟨⟨-, hv0, hv1⟩, hTm, hrk⟩ := hst
    simp only [Layouts.OptionE.Some.f0, Layouts.E.c0, Layouts.E.c1, BitVec.add_zero, BitVec.add_assoc,
      BitVec.reduceAdd] at hv0 hv1
    refine first_ok hp hL hal hhr (by omega) (by omega) hpre_14 hC
      (fun cap ptr R M h => loop hp hL hit hR (by omega) (by omega) hpre_14 hpre_5 hhe hC hfin _ t1 cap ptr [v] R M
        rfl h) _ _ ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, hv0, hv1, rfl, hB1,
        (kF 168 (by omega) (by omega) (by omega)).trans pro_T, hst1,
        (kF 152 (by omega) (by omega) (by omega)).trans pro_E, (kF 144 (by omega) (by omega) (by omega)).trans pro_R,
        hrk, TrM.of_at (like_step (like_refl t0) hn) hTm, ?_, by omega⟩
    rw [← ext_nil ((Model.TM.nextScalars (regs .x12).toNat).run t0),
      show (regs .x12).toNat = ((regs .x12).toNat - 1) + 1 by omega, ext_step hn, Nat.add_sub_cancel]
    rfl

end Rv64mc.Proof.Transcript.NextScalarsPE

/-- info: 'Rv64mc.Proof.Transcript.NextScalarsPE.okE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Transcript.NextScalarsPE.okE
