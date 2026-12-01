/-
  Rv64mc.Proof.Whir.ReadOodP

  `read_ood` against its partial contract (`Spec.Whir.Transcript.readOodSpec`), over the partial contracts of
  `grind_check`, `samples` and `next_scalar`. The entry (here) calls `grind_check` with the transcript through the
  prologue's stores (`TranscriptAt.stack`); on its error the Model fails (`gc_err`) and the error goes into the slot
  (`ReadOodP.Defs.err_ok`); on `Ok` the Model's transcript is `grind_check`'s (`gc_ok`), `samples` leaves the point
  a fresh vector at `sp` (the Model's `samples` always succeeds, `Model.samples_some`), and the rest is
  `ReadOodP.Tail.tail_ok`. The callees' contracts are taken at the Model's states after each step (`st1`, `st2`).

  ## Main results

  * `ok`
-/

import Rv64mc.Proof.Whir.ReadOodP.Tail

namespace Rv64mc.Proof.Whir.ReadOodP

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Transcript Rv64mc.Spec.Whir.Transcript
open Rv64mc.Proof.Transcript
open Rv64mc.Gen.Verifier.ReadOod (Link tmpl)

variable {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link}

set_option hygiene false in
/-- The frame's words `top - 8 k`, as numbers. -/
local macro "tops" : tactic => `(tactic| (
  have e8 : (top + 18446744073709551608#64).toNat + 8 = top.toNat := tsub 8 (by decide) (by omega) (by decide)
  have e16 : (top + 18446744073709551600#64).toNat + 16 = top.toNat := tsub 16 (by decide) (by omega) (by decide)
  have e24 : (top + 18446744073709551592#64).toNat + 24 = top.toNat := tsub 24 (by decide) (by omega) (by decide)
  have e32 : (top + 18446744073709551584#64).toNat + 32 = top.toNat := tsub 32 (by decide) (by omega) (by decide)
  have e56 : (top + 18446744073709551560#64).toNat + 56 = top.toNat := tsub 56 (by decide) (by omega) (by decide)
  have e80 : (top + 18446744073709551536#64).toNat + 80 = top.toNat := tsub 80 (by decide) (by omega) (by decide)))

set_option rv_sym.heap true in
/-- **`read_ood` keeps its contract**, with its 80-byte frame and its callees' stack. -/
theorem ok (hp : p[i]? = some (tmpl L)) (hL : L.WF p) {need needG needS needN : Nat} (hnG : 80 + needG ≤ need)
    (hnS : 80 + needS ≤ need) (hnN : 80 + needN ≤ need) (hgc : GrindCheck.spec env p L.grindCheck.idx needG)
    (hsa : Samples.spec env p L.samples.idx needS) (hns : NextScalar.spec env p L.nextScalar.idx needN) :
    readOodSpec env p i need := by
  intro t
  rv_auto hp stop [2] with [hL]
  have hlay := env.layout
  have hS : top.toNat ≤ (regs .x10).toNat := by rw [← hpre_2]; exact hpre_9
  have hSn : (regs .x10).toNat + 40 < 2 ^ 64 := by simpa using hpre_10
  have hT : top.toNat ≤ (regs .x11).toNat := by rw [← hpre_2]; exact hpre_7
  have hTl : (regs .x11).toNat + 360 < 2 ^ 64 := by simpa using hpre_8
  have hST : Apart (regs .x10) 40 (regs .x11) 360 := by simpa [Apart] using hpre_12
  have hSP : Apart (regs .x10) 40 (m.getMem (regs .x11 + 328#64)) 48 := by simpa [Apart, proofAddr] using hpre_13
  have hq : env.Live m (m.getMem (regs .x11 + 328#64)) 48 ∨ top.toNat ≤ (m.getMem (regs .x11 + 328#64)).toNat := by
    simpa [proofAddr, hpre_2] using hpre_11
  have herr := fun hM => err_ok (L := L) hp hk hpre_3 (by omega) hS hSn hM
  have htail := fun t2 xs hrun => tail_ok (t := t) (t2 := t2) (xs := xs) hp hL hnN hns hk hpre_3 hpre_14 hpre_5 hS hSn
    hT hTl hST hSP hq hrun
  rv_sym hp stop [28, 46] with [hL, (by omega : env.stackLimit.toNat + 80 ≤ top.toNat)]
    using [hgc t, hsa (st1 t)]
  all_goals
    have hS80 : env.stackLimit.toNat + 80 ≤ top.toNat := by omega
    have hst : ∀ c : Word, Tactic.slotOk 80 c = true → (top + c).toNat < top.toNat := fun c hc => Tactic.slot_lt hS80 hc
    have hlo : ∀ c : Word, Tactic.slotOk 80 c = true → env.stackLimit.toNat ≤ (top + c).toNat :=
      fun c hc => Tactic.slot_ge hS80 hc
    tops
  -- `grind_check`'s precondition: the transcript through the prologue's stores
  · rw [hpre_2] at hpre_7 hpre_11
    refine hpre_6.stack hpre_8 hpre_7 hpre_11 hpre_5 fun b hb => ?_
    rcases hb with hb | hb
    · simp (disch := exact Nat.lt_of_lt_of_le hb (hlo _ rfl)) only [getMem_setMem_gt]
    · simp (disch := exact Nat.lt_of_lt_of_le (hst _ rfl) hb) only [getMem_setMem_lt]
  -- after `grind_check`: what it kept
  all_goals
    have hk1 : ∀ a : Word, top.toNat ≤ a.toNat + 80 → a.toNat < top.toNat →
        m1.getMem a = MachineState.getMem (((((MachineState.setMem m (top + 18446744073709551608#64) ret).setMem
          (top + 18446744073709551600#64) (regs .x8)).setMem (top + 18446744073709551592#64) (regs .x9)).setMem
          (top + 18446744073709551584#64) (regs .x18))) a := fun a h1 h2 =>
      keep_gc hret1_14 (by omega) (by omega) (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])
        (Or.inl (by omega)) hTl
    have hF1 : env.Frame top (TOut Layouts.ResultVecEE.byteSize regs m) m m1 := by
      refine Env.Frame.trans (Tactic.frame_slot (Tactic.frame_slot (Tactic.frame_slot (Tactic.frame_slot
        (Env.Frame.refl hpre_5) (hlo _ rfl) (hst _ rfl)) (hlo _ rfl) (hst _ rfl)) (hlo _ rfl) (hst _ rfl)) (hlo _ rfl)
        (hst _ rfl)) hret1_14 (by omega) fun b hb => ?_
      simp only [GrindCheck.Out, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at hb
      rcases hb with hb | hb
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hb))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hb))))
    have hs1 : ∀ c : Word, Tactic.slotOk 32 c = true → m1.getMem (top + c) = MachineState.getMem
        (((((MachineState.setMem m (top + 18446744073709551608#64) ret).setMem
          (top + 18446744073709551600#64) (regs .x8)).setMem (top + 18446744073709551592#64) (regs .x9)).setMem
          (top + 18446744073709551584#64) (regs .x18))) (top + c) := fun c hc =>
      hk1 _ (by have := slot_ge_sub (k := 32) hS80 (by decide) hc; omega)
        (Tactic.slot_lt (by omega : env.stackLimit.toNat + 32 ≤ top.toNat) hc)
    have hq1 : m1.getMem (regs .x11 + 328#64) = MachineState.getMem m (regs .x11 + 328#64) := by
      have h328 : (regs .x11 + 328#64).toNat = (regs .x11).toNat + 328 := toNat_add_ofNat (by omega)
      rw [keep_gc (a := regs .x11 + 328#64) hret1_14 (by omega) (by omega)
        (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]) (Or.inr ⟨by omega, by omega⟩) hTl]
      simp (disch := exact Nat.lt_of_lt_of_le (hst _ rfl) (by omega)) only [getMem_setMem_lt]
    have hn1 : (env.next m).toNat ≤ (env.next m1).toNat := hF1.1
  -- `samples`' precondition
  · obtain ⟨t1, hg, hT1⟩ := gc_ok hret1_16 hc
    rw [st1_eq hg]; exact hT1
  · unfold proofAddr; simp only [Layouts.Transcript.proof, Layouts.Proof.byteSize]; rw [hq1]
    rcases hq with hl | hl
    · left; unfold Env.Live at hl ⊢; omega
    · right; omega
  · unfold Apart at hSP ⊢; unfold proofAddr
    simp only [Layouts.Transcript.proof, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, Layouts.Vec.byteSize,
      Layouts.Proof.byteSize]
    rw [hq1]
    rcases hq with hl | hl
    · unfold Env.Live at hl; omega
    · omega
  -- after `samples`: on to `next_scalar`'s call
  · obtain ⟨t1, hg, -⟩ := gc_ok hret1_16 hc
    obtain ⟨xs, t2, hs, -⟩ := Model.samples_some (regs .x12).toNat (st1 t)
    obtain ⟨hV, hT2⟩ := hret2_16 xs t2 hs
    rw [st1_eq hg] at hs
    have hk2 : ∀ a : Word, top.toNat ≤ a.toNat + 56 → a.toNat < top.toNat → m2.getMem a = m1.getMem a :=
      fun a h1 h2 => keep_ns hret2_14 (by omega) (by omega)
        (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, Layouts.Vec.byteSize]; omega)
        (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]) (Or.inl (by omega)) hTl
    have hq2 : m2.getMem (regs .x11 + 328#64) = m.getMem (regs .x11 + 328#64) := by
      have h328 : (regs .x11 + 328#64).toNat = (regs .x11).toNat + 328 := toNat_add_ofNat (by omega)
      rw [keep_ns (a := regs .x11 + 328#64) hret2_14 (by omega) (by omega)
        (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, Layouts.Vec.byteSize]; omega)
        (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]) (Or.inr ⟨by omega, by omega⟩) hTl, hq1]
    have hs2 : ∀ c : Word, Tactic.slotOk 32 c = true → m2.getMem (top + c) = m1.getMem (top + c) := fun c hc =>
      hk2 _ (by have := slot_ge_sub (k := 32) hS80 (by decide) hc; omega)
        (Tactic.slot_lt (by omega : env.stackLimit.toNat + 32 ≤ top.toNat) hc)
    have hF2 : env.Frame top (TOut Layouts.ResultVecEE.byteSize regs m) m m2 := by
      refine Env.Frame.trans hF1 hret2_14 (by omega) fun b hb => ?_
      simp only [NextScalar.Out, InRange, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte,
        Layouts.Vec.byteSize] at hb
      rcases hb with hb | hb | hb
      · exact Or.inl ⟨by omega, by omega⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hb))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hb))))
    refine htail t2 xs (run_some hg hs) _ _ ⟨⟨by rv_close, by rv_close, by rv_close, by rv_close, by rv_close,
      by rv_close, by rv_close, by rv_close, by rv_close, by rv_close, by rv_close, by rv_close⟩,
      ⟨hF2, hret2_15, ?_, ?_, ?_, ?_⟩, hT2, hq2, freshVecE_mono hn1 hV⟩
    all_goals
      rw [hs2 _ rfl, hs1 _ rfl]
      simp (disch := decide) only [getMem_setMem_off, MachineState.getMem_setMem_eq]
  -- `grind_check`'s error
  · refine herr (run_none_gc (gc_err hret1_16 hc)) _ _ ⟨⟨by rv_close, by rv_close, by rv_close, by rv_close,
      by rv_close, by rv_close, by rv_close, by rv_close, by rv_close, by rv_close, by rv_close, by rv_close⟩,
      ⟨hF1, hret1_15, ?_, ?_, ?_, ?_⟩, by rv_close⟩
    all_goals
      rw [hs1 _ rfl]
      simp (disch := decide) only [getMem_setMem_off, MachineState.getMem_setMem_eq]

end Rv64mc.Proof.Whir.ReadOodP

/-- info: 'Rv64mc.Proof.Whir.ReadOodP.ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Whir.ReadOodP.ok
