/-
  Rv64mc.Proof.Transcript.NextScalarsP

  `Transcript::next_scalars` (`(0..count).map(|_| self.next_scalar()).collect()`) against its partial contract
  (`Spec.Transcript.NextScalars.spec`), windows-free, over the partial contracts of the iterator
  (`ScalarsIter.spec`), `alloc`, `Vec<E>::reserve` (`ReserveSpecA`, the grown block 8-aligned) and `handle_error`.
  The entry stores `Ok`'s niche into the residual and builds the shunt; the iterator's first call returns `None`
  (to the exit, `fin_ok`, with an empty vector) or `Some v`, which goes into a block of four `alloc` returns, the
  shunt copied, and on to the loop (`loop`) with `[v]`.

  ## Main results

  * `ok`
-/

import Rv64mc.Proof.Transcript.NextScalarsP.First
import Rv64mc.Spec.Runtime.Alloc
import Rv64mc.Spec.Runtime.Panic

namespace Rv64mc.Proof.Transcript.NextScalarsP

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Transcript Rv64mc.Spec.Transcript.NextScalars
open Rv64mc.Spec.Runtime Rv64mc.Proof.Transcript
open Rv64mc.Gen.Verifier.Transcript.Transcript.NextScalars (Link tmpl)

variable {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link}

/-- The memory after the prologue's stores: the saved registers, the residual `Ok`'s niche, the shunt (the
    transcript, the start `0`, the end, the residual's address). -/
def pro (m : MachineState) (top ret : Word) (regs : Reg → Word) : MachineState :=
  (((((((((((m.setMem (top + 18446744073709551608#64) ret).setMem (top + 18446744073709551600#64)
    (regs .x8)).setMem (top + 18446744073709551592#64) (regs .x9)).setMem (top + 18446744073709551584#64)
    (regs .x18)).setMem (top + 18446744073709551576#64) (regs .x19)).setMem (top + 18446744073709551568#64)
    (regs .x20)).setMem (top + 18446744073709551560#64) (regs .x21)).setMem (top + 18446744073709551432#64)
    18446744073709551615#64).setMem (top + 18446744073709551448#64) (regs .x11)).setMem
    (top + 18446744073709551456#64) 0#64).setMem (top + 18446744073709551464#64) (regs .x12)).setMem
    (top + 18446744073709551472#64) (top + 18446744073709551432#64)

/-- The prologue keeps every word outside its frame. -/
theorem pro_keep {m : MachineState} {top ret b : Word} {regs : Reg → Word} (ht : 192 ≤ top.toNat)
    (hb : b.toNat < top.toNat - 192 ∨ top.toNat ≤ b.toNat) : (pro m top ret regs).getMem b = m.getMem b := by
  have e : ∀ w : Word, 2 ^ 64 - 192 ≤ w.toNat → b ≠ top + w := fun w hw =>
    Tactic.ne_of_toNat (by rw [BitVec.toNat_add]; have := w.isLt; omega)
  unfold pro
  rw [MachineState.getMem_setMem_ne (e 18446744073709551472#64 (by decide)),
    MachineState.getMem_setMem_ne (e 18446744073709551464#64 (by decide)),
    MachineState.getMem_setMem_ne (e 18446744073709551456#64 (by decide)),
    MachineState.getMem_setMem_ne (e 18446744073709551448#64 (by decide)),
    MachineState.getMem_setMem_ne (e 18446744073709551432#64 (by decide)),
    MachineState.getMem_setMem_ne (e 18446744073709551560#64 (by decide)),
    MachineState.getMem_setMem_ne (e 18446744073709551568#64 (by decide)),
    MachineState.getMem_setMem_ne (e 18446744073709551576#64 (by decide)),
    MachineState.getMem_setMem_ne (e 18446744073709551584#64 (by decide)),
    MachineState.getMem_setMem_ne (e 18446744073709551592#64 (by decide)),
    MachineState.getMem_setMem_ne (e 18446744073709551600#64 (by decide)),
    MachineState.getMem_setMem_ne (e 18446744073709551608#64 (by decide))]

theorem pro_T {m : MachineState} {top ret : Word} {regs : Reg → Word} :
    (pro m top ret regs).getMem (top + 18446744073709551448#64) = regs .x11 := by
  unfold pro
  simp (disch := decide) only [getMem_setMem_off, MachineState.getMem_setMem_eq]

theorem pro_R {m : MachineState} {top ret : Word} {regs : Reg → Word} :
    (pro m top ret regs).getMem (top + 18446744073709551472#64) = top + 18446744073709551432#64 := by
  unfold pro
  rw [MachineState.getMem_setMem_eq]

theorem pro_S {m : MachineState} {top ret : Word} {regs : Reg → Word} :
    (pro m top ret regs).getMem (top + 18446744073709551456#64) = 0#64 := by
  unfold pro
  simp (disch := decide) only [getMem_setMem_off, MachineState.getMem_setMem_eq]

theorem pro_E {m : MachineState} {top ret : Word} {regs : Reg → Word} :
    (pro m top ret regs).getMem (top + 18446744073709551464#64) = regs .x12 := by
  unfold pro
  simp (disch := decide) only [getMem_setMem_off, MachineState.getMem_setMem_eq]

theorem pro_res {m : MachineState} {top ret : Word} {regs : Reg → Word} :
    (pro m top ret regs).getMem (top + 18446744073709551432#64) = 18446744073709551615#64 := by
  unfold pro
  simp (disch := decide) only [getMem_setMem_off, MachineState.getMem_setMem_eq]

/-- The saved registers' slots after the prologue. -/
theorem pro_saved {m : MachineState} {top ret : Word} {regs : Reg → Word} :
    (pro m top ret regs).getMem (top + 18446744073709551608#64) = ret ∧
      (pro m top ret regs).getMem (top + 18446744073709551600#64) = regs .x8 ∧
      (pro m top ret regs).getMem (top + 18446744073709551592#64) = regs .x9 ∧
      (pro m top ret regs).getMem (top + 18446744073709551584#64) = regs .x18 ∧
      (pro m top ret regs).getMem (top + 18446744073709551576#64) = regs .x19 ∧
      (pro m top ret regs).getMem (top + 18446744073709551568#64) = regs .x20 ∧
      (pro m top ret regs).getMem (top + 18446744073709551560#64) = regs .x21 := by
  unfold pro
  simp (disch := decide) only [getMem_setMem_off, MachineState.getMem_setMem_eq]
  exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

/-- The prologue's frame: stores into the function's own frame only. -/
theorem pro_frame {env : Env} {m : MachineState} {top ret : Word} {regs : Reg → Word} {out : Word → Prop}
    (hlim : env.stackLimit.toNat + 192 ≤ top.toNat) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat) :
    env.Frame top out m (pro m top ret regs) := by
  have hlay := env.layout
  have hn : env.next (pro m top ret regs) = env.next m := pro_keep (by omega) (Or.inl (by omega))
  refine ⟨by rw [hn], by rw [hn]; exact hnx, fun a ha => pro_keep (by omega) ?_⟩
  by_contra h
  exact ha (Or.inl ⟨by omega, by omega⟩)

set_option rv_sym.heap true in
/-- **`next_scalars` keeps its contract**, with its 192-byte frame and its callees' stacks. -/
theorem ok (hp : p[i]? = some (tmpl L)) (hL : L.WF p) {need needI needA needR needH : Nat}
    (hnI : 192 + needI ≤ need) (hnA : 192 + needA ≤ need) (hnR : 192 + needR ≤ need) (hnH : 192 + needH ≤ need)
    (hhe : env.heapEnd.toNat < 2 ^ 63) (hit : ScalarsIter.spec env p L.next.idx needI)
    (hal : AllocSpec env p L.alloc.idx needA) (hR : ReserveSpecA env 8 16 p L.reserve.idx needR)
    (hhr : NoReturn env p L.handleError.idx needH) : spec env p i need := by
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
    have hfin := fin_ok (L := L) hp (Q := Q) (G := G) (n := n) (rest := rest) hk hpre_3 (by omega) hpre_5 hC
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

end Rv64mc.Proof.Transcript.NextScalarsP

/-- info: 'Rv64mc.Proof.Transcript.NextScalarsP.ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Transcript.NextScalarsP.ok
