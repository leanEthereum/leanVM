/-
  Rv64mcFaithful.ProofF.RingSwitch2.A

  **Part A of `ring_switch`** (labels 0 to 22, `Defs.lean`'s map): the prologue saves thirteen registers (`pro`), the
  arguments move to their callee-saved registers, and `grind_check(13)` is called (label 22, `GrindCheckC`); to
  `GrindAt` at its return (label 23), or the contract's stop where `grind_check` panics (`grindFail 13`).

  ## Main definitions

  * `pro`

  ## Main results

  * `pro_frame`, `pro_slots`, `partA`
-/

import Rv64mcFaithful.ProofF.RingSwitch2.Parts

namespace Rv64mc.ProofF.RingSwitch2

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Shared Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared.Contracts
open Rv64mc.GenF.Verifier.RingSwitch.RingSwitch (Link tmpl)

/-- **The prologue's memory**: the entry's `ra`, `s0` to `s11` stored at `top - 8` down to `top - 104`. -/
def pro (X : Ctx) : MachineState :=
  ((((((((((((X.m.setMem (X.top + 18446744073709551608#64) (X.regs .x1)).setMem (X.top + 18446744073709551600#64)
    (X.regs .x8)).setMem (X.top + 18446744073709551592#64) (X.regs .x9)).setMem (X.top + 18446744073709551584#64)
    (X.regs .x18)).setMem (X.top + 18446744073709551576#64) (X.regs .x19)).setMem (X.top + 18446744073709551568#64)
    (X.regs .x20)).setMem (X.top + 18446744073709551560#64) (X.regs .x21)).setMem (X.top + 18446744073709551552#64)
    (X.regs .x22)).setMem (X.top + 18446744073709551544#64) (X.regs .x23)).setMem (X.top + 18446744073709551536#64)
    (X.regs .x24)).setMem (X.top + 18446744073709551528#64) (X.regs .x25)).setMem (X.top + 18446744073709551520#64)
    (X.regs .x26)).setMem (X.top + 18446744073709551512#64) (X.regs .x27)

/-- The stack below the entry's top. -/
abbrev Below (X : Ctx) (a : Word) : Prop := X.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < X.top.toNat

/-- **The prologue writes only the stack below the top**, its code map the entry's. -/
theorem pro_frame {X : Ctx} {need : Nat} (hX : X.Ok need) :
    FrameW (Below X) X.m (pro X) ∧ (pro X).code = X.m.code := by
  have hr := hX.room
  have ht := hX.win.top_le
  have hn := hX.need_ge
  simp only [GenF.Needs.Verifier.RingSwitch.RingSwitch] at hn
  refine ⟨?_, by simp only [pro, MachineState.code_setMem]⟩
  unfold pro
  rv_frameTH

/-- **The thirteen slots after the prologue**, read at `Fr`'s addresses. -/
theorem pro_slots (X : Ctx) :
    (pro X).getMem (X.at_ 0x288) = X.regs .x1 ∧ (pro X).getMem (X.at_ 0x280) = X.regs .x8 ∧
    (pro X).getMem (X.at_ 0x278) = X.regs .x9 ∧ (pro X).getMem (X.at_ 0x270) = X.regs .x18 ∧
    (pro X).getMem (X.at_ 0x268) = X.regs .x19 ∧ (pro X).getMem (X.at_ 0x260) = X.regs .x20 ∧
    (pro X).getMem (X.at_ 0x258) = X.regs .x21 ∧ (pro X).getMem (X.at_ 0x250) = X.regs .x22 ∧
    (pro X).getMem (X.at_ 0x248) = X.regs .x23 ∧ (pro X).getMem (X.at_ 0x240) = X.regs .x24 ∧
    (pro X).getMem (X.at_ 0x238) = X.regs .x25 ∧ (pro X).getMem (X.at_ 0x230) = X.regs .x26 ∧
    (pro X).getMem (X.at_ 0x228) = X.regs .x27 := by
  have e : ∀ c : Word, X.sp + c = X.top + (0xfffffffffffffd70#64 + c) := fun c => by
    simp only [Ctx.sp, BitVec.add_assoc]
  simp (disch := decide) only [Ctx.at_, e, pro, BitVec.reduceAdd,
    Proof.Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq, and_self]

set_option rv_sym.heap true in
/-- **Part A**: from the entry (`HoldsTH.pre` of `RingSwitchC`), to `GrindAt` at label 23 or the stop. -/
theorem partA {X : Ctx} {need : Nat} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop}
    {rest : List Frame} (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hX : X.Ok need)
    (hG : GrindCheckC X.env p L.grindCheck.idx GenF.Needs.Verifier.Transcript.Transcript.GrindCheck)
    (hpre : HoldsTH.pre X.env need (fun regs m => RingSwitchPre X.env X.t X.bs X.point X.s X.bp X.live X.bp X.τ
      regs m ∧ HeapPre X.env.alloc X.live X.bp X.τ m) (X.regs .x1) X.top X.regs X.m)
    (hstop : Stp X p Q) (hk : ∀ r M, GrindAt X r M → At X p i Q rest 46 r M) :
    At X p i Q rest 0 X.regs X.m := by
  obtain ⟨⟨⟨-, hsp⟩, -, hst, ⟨hP, hH⟩, -⟩, hW⟩ := hpre
  obtain ⟨h0, hA0, -, hhi0⟩ := hH
  have hin := live_in hA0 fun b hb => hb
  obtain ⟨-, -, -, ⟨-, ⟨hT0, hd, hrq, hbsA⟩, hot, -⟩, hV0, -, -, -, -, -, -, -, -, -, hE0⟩ := id hP
  have hn := hX.need_ge
  have hroom := hX.room
  have hal := hX.align
  simp only [GenF.Needs.Verifier.RingSwitch.RingSwitch] at hn
  have htl := hW.top_le
  have hsl := hW.stackLimit_ge
  have hspn : (X.top + 0xfffffffffffffd70#64).toNat = X.top.toNat - 0x290 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  obtain ⟨hFp, hcp⟩ := pro_frame hX
  have hTp := Tr.keep hX hP hsp hin ⟨hT0, rfl⟩ hFp fun a h => StepW.stack h.1 h.2
  have hR := hsp
  unfold At
  rv_introT hR
  rv_symTH hp stop [46] with [hL] using [hG X.t X.bs]
  · exact hTp.1
  · show ReadOk X.env _ (proofAddr (pro X) (X.regs .x14)) GenF.Layouts.Proof.byteSize
    rw [hTp.2]
    rw [hsp] at hrq
    exact hrq.of_sp_le (by omega)
  · intro fr st r' m' ⟨h2, hg⟩
    refine hstop fr st r' m' ⟨h2, .inr ?_⟩
    simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at hg
    rwa [show (13#64 : Word).toNat = 13 from rfl] at hg
  · have aT := away_dst hX hsp (by decide) hd hot hT0.aligned
    simp only [GenF.Layouts.Transcript.byteSize] at aT
    have aT1 := aT.1
    have hF1 : FrameW (fun a => Below X a ∨ ((X.regs .x14).toNat ≤ a.toNat ∧
        a.toNat < (X.regs .x14).toNat + GenF.Layouts.Transcript.byteSize)) X.m m1 :=
      FrameW.trans (hFp.mono fun a h => .inl h) hret1_14 fun a h => by
        rcases h with ⟨h1, h2⟩ | h
        · exact .inl ⟨h1, by omega⟩
        · exact .inr h
    have hsl1 : ∀ o, o < 0x290 → 0x228 ≤ o → m1.getMem (X.at_ o) = (pro X).getMem (X.at_ o) := fun o h1 h2 =>
      hret1_14 _ fun hw => by
        have e : (X.at_ o).toNat = X.top.toNat - 0x290 + o := by
          simp only [Ctx.at_, Ctx.sp]
          rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
        simp only [GenF.Layouts.Transcript.byteSize] at hw
        rcases hw with ⟨-, h⟩ | ⟨h, h'⟩ <;> omega
    obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13⟩ := pro_slots X
    have h13 : (13#64 : Word).toNat = 13 := rfl
    rw [h13] at hret1_16
    refine hk _ _ ⟨⟨hP, hsp, rfl, (hsl1 _ (by decide) (by decide)).trans s1,
      (hsl1 _ (by decide) (by decide)).trans s2,
      (hsl1 _ (by decide) (by decide)).trans s3, (hsl1 _ (by decide) (by decide)).trans s4,
      (hsl1 _ (by decide) (by decide)).trans s5, (hsl1 _ (by decide) (by decide)).trans s6,
      (hsl1 _ (by decide) (by decide)).trans s7, (hsl1 _ (by decide) (by decide)).trans s8,
      (hsl1 _ (by decide) (by decide)).trans s9, (hsl1 _ (by decide) (by decide)).trans s10,
      (hsl1 _ (by decide) (by decide)).trans s11, (hsl1 _ (by decide) (by decide)).trans s12,
      (hsl1 _ (by decide) (by decide)).trans s13, hF1.mono fun a h => ?_, hret1_15, hret1_17.trans hcp⟩,
      Inp.keep hX hP hsp hin ⟨hV0, hE0⟩ hF1 fun a h => h.imp (fun h => StepW.stack h.1 h.2) id,
      ⟨rfl, rfl, rfl, rfl, rfl⟩, Hp.keep hX ⟨h0, hA0, by omega⟩ (fun b hb => hb) hot hF1 fun a h => h, ?_⟩
    · rcases h with ⟨h1, h2⟩ | h
      · exact HeapW.stack h1 (by rw [hsp]; exact h2)
      · exact HeapW.out (.inr h)
    · rcases hgg : (Model.TM.grindCheck 13).run X.t with _ | ⟨⟨⟩, t1⟩ <;> rw [hgg] at hret1_16
      · exact ⟨GrindCheckC.err_ne_ok hret1_16.1, GrindCheckC.err_lt hret1_16.1, hret1_16.2⟩
      · exact ⟨hret1_16.1, hret1_16.2.1, hret1_16.2.2.trans hTp.2⟩

/-- info: 'Rv64mc.ProofF.RingSwitch2.partA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms partA

end Rv64mc.ProofF.RingSwitch2
