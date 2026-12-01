/-
  Rv64mc.Proof.Bus.BusBalW.Head.GkCalls

  The calls of `verify_bus_balance`'s head from the depth's check to the GKR's return (instructions 52 to 100) with
  their functional contracts, sealed over `BusBalT`'s total seals (`Tr`): each sealed precondition is `BusBalT`'s with
  the transcript at a named state, each sealed postcondition `BusBalT`'s with the mirror's outcome.

  * `bus_grinding_bits` (`gbG`): the bit count, the memory `TrK`-kept.
  * `grind_check` (`gcG`, total and partial contracts combined): a match on the mirror's `grindCheck`.
  * `samples` (`saG`): the weights a fresh vector, the transcript after them.
  * `Sponge::sample` (`smpG`): the challenge's limbs, the transcript's sponge sampled.
  * `verify_gkr_grand_products` (`gkG`, over `GkrL`): the spec's `VerifyGkr.Post` and `LivePt`.

  `hk_of` reads `BusBalT`'s posts (`BaseM` on both sides and `HKeep`) as the heap below `NEXT` kept; `psB` is the
  transcript's proof safe from the frame.

  ## Main definitions

  * `GbPostG`, `GcPreG`, `GcPostG`, `SaPreG`, `SaPostG`, `SmpPreG`, `SmpPostG`, `GkPreG`, `GkPostG`

  ## Main results

  * `hk_of`, `psB`, `gbG`, `gcG`, `saG`, `smpG`, `gkG`
-/

import Rv64mc.Proof.Bus.BusBalW.Head.BlG
import Rv64mc.Proof.Bus.BusBalW.Head.GkrL

namespace Rv64mc.Proof.Bus.BusBalW.Head

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Bus.BusBalT (BaseM Ctx GbPre GcPre TrPost SlPre SaPost GkPre GkPost FSlot frs keep_low tr_post
  tr_slot_post ns_out')
open Rv64mc.Proof.Bus.GkrT (HKeep)
open Rv64mc.Proof.Transcript.TranscriptReprT (OwnedT)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| ((repeat rw [BitVec.toNat_add, BitVec.toNat_ofNat]); omega))

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m : MachineState}

/-- **The heap below `NEXT` kept** across a call with `BaseM` on both sides and `HKeep`. -/
theorem hk_of {X Y : MachineState} (hC : Ctx env top regs m) (hlim : env.stackLimit.toNat ≤ top.toNat)
    (hX : BaseM env ret top regs m X) (hY : BaseM env ret top regs m Y) (hK : HKeep env m X Y) :
    ∀ b : Word, b.toNat < (env.next X).toNat → Y.getMem b = X.getMem b := fun b hb => by
  by_cases h : b.toNat < (env.next m).toNat
  · rw [keep_low hC hlim hY h, keep_low hC hlim hX h]
  · exact hK b (by omega) hb

/-- **The transcript's proof safe from a frame** at `sp`, at most `top`. -/
theorem psB {X : MachineState} (hq : ProofSafe env m top (regs .x12)) (hB : BaseM env ret top regs m X) {sp : Word}
    (hsp : sp.toNat ≤ top.toNat) : ProofSafe env X sp (regs .x12) := by
  have hpa : proofAddr X (regs .x12) = proofAddr m (regs .x12) := hB.2.2.2
  unfold ProofSafe at hq ⊢
  rw [hpa]
  have := hB.1.1.1
  rcases hq with hq | hq
  · exact .inl (by unfold Env.Live at hq ⊢; omega)
  · exact .inr (by omega)

/-! ### `bus_grinding_bits` -/

/-- After `bus_grinding_bits`, sealed: `TrPost`, the bit count, `TrK`. -/
@[irreducible] def GbPostG (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (r : Reg → Word)
    (M' : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  TrPost env ret top regs m r M' r' m' ∧ r' .x10 = BitVec.ofNat 64 (Model.busGrindingBitsRust (r .x10).toNat) ∧
    TrK env top M' m'

theorem gbG {p : Lprog (Op Reg) Reg} {j needG : Nat} (hgb : BusGrindingBitsT.specT env p j needG)
    (hO : OwnedT env m top (regs .x12)) (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) :
    HoldsT env p j needG (GbPre env ret top regs m) (GbPostG env ret top regs m) := by
  refine Isa.TContract.mono hgb (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold GbPre at hcp
    exact hcp.2.1
  · have hcp := hpre.1.2.2.2.2.1
    unfold GbPre at hcp
    obtain ⟨e2, -, hB⟩ := hcp
    have e2' : top' = top + 18446744073709550464#64 := hpre.1.1.2.symm.trans e2
    subst e2'
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    have hk' : ∀ a : Word, top + 18446744073709550464#64 ≤ a → m'.getMem a = M'.getMem a := fun a ha =>
      hf.getMem_above (by have := hB.1.1.2.1; have := env.layout; tn) (BitVec.le_def.1 ha) id
    unfold GbPostG TrPost
    exact ⟨⟨(BusBalT.base_none hO hB hlim hf hc hst hk').1, BusBalT.fkeep_of hO hB hlim hf (fun a h => h.elim),
      BusBalT.hkeep_of hO hB hlim hf fun a h => h.elim⟩, hP, trK_frame hf (by tn) (by tn) hB.1.1.2.1
      fun b hb => hb.elim⟩

/-! ### `grind_check` -/

/-- `grind_check`'s arguments, sealed: `GcPre`, the transcript at `tj`, the bits below `2^32`. -/
@[irreducible] def GcPreG (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (tj : Model.TState)
    (r : Reg → Word) (M' : MachineState) : Prop :=
  GcPre env ret top regs m r M' ∧ TranscriptAt env M' (regs .x12) tj ∧ (r .x11).toNat < 2 ^ 32

/-- After `grind_check`, sealed: `TrPost`, and the mirror's outcome. -/
@[irreducible] def GcPostG (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (tj : Model.TState)
    (r : Reg → Word) (M' : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  TrPost env ret top regs m r M' r' m' ∧
    match (Model.TM.grindCheck (r .x11).toNat).run tj with
    | some ((), t') => r' .x10 = BitVec.ofNat 64 Layouts.ResultUnit.Ok.tag ∧ TranscriptAt env m' (regs .x12) t'
    | none => r' .x10 ≠ BitVec.ofNat 64 Layouts.ResultUnit.Ok.tag

theorem gcG {p : Lprog (Op Reg) Reg} {j needG : Nat} (hgc : Transcript.GrindCheckT.specT env p j needG)
    (hgcP : GrindCheck.spec env p j needG) (hC : Ctx env top regs m) (hq : ProofSafe env m top (regs .x12))
    (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) (tj : Model.TState) :
    HoldsT env p j needG (GcPreG env ret top regs m tj) (GcPostG env ret top regs m tj) GrindCheck.Out
      (Stop := AbortStop) := by
  have hx := hC.lts (by omega)
  have hxT := hC.hT
  have hsp : (top + 18446744073709550464#64).toNat = top.toNat - 1152 := by tn
  refine Isa.TContract.mono ((BusBalT.gc_sealed (ret := ret) hgc hC.tO hlim).of_holds (hgcP tj))
    (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ => ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩)
    (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP1, hP2⟩, hc⟩ => ⟨⟨ha, hf, hst, ?_⟩, hc⟩)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold GcPreG at hcp
    obtain ⟨hg, hT, h11⟩ := hcp
    refine ⟨hg, ?_⟩
    unfold GcPre at hg
    obtain ⟨e2, e10, hB⟩ := hg
    unfold GrindCheck.Pre InFrame
    rw [e2, e10]
    exact ⟨hT, ⟨by rw [hsp]; omega, by simp only [Layouts.Transcript.byteSize]; omega⟩, psB hq hB (by rw [hsp]; omega),
      h11⟩
  · have hcp := hpre.1.2.2.2.2.1
    unfold GcPreG at hcp
    obtain ⟨hg, -, -⟩ := hcp
    unfold GcPre at hg
    unfold GrindCheck.Post at hP2
    rw [hg.2.1] at hP2
    unfold GcPostG
    exact ⟨hP1, hP2⟩

/-! ### `samples` -/

/-- `samples`' arguments, sealed: `SlPre`, the transcript at `tj`. -/
@[irreducible] def SaPreG (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (tj : Model.TState)
    (r : Reg → Word) (M' : MachineState) : Prop :=
  SlPre env ret top regs m r M' ∧ TranscriptAt env M' (regs .x12) tj

/-- After `samples`, sealed: `SaPost`, and the weights a fresh vector, the transcript after them. -/
@[irreducible] def SaPostG (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (tj : Model.TState)
    (r : Reg → Word) (M' : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  SaPost env ret top regs m r M' r' m' ∧ ∀ xs t', (Model.TM.samples (r .x12).toNat).run tj = some (xs, t') →
    Spec.Multilinear.FreshVecE env M' m' (r .x10) xs ∧ TranscriptAt env m' (regs .x12) t'

theorem saG {p : Lprog (Op Reg) Reg} {j needS : Nat} (hsa : Transcript.SamplesT.specT env p j needS)
    (hsaP : Samples.spec env p j needS) (hC : Ctx env top regs m) (hq : ProofSafe env m top (regs .x12))
    (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000) (tj : Model.TState) :
    HoldsT env p j needS (SaPreG env ret top regs m tj) (SaPostG env ret top regs m tj)
      (NextScalar.Out Layouts.Vec.byteSize) (Stop := AbortStop) := by
  have hx := hC.lts (by omega)
  have hxT := hC.hT
  have hsp : (top + 18446744073709550464#64).toNat = top.toNat - 1152 := by tn
  refine Isa.TContract.mono ((BusBalT.sa_sealed (ret := ret) hsa hC.tO hlim htop).of_holds (hsaP tj))
    (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ => ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩)
    (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP1, hP2⟩, hc⟩ => ⟨⟨ha, hf, hst, ?_⟩, hc⟩)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold SaPreG at hcp
    obtain ⟨hs, hT⟩ := hcp
    refine ⟨hs, ?_⟩
    unfold SlPre at hs
    obtain ⟨e2, ⟨l1, l2, -⟩, e11, hB⟩ := hs
    obtain ⟨-, -, hap1, hap2⟩ := frs hC.tO hB hlim htop (a := r .x10) (n := 24) l1 (by omega)
    unfold Samples.Pre NextScalar.SlotArgs InFrame
    rw [e2, e11]
    exact ⟨hT, ⟨by rw [hsp]; omega, by simp only [Layouts.Transcript.byteSize]; omega⟩,
      ⟨by rw [hsp]; omega, by simp only [Layouts.Vec.byteSize]; omega⟩, psB hq hB (by rw [hsp]; omega), hap1, hap2⟩
  · have hcp := hpre.1.2.2.2.2.1
    unfold SaPreG at hcp
    obtain ⟨hs, -⟩ := hcp
    unfold SlPre at hs
    unfold Samples.Post at hP2
    rw [hs.2.2.1] at hP2
    unfold SaPostG
    exact ⟨hP1, hP2⟩

/-! ### `Sponge::sample` -/

/-- `sample`'s arguments, sealed: `GcPre`, the transcript at `tj`. -/
@[irreducible] def SmpPreG (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (tj : Model.TState)
    (r : Reg → Word) (M' : MachineState) : Prop :=
  GcPre env ret top regs m r M' ∧ TranscriptAt env M' (regs .x12) tj

/-- After `sample`, sealed: `TrPost`, the sample's limbs, the transcript's sponge sampled. -/
@[irreducible] def SmpPostG (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (tj : Model.TState)
    (r : Reg → Word) (M' : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  TrPost env ret top regs m r M' r' m' ∧ r' .x10 = (Model.limbs tj.sponge.sample.1).1 ∧
    r' .x11 = (Model.limbs tj.sponge.sample.1).2 ∧
    TranscriptAt env m' (regs .x12) { tj with sponge := tj.sponge.sample.2 }

theorem smpG {p : Lprog (Op Reg) Reg} {j needS : Nat} (hsa : Transcript.SampleT.specT env p j needS)
    (hsaP : Sample.spec env p j needS) (hC : Ctx env top regs m) (hq : ProofSafe env m top (regs .x12))
    (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) (tj : Model.TState) :
    HoldsT env p j needS (SmpPreG env ret top regs m tj) (SmpPostG env ret top regs m tj) Sample.Out
      (Stop := AbortStop) := by
  have hx := hC.lts (by omega)
  have hxT := hC.hT
  have hlay := env.layout
  have hsp : (top + 18446744073709550464#64).toNat = top.toNat - 1152 := by tn
  refine Isa.TContract.mono ((BusBalT.smp_sealed (ret := ret) hsa hC.tO hlim).of_holds (hsaP tj.sponge))
    (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ => ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩)
    (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP1, hP2⟩, hc⟩ => ?_) (fun _ _ _ _ _ _ _ h => h)
  · unfold SmpPreG at hcp
    obtain ⟨hg, hT⟩ := hcp
    refine ⟨hg, ?_⟩
    unfold GcPre at hg
    obtain ⟨e2, e10, hB⟩ := hg
    unfold Sample.Pre InFrame
    rw [e2, e10]
    have hs := hT.sponge
    simp only [Layouts.Transcript.sponge, BitVec.add_zero] at hs
    exact ⟨hs, by rw [hsp]; omega, by simp only [Layouts.Sponge.byteSize]; omega⟩
  · have hcp := hpre.1.2.2.2.2.1
    unfold SmpPreG at hcp
    obtain ⟨hg, hT⟩ := hcp
    have hg' := hg
    unfold GcPre at hg'
    obtain ⟨e2, e10, hB⟩ := hg'
    have e2' : top' = top + 18446744073709550464#64 := hpre.1.1.2.symm.trans e2
    subst e2'
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    unfold Sample.Post at hP2
    rw [e10] at hP2
    obtain ⟨q10, q11, hS⟩ := hP2
    have hnM := hB.1.1.2.1
    have ho : ∀ b, Sample.Out r M' b → InRange (regs .x12) Layouts.Sponge.byteSize b := fun b hb => by
      unfold Sample.Out at hb; rwa [e10] at hb
    unfold SmpPostG
    refine ⟨hP1, q10, q11, hT.through (top := top + 18446744073709550464#64) (by simpa using hS)
      (by simp only [Layouts.Transcript.byteSize]; omega) (by rw [hsp]; omega) (psB hq hB (by rw [hsp]; omega))
      hf.1 hnM (by rw [hsp]; omega) fun b hb1 hb2 => ?_⟩
    have hno : ¬ Sample.Out r M' b := fun hb => hb1 (by simpa [Layouts.Sponge.byteSize] using ho b hb)
    rcases hb2 with hb2 | hb2
    · exact hf.getMem_below_next hnM hb2 hno
    · exact hf.getMem_above (by rw [hsp]; omega) hb2 hno

/-! ### `verify_gkr_grand_products` -/

/-- `verify_gkr_grand_products`' arguments, sealed: `GkPre`, the transcript at `tj`. -/
@[irreducible] def GkPreG (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (tj : Model.TState)
    (r : Reg → Word) (M' : MachineState) : Prop :=
  GkPre env ret top regs m r M' ∧ TranscriptAt env M' (regs .x12) tj

/-- After `verify_gkr_grand_products`, sealed: `GkPost`, the spec's `VerifyGkr.Post` and `LivePt`. -/
@[irreducible] def GkPostG (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (tj : Model.TState)
    (r : Reg → Word) (M' : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  GkPost env ret top regs m r M' r' m' ∧ Spec.Bus.VerifyGkr.Post env tj r M' r' m' ∧ LivePt env tj r M' r' m'

theorem gkG {p : Lprog (Op Reg) Reg} {j needK : Nat} (hgk : GkrL env p j needK) (hC : Ctx env top regs m)
    (hq : ProofSafe env m top (regs .x12)) (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat)
    (htop : top.toNat ≤ 0xc0000000) (tj : Model.TState) :
    HoldsT env p j needK (GkPreG env ret top regs m tj) (GkPostG env ret top regs m tj) GkrT.Out
      (Stop := AbortStop) := by
  have hO := hC.tO
  have hx := hC.lts (by omega)
  have hxT := hC.hT
  have hsp : (top + 18446744073709550464#64).toNat = top.toNat - 1152 := by tn
  refine Isa.TContract.mono (hgk tj) (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, ⟨hP1, hP2⟩, hP3⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold GkPreG at hcp
    obtain ⟨hg, hT⟩ := hcp
    unfold GkPre at hg
    obtain ⟨e2, ⟨l1, l2, al⟩, e12, hB⟩ := hg
    obtain ⟨hw, ho, hap1, hap2⟩ := frs hO hB hlim htop (a := r .x10) (n := 64) l1 (by omega)
    unfold GkrW.PreF GkrT.PreT Spec.Bus.VerifyGkr.Pre Spec.Bus.VerifyGkr.Objects InFrame
    rw [e2, e12]
    exact ⟨⟨hB.2.1, hB.2.2.1.mono (by tn), hw, al, ho, hap1, hap2⟩, hT,
      ⟨by rw [hsp]; omega, by simp only [Layouts.Transcript.byteSize]; omega⟩,
      ⟨by rw [hsp]; omega, by simp only [Layouts.ResultGkr.byteSize]; omega⟩, psB hq hB (by rw [hsp]; omega),
      hap1, hap2⟩
  · have he := hpre.1.1
    have hcp := hpre.1.2.2.2.2.1
    unfold GkPreG at hcp
    obtain ⟨hg, -⟩ := hcp
    unfold GkPre at hg
    obtain ⟨e2, hS, e12, hB⟩ := hg
    have e2' : top' = top + 18446744073709550464#64 := he.2.symm.trans e2
    subst e2'
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    unfold GkPostG GkPost
    unfold GkrT.PostT at hP1
    rw [e12] at hP1
    obtain ⟨b, k1, k2⟩ := tr_slot_post hO hB hlim hf hc hst hS hP1.1.1 fun a h => by
      unfold GkrT.Out at h; rwa [e12] at h
    exact ⟨⟨b, k1, k2, hP1.2.2.2⟩, hP2, hP3⟩

end Rv64mc.Proof.Bus.BusBalW.Head

/-- info: 'Rv64mc.Proof.Bus.BusBalW.Head.gkG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalW.Head.gkG
