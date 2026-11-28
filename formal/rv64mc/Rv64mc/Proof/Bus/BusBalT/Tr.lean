/-
  Rv64mc.Proof.Bus.BusBalT.Tr

  `verify_bus_balance`'s calls into the transcript, each through a sealed wrapper whose pre and post carry `BaseM`
  (`GkrT`'s pattern): `bus_grinding_bits` (`gb_sealed`), `grind_check` (`gc_sealed`), `Sponge::sample`
  (`smp_sealed`), `samples` (`sa_sealed`), `next_scalar` (`ns_sealed`), `next_scalars` (`nss_sealed`) and
  `verify_gkr_grand_products` (`gk_sealed`). A wrapper with a result's slot reads it from the call's `a0`, a frame
  slot (`FSlot`), so one wrapper serves every call of its callee.

  ## Main definitions

  * `FSlot`, `GbPre`, `GcPre`, `TrPost`, `SlPre`, `SlPost`, `SaPost`, `NssPost`, `GkPre`, `GkPost`

  ## Main results

  * `tr_slot_post`, `gb_sealed`, `gc_sealed`, `smp_sealed`, `sa_sealed`, `ns_sealed`, `nss_sealed`, `gk_sealed`
-/

import Rv64mc.Proof.Bus.BusBalT.Bl
import Rv64mc.Proof.Bus.BusGrindingBitsT
import Rv64mc.Proof.Transcript.SamplesT
import Rv64mc.Proof.Transcript.SampleT
import Rv64mc.Proof.Transcript.NextScalarsT
import Rv64mc.Proof.Transcript.GrindCheckT

namespace Rv64mc.Proof.Bus.BusBalT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Bus.GkrT (HKeep)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| ((repeat rw [BitVec.toNat_add, BitVec.toNat_ofNat]); omega))

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m M X : MachineState}

/-- **`n` bytes of the frame at `a`** below the saved slots, 8-byte aligned. -/
def FSlot (top a : Word) (n : Nat) : Prop :=
  top.toNat - 1152 ≤ a.toNat ∧ a.toNat + n + 104 ≤ top.toNat ∧ a.toNat % 8 = 0

/-- **A transcript call writing at most a frame slot `[S, S + n)`**, the sponge and the stream offset, after which
    the sponge is `SpongeT`: `BaseM`, the rest of the frame and the function's heap kept. -/
theorem tr_slot_post {out' : Word → Prop} {S : Word} {n : Nat} (hO : OwnedT env m top (regs .x12))
    (hB : BaseM env ret top regs m M) (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat)
    (hf : env.Frame (top + 18446744073709550464#64) out' M X) (hc : X.code = M.code) (hs : env.Static X)
    (hS : FSlot top S n) (hsT : SpongeT env X (regs .x12))
    (hout : ∀ a, out' a → InRange S n a ∨ InRange (regs .x12) Layouts.Sponge.byteSize a ∨
      a = regs .x12 + BitVec.ofNat 64 Layouts.Transcript.stream_offset) :
    BaseM env ret top regs m X ∧ FKeep top S.toNat (S.toNat + n) M X ∧ HKeep env m M X := by
  obtain ⟨h1, h2, -⟩ := hS
  have ho : ∀ a, out' a → (S.toNat ≤ a.toNat ∧ a.toNat < S.toNat + n) ∨
      ((env.next m).toNat ≤ a.toNat ∧ a.toNat < (env.next X).toNat) ∨
      InRange (regs .x12) Layouts.Sponge.byteSize a ∨
      a = regs .x12 + BitVec.ofNat 64 Layouts.Transcript.stream_offset := fun a h => by
    rcases hout a h with h | h | h
    · unfold InRange at h; exact .inl (by omega)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))
  refine ⟨base_post hO hB hlim hf hc hs (fun a h => ?_) hsT, fkeep_of hO hB hlim hf ho,
    hkeep_of hO hB hlim hf fun a h => ?_⟩
  · rcases ho a h with h | h | h | h
    · exact .inl (by omega)
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))
  · rcases hout a h with h | h | h
    · unfold InRange at h; exact .inl (by omega)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))

/-- `bus_grinding_bits`' arguments, sealed: the stack pointer, the depth below `64`, `BaseM`. -/
@[irreducible] def GbPre (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (r : Reg → Word)
    (M' : MachineState) : Prop :=
  r .x2 = top + 18446744073709550464#64 ∧ (r .x10).toNat < 64 ∧ BaseM env ret top regs m M'

/-- After a call writing nothing of the caller's or into the transcript, sealed: `BaseM`, the frame and the
    function's heap kept. -/
@[irreducible] def TrPost (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (_r : Reg → Word)
    (M' : MachineState) (_r' : Reg → Word) (m' : MachineState) : Prop :=
  BaseM env ret top regs m m' ∧ FKeep top 0 0 M' m' ∧ HKeep env m M' m'

/-- **`bus_grinding_bits`' contract at its call**, from `GbPre` to `TrPost`. -/
theorem gb_sealed {p : Lprog (Op Reg) Reg} {j needG : Nat} (hgb : BusGrindingBitsT.specT env p j needG)
    (hO : OwnedT env m top (regs .x12)) (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) :
    HoldsT env p j needG (GbPre env ret top regs m) (TrPost env ret top regs m) := by
  refine Isa.TContract.mono hgb (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold GbPre at hcp
    exact hcp.2.1
  · have he := hpre.1.1
    have hcp := hpre.1.2.2.2.2.1
    unfold GbPre at hcp
    obtain ⟨e2, -, hB⟩ := hcp
    have e2' : top' = top + 18446744073709550464#64 := he.2.symm.trans e2
    subst e2'
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    unfold TrPost
    have hk' : ∀ a : Word, top + 18446744073709550464#64 ≤ a → m'.getMem a = M'.getMem a := fun a ha =>
      hf.getMem_above (by have := hB.1.1.2.1; have := env.layout; tn) (BitVec.le_def.1 ha) id
    exact ⟨(base_none hO hB hlim hf hc hst hk').1, fkeep_of hO hB hlim hf (fun a h => h.elim),
      hkeep_of hO hB hlim hf fun a h => h.elim⟩

/-- **A transcript call writing at most the sponge and the stream offset**, after which the sponge is `SpongeT`:
    `BaseM`, the frame and the function's heap kept. -/
theorem tr_post {out' : Word → Prop} (hO : OwnedT env m top (regs .x12)) (hB : BaseM env ret top regs m M)
    (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat)
    (hf : env.Frame (top + 18446744073709550464#64) out' M X) (hc : X.code = M.code) (hs : env.Static X)
    (hsT : SpongeT env X (regs .x12))
    (hout : ∀ a, out' a → InRange (regs .x12) Layouts.Sponge.byteSize a ∨
      a = regs .x12 + BitVec.ofNat 64 Layouts.Transcript.stream_offset) :
    BaseM env ret top regs m X ∧ FKeep top 0 0 M X ∧ HKeep env m M X :=
  ⟨base_post hO hB hlim hf hc hs (fun a h => .inr (.inr (hout a h))) hsT,
    fkeep_of hO hB hlim hf fun a h => .inr (.inr (hout a h)),
    hkeep_of hO hB hlim hf fun a h => .inr (.inr (hout a h))⟩

/-- A transcript call's arguments, sealed: the stack pointer, the transcript in `a0`, `BaseM`. -/
@[irreducible] def GcPre (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (r : Reg → Word)
    (M' : MachineState) : Prop :=
  r .x2 = top + 18446744073709550464#64 ∧ r .x10 = regs .x12 ∧ BaseM env ret top regs m M'

/-- **`grind_check`'s contract at its call**, from `GcPre` to `TrPost`. -/
theorem gc_sealed {p : Lprog (Op Reg) Reg} {j needG : Nat} (hgc : Transcript.GrindCheckT.specT env p j needG)
    (hO : OwnedT env m top (regs .x12)) (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) :
    HoldsT env p j needG (GcPre env ret top regs m) (TrPost env ret top regs m) GrindCheck.Out
      (Stop := AbortStop) := by
  refine Isa.TContract.mono hgc (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold GcPre at hcp
    obtain ⟨e2, e10, hB⟩ := hcp
    rw [Transcript.GrindCheckT.PreT, e2, e10]
    exact ⟨hB.2.1, hB.2.2.1.mono (by tn)⟩
  · have he := hpre.1.1
    have hcp := hpre.1.2.2.2.2.1
    unfold GcPre at hcp
    obtain ⟨e2, e10, hB⟩ := hcp
    have e2' : top' = top + 18446744073709550464#64 := he.2.symm.trans e2
    subst e2'
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    unfold TrPost
    rw [Transcript.GrindCheckT.PostT, e10] at hP
    exact tr_post hO hB hlim hf hc hst hP.1.1 fun a h => by unfold GrindCheck.Out at h; rwa [e10] at h

/-- **`Sponge::sample`'s contract at its call**, from `GcPre` (the sponge is the transcript's first field) to
    `TrPost`. -/
theorem smp_sealed {p : Lprog (Op Reg) Reg} {j needS : Nat} (hsa : Transcript.SampleT.specT env p j needS)
    (hO : OwnedT env m top (regs .x12)) (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) :
    HoldsT env p j needS (GcPre env ret top regs m) (TrPost env ret top regs m) Sample.Out
      (Stop := AbortStop) := by
  refine Isa.TContract.mono hsa (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold GcPre at hcp
    obtain ⟨e2, e10, hB⟩ := hcp
    rw [Transcript.SampleT.PreT, e2, e10]
    exact ⟨hB.2.1.1, (hB.2.2.1.mono (by tn)).sponge⟩
  · have he := hpre.1.1
    have hcp := hpre.1.2.2.2.2.1
    unfold GcPre at hcp
    obtain ⟨e2, e10, hB⟩ := hcp
    have e2' : top' = top + 18446744073709550464#64 := he.2.symm.trans e2
    subst e2'
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    unfold TrPost
    rw [Transcript.SampleT.PostT, e10] at hP
    exact tr_post hO hB hlim hf hc hst hP fun a h => by unfold Sample.Out at h; rw [e10] at h; exact .inl h

/-- A transcript call's arguments with a result's slot, sealed: the stack pointer, the slot (`a0`) 24 bytes of the
    frame, the transcript in `a1`, `BaseM`. -/
@[irreducible] def SlPre (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (r : Reg → Word)
    (M' : MachineState) : Prop :=
  r .x2 = top + 18446744073709550464#64 ∧ FSlot top (r .x10) 24 ∧ r .x11 = regs .x12 ∧ BaseM env ret top regs m M'

/-- After a transcript call with a result's slot, sealed: `BaseM`, the frame but the slot and the function's heap
    kept. -/
@[irreducible] def SlPost (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (r : Reg → Word)
    (M' : MachineState) (_r' : Reg → Word) (m' : MachineState) : Prop :=
  BaseM env ret top regs m m' ∧ FKeep top (r .x10).toNat ((r .x10).toNat + 24) M' m' ∧ HKeep env m M' m'

/-- `NextScalar.Out` at a slot is `tr_slot_post`'s `out`. -/
theorem ns_out' {r : Reg → Word} {M' : MachineState} {n : Nat} (e11 : r .x11 = regs .x12) {a : Word}
    (h : NextScalar.Out n r M' a) :
    InRange (r .x10) n a ∨ InRange (regs .x12) Layouts.Sponge.byteSize a ∨
      a = regs .x12 + BitVec.ofNat 64 Layouts.Transcript.stream_offset := by
  unfold NextScalar.Out at h; rwa [e11] at h

/-- **`next_scalar`'s contract at its calls**, from `SlPre` to `SlPost`. -/
theorem ns_sealed {p : Lprog (Op Reg) Reg} {j needS : Nat} (hns : Transcript.NextScalarT.specT env p j needS)
    (hO : OwnedT env m top (regs .x12)) (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat)
    (htop : top.toNat ≤ 0xc0000000) :
    HoldsT env p j needS (SlPre env ret top regs m) (SlPost env ret top regs m)
      (NextScalar.Out Layouts.ResultE.byteSize) (Stop := AbortStop) := by
  refine Isa.TContract.mono hns (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold SlPre at hcp
    obtain ⟨e2, ⟨l1, l2, al⟩, e11, hB⟩ := hcp
    obtain ⟨hw, ho, hap1, hap2⟩ := frs hO hB hlim htop (a := r .x10) (n := 24) l1 (by omega)
    unfold Transcript.NextScalarT.PreT Transcript.NextSafeT.PreT
    rw [e2, e11]
    exact ⟨⟨hB.2.1, hB.2.2.1.mono (by tn), hw, al, hap1, hap2⟩, ho⟩
  · have he := hpre.1.1
    have hcp := hpre.1.2.2.2.2.1
    unfold SlPre at hcp
    obtain ⟨e2, hS, e11, hB⟩ := hcp
    have e2' : top' = top + 18446744073709550464#64 := he.2.symm.trans e2
    subst e2'
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    unfold SlPost
    unfold Transcript.NextScalarT.PostT Transcript.NextSafeT.PostT at hP
    rw [e11] at hP
    exact tr_slot_post hO hB hlim hf hc hst hS hP.1.1 fun a h => ns_out' e11 h

/-- After `next_scalars`, sealed: `SlPost`'s, and unless `Err` the slot a vector of `E`s. -/
@[irreducible] def NssPost (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (r : Reg → Word)
    (M' : MachineState) (_r' : Reg → Word) (m' : MachineState) : Prop :=
  BaseM env ret top regs m m' ∧ FKeep top (r .x10).toNat ((r .x10).toNat + 24) M' m' ∧ HKeep env m M' m' ∧
    (m'.getMem (r .x10) ≠ 18446744073709551615#64 → VecT env m' (r .x10) 16)

/-- **`next_scalars`' contract at its call**, from `SlPre` to `NssPost`. -/
theorem nss_sealed {p : Lprog (Op Reg) Reg} {j needS : Nat} (hns : Transcript.NextScalarsT.specT env p j needS)
    (hO : OwnedT env m top (regs .x12)) (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat)
    (htop : top.toNat ≤ 0xc0000000) :
    HoldsT env p j needS (SlPre env ret top regs m) (NssPost env ret top regs m)
      (NextScalar.Out Layouts.ResultVecE.byteSize) (Stop := AbortStop) := by
  refine Isa.TContract.mono hns (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold SlPre at hcp
    obtain ⟨e2, ⟨l1, l2, al⟩, e11, hB⟩ := hcp
    obtain ⟨hw, ho, hap1, hap2⟩ := frs hO hB hlim htop (a := r .x10) (n := 24) l1 (by omega)
    unfold Transcript.NextScalarsT.PreT Transcript.NextScalarT.PreT Transcript.NextSafeT.PreT
    rw [e2, e11]
    exact ⟨⟨hB.2.1, hB.2.2.1.mono (by tn), hw, al, hap1, hap2⟩, ho⟩
  · have he := hpre.1.1
    have hcp := hpre.1.2.2.2.2.1
    unfold SlPre at hcp
    obtain ⟨e2, hS, e11, hB⟩ := hcp
    have e2' : top' = top + 18446744073709550464#64 := he.2.symm.trans e2
    subst e2'
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    unfold NssPost
    unfold Transcript.NextScalarsT.PostT at hP
    rw [e11] at hP
    obtain ⟨b, k1, k2⟩ := tr_slot_post hO hB hlim hf hc hst hS hP.1.1 fun a h => ns_out' e11 h
    exact ⟨b, k1, k2, hP.2.2.2⟩

/-- After `samples`, sealed: `SlPost`'s, and the slot a vector of `a2` `E`s. -/
@[irreducible] def SaPost (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (r : Reg → Word)
    (M' : MachineState) (_r' : Reg → Word) (m' : MachineState) : Prop :=
  BaseM env ret top regs m m' ∧ FKeep top (r .x10).toNat ((r .x10).toNat + 24) M' m' ∧ HKeep env m M' m' ∧
    VecT env m' (r .x10) 16 ∧ vecLen m' (r .x10) = r .x12

/-- **`samples`' contract at its call**, from `SlPre` to `SaPost`. -/
theorem sa_sealed {p : Lprog (Op Reg) Reg} {j needS : Nat} (hsa : Transcript.SamplesT.specT env p j needS)
    (hO : OwnedT env m top (regs .x12)) (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat)
    (htop : top.toNat ≤ 0xc0000000) :
    HoldsT env p j needS (SlPre env ret top regs m) (SaPost env ret top regs m)
      (NextScalar.Out Layouts.Vec.byteSize) (Stop := AbortStop) := by
  have h24 : Layouts.Vec.byteSize = 24 := rfl
  refine Isa.TContract.mono hsa (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold SlPre at hcp
    obtain ⟨e2, ⟨l1, l2, al⟩, e11, hB⟩ := hcp
    obtain ⟨hw, ho, hap1, -⟩ := frs hO hB hlim htop (a := r .x10) (n := 24) l1 (by omega)
    rw [Transcript.SamplesT.PreT, e2, e11, h24]
    refine ⟨ho, hw, al, hB.2.1.1, (hB.2.2.1.mono (by tn)).sponge, ?_⟩
    unfold Apart at hap1 ⊢
    simp only [Layouts.Transcript.byteSize, Layouts.Sponge.byteSize] at hap1 ⊢
    omega
  · have he := hpre.1.1
    have hcp := hpre.1.2.2.2.2.1
    unfold SlPre at hcp
    obtain ⟨e2, hS, e11, hB⟩ := hcp
    have e2' : top' = top + 18446744073709550464#64 := he.2.symm.trans e2
    subst e2'
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    unfold SaPost
    rw [Transcript.SamplesT.PostT, e11] at hP
    obtain ⟨b, k1, k2⟩ := tr_slot_post hO hB hlim hf hc hst hS hP.2.2 fun a h => by
      have := ns_out' e11 h; rwa [h24] at this
    exact ⟨b, k1, k2, hP.1, hP.2.1⟩

/-- `verify_gkr_grand_products`' arguments, sealed: the stack pointer, the result's slot (`a0`) 64 bytes of the
    frame, the transcript in `a2`, `BaseM`. -/
@[irreducible] def GkPre (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (r : Reg → Word)
    (M' : MachineState) : Prop :=
  r .x2 = top + 18446744073709550464#64 ∧ FSlot top (r .x10) 64 ∧ r .x12 = regs .x12 ∧ BaseM env ret top regs m M'

/-- After `verify_gkr_grand_products`, sealed: `BaseM`, the frame but the slot and the function's heap kept, the
    result's `ResOk`. -/
@[irreducible] def GkPost (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (r : Reg → Word)
    (M' : MachineState) (_r' : Reg → Word) (m' : MachineState) : Prop :=
  BaseM env ret top regs m m' ∧ FKeep top (r .x10).toNat ((r .x10).toNat + 64) M' m' ∧ HKeep env m M' m' ∧
    GkrT.ResOk env m' (r .x10)

/-- **`verify_gkr_grand_products`' contract at its call**, from `GkPre` to `GkPost`. -/
theorem gk_sealed {p : Lprog (Op Reg) Reg} {j needK : Nat} (hgk : GkrT.specT env p j needK)
    (hO : OwnedT env m top (regs .x12)) (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat)
    (htop : top.toNat ≤ 0xc0000000) :
    HoldsT env p j needK (GkPre env ret top regs m) (GkPost env ret top regs m) GkrT.Out (Stop := AbortStop) := by
  refine Isa.TContract.mono hgk (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold GkPre at hcp
    obtain ⟨e2, ⟨l1, l2, al⟩, e12, hB⟩ := hcp
    obtain ⟨hw, ho, hap1, hap2⟩ := frs hO hB hlim htop (a := r .x10) (n := 64) l1 (by omega)
    unfold GkrT.PreT
    rw [e2, e12]
    exact ⟨hB.2.1, hB.2.2.1.mono (by tn), hw, al, ho, hap1, hap2⟩
  · have he := hpre.1.1
    have hcp := hpre.1.2.2.2.2.1
    unfold GkPre at hcp
    obtain ⟨e2, hS, e12, hB⟩ := hcp
    have e2' : top' = top + 18446744073709550464#64 := he.2.symm.trans e2
    subst e2'
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    unfold GkPost
    unfold GkrT.PostT at hP
    rw [e12] at hP
    obtain ⟨b, k1, k2⟩ := tr_slot_post hO hB hlim hf hc hst hS hP.1.1 fun a h => by
      unfold GkrT.Out at h; rwa [e12] at h
    exact ⟨b, k1, k2, hP.2.2.2⟩

end Rv64mc.Proof.Bus.BusBalT
