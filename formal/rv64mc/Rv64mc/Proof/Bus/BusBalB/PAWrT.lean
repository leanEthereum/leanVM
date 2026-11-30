/-
  Rv64mc.Proof.Bus.BusBalB.PAWrT

  `verify_bus_balance`'s calls into the transcript with no abort, each sealed as `BusBalT.Tr`'s wrappers with what
  part A carries besides: the heap below `NEXT` kept (`HK`), `NEXT`'s rise within the callee's budget, and the
  ground state where the callee leaves or needs it. `bus_grinding_bits` (`gb_sealedB`), `grind_check`
  (`gc_sealedB`), `samples` (`sa_sealedB`), `Sponge::sample` (`smp_sealedB`), `verify_gkr_grand_products`
  (`gk_sealedB`, the point's and the values' lengths), `next_scalar` (`ns_sealedB`) and `next_scalars`
  (`nss_sealedB`, the result's length).

  ## Main definitions

  * `GbPostB`, `GcPreB`, `GcPostB`, `SaPreB`, `SaPostB`, `SmPostB`, `GkPreB`, `GkPostB`, `NsPreB`, `NsPostB`,
    `NssPreB`, `NssPostB`

  ## Main results

  * `hk_trc`, `gb_sealedB`, `gc_sealedB`, `sa_sealedB`, `smp_sealedB`, `gk_sealedB`, `ns_sealedB`, `nss_sealedB`
-/

import Rv64mc.Proof.Bus.BusBalB.PADefs

namespace Rv64mc.Proof.Bus.BusBalB.PA

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.TranscriptOkB (Ground StreamPlaced)
open Rv64mc.Proof.Bus.GkrT (HKeep)
open Rv64mc.Proof.Bus.BusBalT

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| ((repeat rw [BitVec.toNat_add, BitVec.toNat_ofNat]); omega))

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m : MachineState}

/-- **`HK` across a call** writing at most the frame, the sponge and the stream offset. -/
theorem hk_trc {out' : Word → Prop} {sp : Word} {M X : MachineState} (hC : Ctx env top regs m)
    (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) (hnx : (env.next M).toNat ≤ env.heapEnd.toNat)
    (hf : env.Frame sp out' M X)
    (hout : ∀ a, out' a → top.toNat - 1152 ≤ a.toNat ∨ InRange (regs .x12) Layouts.Sponge.byteSize a ∨
      a = regs .x12 + BitVec.ofNat 64 Layouts.Transcript.stream_offset) : HK env M X := by
  have hl := env.layout
  have hT := hC.hT
  have hlt := hC.lts (by omega)
  refine hk_frame hf hnx fun a h => ?_
  rcases hout a h with h | h | h
  · omega
  · unfold InRange at h; omega
  · rw [h, toNat_add_ofNat (by simp only [Layouts.Transcript.stream_offset]; omega)]; omega

/-- After `bus_grinding_bits` with no abort, sealed: `TrPost`, the heap and `NEXT` kept, the tag kept. -/
@[irreducible] def GbPostB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (r : Reg → Word)
    (M' : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  TrPost env ret top regs m r M' r' m' ∧ HK env M' m' ∧ (env.next m').toNat ≤ (env.next M').toNat ∧
    m'.getMem (regs .x12) = M'.getMem (regs .x12)

/-- **`bus_grinding_bits`' contract at its call**, from `GbPre` to `GbPostB`. -/
theorem gb_sealedB {p : Lprog (Op Reg) Reg} {j needG : Nat} (hgb : GbW env p j needG) (hC : Ctx env top regs m)
    (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) :
    HoldsT env p j needG (GbPre env ret top regs m) (GbPostB env ret top regs m) := by
  have hO := hC.tO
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
    unfold GbPostB TrPost
    have hsp : (top + 18446744073709550464#64).toNat = top.toNat - 1152 := by tn
    have hl := env.layout
    have hT := hC.hT
    have hnx := hB.1.1.2.1
    have hk' : ∀ a : Word, top + 18446744073709550464#64 ≤ a → m'.getMem a = M'.getMem a := fun a ha =>
      hf.getMem_above (by omega) (BitVec.le_def.1 ha) id
    exact ⟨⟨(base_none hO hB hlim hf hc hst hk').1, fkeep_of hO hB hlim hf (fun a h => h.elim),
      hkeep_of hO hB hlim hf fun a h => h.elim⟩, hk_frame hf hnx (fun a h => h.elim), by have := hP.2; omega,
      hk' _ (BitVec.le_def.2 (by omega))⟩

/-- `grind_check`'s arguments with no abort, sealed: `GcPre`, no ground challenge waiting. -/
@[irreducible] def GcPreB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (r : Reg → Word)
    (M' : MachineState) : Prop :=
  GcPre env ret top regs m r M' ∧ Ground M' (regs .x12) false

/-- After `grind_check` with no abort, sealed: `TrPost`, the heap and `NEXT` kept. -/
@[irreducible] def GcPostB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (r : Reg → Word)
    (M' : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  TrPost env ret top regs m r M' r' m' ∧ HK env M' m' ∧ (env.next m').toNat ≤ (env.next M').toNat

/-- **`grind_check`'s contract with no abort at its call**, from `GcPreB` to `GcPostB`. -/
theorem gc_sealedB {p : Lprog (Op Reg) Reg} {j needG : Nat} (hgc : GcW env p j needG) (hC : Ctx env top regs m)
    (hCB : CtxB env top regs m) (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) :
    HoldsT env p j needG (GcPreB env ret top regs m) (GcPostB env ret top regs m) GrindCheck.Out := by
  have hO := hC.tO
  refine Isa.TContract.mono hgc (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold GcPreB at hcp
    obtain ⟨hgp, hg⟩ := hcp
    unfold GcPre at hgp
    obtain ⟨e2, e10, hB⟩ := hgp
    unfold Transcript.GrindCheckB.PreBP Transcript.GrindCheckB.PreB Transcript.GrindCheckT.PreT
    rw [e2, e10]
    exact ⟨⟨⟨hB.2.1, hB.2.2.1.mono (by tn)⟩, hg⟩, sp_at hCB hC hB hlim⟩
  · have he := hpre.1.1
    have hcp := hpre.1.2.2.2.2.1
    unfold GcPreB at hcp
    obtain ⟨hgp, -⟩ := hcp
    unfold GcPre at hgp
    obtain ⟨e2, e10, hB⟩ := hgp
    have e2' : top' = top + 18446744073709550464#64 := he.2.symm.trans e2
    subst e2'
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    unfold GcPostB TrPost
    have hPT := hP.1.1
    rw [Transcript.GrindCheckT.PostT, e10] at hPT
    have hout : ∀ a, GrindCheck.Out r M' a → InRange (regs .x12) Layouts.Sponge.byteSize a ∨
        a = regs .x12 + BitVec.ofNat 64 Layouts.Transcript.stream_offset := fun a h => by
      unfold GrindCheck.Out at h; rwa [e10] at h
    exact ⟨tr_post hO hB hlim hf hc hst hPT.1.1 hout,
      hk_trc hC hlim hB.1.1.2.1 hf fun a h => .inr (hout a h), by have := hP.2; omega⟩

/-- `samples`' arguments with no abort, sealed: `SlPre`, the heap holding its budget. -/
@[irreducible] def SaPreB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (r : Reg → Word)
    (M' : MachineState) : Prop :=
  SlPre env ret top regs m r M' ∧
    (env.next M').toNat + Transcript.SamplesB.samplesBudget r M' ≤ env.heapEnd.toNat

/-- After `samples` with no abort, sealed: `SaPost`, the heap kept, `NEXT` within the budget, no ground challenge
    waiting when it sampled. -/
@[irreducible] def SaPostB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (r : Reg → Word)
    (M' : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  SaPost env ret top regs m r M' r' m' ∧ HK env M' m' ∧
    (env.next m').toNat ≤ (env.next M').toNat + Transcript.SamplesB.samplesBudget r M' ∧
    (r .x12 ≠ 0#64 → Ground m' (regs .x12) false)

/-- **`samples`' contract with no abort at its call**, from `SaPreB` to `SaPostB`. -/
theorem sa_sealedB {p : Lprog (Op Reg) Reg} {j needS : Nat} (hsa : SaW env p j needS) (hC : Ctx env top regs m)
    (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000) :
    HoldsT env p j needS (SaPreB env ret top regs m) (SaPostB env ret top regs m)
      (NextScalar.Out Layouts.Vec.byteSize) := by
  have hO := hC.tO
  have h24 : Layouts.Vec.byteSize = 24 := rfl
  refine Isa.TContract.mono hsa (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold SaPreB at hcp
    obtain ⟨hsp, hfit⟩ := hcp
    unfold SlPre at hsp
    obtain ⟨e2, ⟨l1, l2, al⟩, e11, hB⟩ := hsp
    obtain ⟨hw, ho, hap1, -⟩ := frs hO hB hlim htop (a := r .x10) (n := 24) l1 (by omega)
    refine ⟨?_, hfit⟩
    rw [Transcript.SamplesT.PreT, e2, e11, h24]
    refine ⟨ho, hw, al, hB.2.1.1, (hB.2.2.1.mono (by tn)).sponge, ?_⟩
    unfold Apart at hap1 ⊢
    simp only [Layouts.Transcript.byteSize, Layouts.Sponge.byteSize] at hap1 ⊢
    omega
  · have he := hpre.1.1
    have hcp := hpre.1.2.2.2.2.1
    unfold SaPreB at hcp
    obtain ⟨hsp, -⟩ := hcp
    unfold SlPre at hsp
    obtain ⟨e2, hS, e11, hB⟩ := hsp
    have e2' : top' = top + 18446744073709550464#64 := he.2.symm.trans e2
    subst e2'
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    unfold SaPostB SaPost
    obtain ⟨⟨hPT, hG⟩, hN⟩ := hP
    rw [Transcript.SamplesT.PostT, e11] at hPT
    rw [e11] at hG
    have hout : ∀ a, NextScalar.Out Layouts.Vec.byteSize r M' a → InRange (r .x10) 24 a ∨
        InRange (regs .x12) Layouts.Sponge.byteSize a ∨
        a = regs .x12 + BitVec.ofNat 64 Layouts.Transcript.stream_offset := fun a h => by
      have := ns_out' e11 h; rwa [h24] at this
    obtain ⟨b, k1, k2⟩ := tr_slot_post hO hB hlim hf hc hst hS hPT.2.2 hout
    refine ⟨⟨b, k1, k2, hPT.1, hPT.2.1⟩, hk_trc hC hlim hB.1.1.2.1 hf fun a h => ?_, hN, hG⟩
    rcases hout a h with h | h | h
    · unfold InRange at h; have := hS.1; omega
    · exact .inr (.inl h)
    · exact .inr (.inr h)

/-- After `Sponge::sample` with no abort, sealed: `TrPost`, the heap and `NEXT` kept, no ground challenge
    waiting. -/
@[irreducible] def SmPostB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (r : Reg → Word)
    (M' : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  TrPost env ret top regs m r M' r' m' ∧ HK env M' m' ∧ (env.next m').toNat ≤ (env.next M').toNat ∧
    Ground m' (regs .x12) false

/-- **`Sponge::sample`'s contract with no abort at its call**, from `GcPre` to `SmPostB`. -/
theorem smp_sealedB {p : Lprog (Op Reg) Reg} {j needS : Nat} (hsa : SmW env p j needS) (hC : Ctx env top regs m)
    (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) :
    HoldsT env p j needS (GcPre env ret top regs m) (SmPostB env ret top regs m) Sample.Out := by
  have hO := hC.tO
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
    unfold SmPostB TrPost
    obtain ⟨⟨hS, hG⟩, hN⟩ := hP
    rw [e10] at hS hG
    have hout : ∀ a, Sample.Out r M' a → InRange (regs .x12) Layouts.Sponge.byteSize a ∨
        a = regs .x12 + BitVec.ofNat 64 Layouts.Transcript.stream_offset := fun a h => by
      unfold Sample.Out at h; rw [e10] at h; exact .inl h
    exact ⟨tr_post hO hB hlim hf hc hst hS hout, hk_trc hC hlim hB.1.1.2.1 hf fun a h => .inr (hout a h),
      by omega, hG⟩

/-- `verify_gkr_grand_products`' arguments with no abort, sealed: `GkPre`, no ground challenge waiting, the heap
    holding `gk depth`. -/
@[irreducible] def GkPreB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (r : Reg → Word)
    (M' : MachineState) : Prop :=
  GkPre env ret top regs m r M' ∧ Ground M' (regs .x12) false ∧
    (env.next M').toNat + GkrB.gk (r .x11).toNat ≤ env.heapEnd.toNat

/-- After `verify_gkr_grand_products` with no abort, sealed: `GkPost`, the heap kept, `NEXT` within `gk depth`,
    and unless `Err` no ground challenge waiting, the point of `depth` elements, the values of `3`. -/
@[irreducible] def GkPostB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (r : Reg → Word)
    (M' : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  GkPost env ret top regs m r M' r' m' ∧ HK env M' m' ∧
    (env.next m').toNat ≤ (env.next M').toNat + GkrB.gk (r .x11).toNat ∧
    (m'.getMem (r .x10) ≠ 18446744073709551615#64 → Ground m' (regs .x12) false ∧
      (m'.getMem (r .x10 + 16#64)).toNat = (r .x11).toNat ∧ (m'.getMem (r .x10 + 56#64)).toNat = 3)

/-- **`verify_gkr_grand_products`' contract with no abort at its call**, from `GkPreB` to `GkPostB`. -/
theorem gk_sealedB {p : Lprog (Op Reg) Reg} {j needK : Nat} (hgk : GkW env p j needK) (hC : Ctx env top regs m)
    (hCB : CtxB env top regs m) (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat)
    (htop : top.toNat ≤ 0xc0000000) :
    HoldsT env p j needK (GkPreB env ret top regs m) (GkPostB env ret top regs m) GkrT.Out := by
  have hO := hC.tO
  refine Isa.TContract.mono hgk (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold GkPreB at hcp
    obtain ⟨hgp, hg, hfit⟩ := hcp
    unfold GkPre at hgp
    obtain ⟨e2, ⟨l1, l2, al⟩, e12, hB⟩ := hgp
    obtain ⟨hw, ho, hap1, hap2⟩ := frs hO hB hlim htop (a := r .x10) (n := 64) l1 (by omega)
    unfold GkrB.PreB GkrT.PreT Fits GkrB.gkBudget
    rw [e2, e12]
    exact ⟨⟨hB.2.1, hB.2.2.1.mono (by tn), hw, al, ho, hap1, hap2⟩, hg, sp_at hCB hC hB hlim, hfit⟩
  · have he := hpre.1.1
    have hcp := hpre.1.2.2.2.2.1
    unfold GkPreB at hcp
    obtain ⟨hgp, -, -⟩ := hcp
    unfold GkPre at hgp
    obtain ⟨e2, hS, e12, hB⟩ := hgp
    have e2' : top' = top + 18446744073709550464#64 := he.2.symm.trans e2
    subst e2'
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    unfold GkPostB GkPost
    obtain ⟨⟨⟨hPT, hX⟩, hV⟩, hN⟩ := hP
    unfold GkrT.PostT at hPT
    rw [e12] at hPT
    unfold GkrB.PostX at hX
    rw [e12] at hX
    have hout : ∀ a, GkrT.Out r M' a → InRange (r .x10) 64 a ∨ InRange (regs .x12) Layouts.Sponge.byteSize a ∨
        a = regs .x12 + BitVec.ofNat 64 Layouts.Transcript.stream_offset := fun a h => by
      unfold GkrT.Out at h; rwa [e12] at h
    obtain ⟨b, k1, k2⟩ := tr_slot_post hO hB hlim hf hc hst hS hPT.1.1 hout
    refine ⟨⟨b, k1, k2, hPT.2.2.2⟩, hk_trc hC hlim hB.1.1.2.1 hf fun a h => ?_, hN, fun h =>
      ⟨(hX h).1, (hX h).2, hV h⟩⟩
    rcases hout a h with h | h | h
    · unfold InRange at h; have := hS.1; omega
    · exact .inr (.inl h)
    · exact .inr (.inr h)

/-- `next_scalar`'s arguments with no abort, sealed: `SlPre`, no ground challenge waiting. -/
@[irreducible] def NsPreB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (r : Reg → Word)
    (M' : MachineState) : Prop :=
  SlPre env ret top regs m r M' ∧ Ground M' (regs .x12) false

/-- After `next_scalar` with no abort, sealed: `SlPost`, the heap and `NEXT` kept, no ground challenge waiting. -/
@[irreducible] def NsPostB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (r : Reg → Word)
    (M' : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  SlPost env ret top regs m r M' r' m' ∧ HK env M' m' ∧ (env.next m').toNat ≤ (env.next M').toNat ∧
    Ground m' (regs .x12) false

/-- **`next_scalar`'s contract with no abort at its calls**, from `NsPreB` to `NsPostB`. -/
theorem ns_sealedB {p : Lprog (Op Reg) Reg} {j needS : Nat} (hns : NsW env p j needS) (hC : Ctx env top regs m)
    (hCB : CtxB env top regs m) (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat)
    (htop : top.toNat ≤ 0xc0000000) :
    HoldsT env p j needS (NsPreB env ret top regs m) (NsPostB env ret top regs m)
      (NextScalar.Out Layouts.ResultE.byteSize) := by
  have hO := hC.tO
  refine Isa.TContract.mono hns (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold NsPreB at hcp
    obtain ⟨hsp, hg⟩ := hcp
    unfold SlPre at hsp
    obtain ⟨e2, ⟨l1, l2, al⟩, e11, hB⟩ := hsp
    obtain ⟨hw, ho, hap1, hap2⟩ := frs hO hB hlim htop (a := r .x10) (n := 24) l1 (by omega)
    unfold Transcript.NextScalarB.PreBP Transcript.NextScalarB.PreB Transcript.NextScalarT.PreT
      Transcript.NextSafeT.PreT
    rw [e2, e11]
    exact ⟨⟨⟨⟨hB.2.1, hB.2.2.1.mono (by tn), hw, al, hap1, hap2⟩, ho⟩, hg⟩, sp_at hCB hC hB hlim⟩
  · have he := hpre.1.1
    have hcp := hpre.1.2.2.2.2.1
    unfold NsPreB at hcp
    obtain ⟨hsp, -⟩ := hcp
    unfold SlPre at hsp
    obtain ⟨e2, hS, e11, hB⟩ := hsp
    have e2' : top' = top + 18446744073709550464#64 := he.2.symm.trans e2
    subst e2'
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    unfold NsPostB SlPost
    obtain ⟨⟨hPT, hG⟩, hN⟩ := hP
    unfold Transcript.NextScalarT.PostT Transcript.NextSafeT.PostT at hPT
    rw [e11] at hPT hG
    have hout := fun a (h : NextScalar.Out Layouts.ResultE.byteSize r M' a) => ns_out' e11 h
    refine ⟨tr_slot_post hO hB hlim hf hc hst hS hPT.1.1 hout, hk_trc hC hlim hB.1.1.2.1 hf fun a h => ?_,
      by omega, hG⟩
    rcases hout a h with h | h | h
    · unfold InRange at h; have := hS.1; omega
    · exact .inr (.inl h)
    · exact .inr (.inr h)

/-- `next_scalars`' arguments with no abort, sealed: `SlPre`, no ground challenge waiting, the heap holding its
    budget. -/
@[irreducible] def NssPreB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (r : Reg → Word)
    (M' : MachineState) : Prop :=
  SlPre env ret top regs m r M' ∧ Ground M' (regs .x12) false ∧
    (env.next M').toNat + Transcript.NextScalarsB.nsBudget r M' ≤ env.heapEnd.toNat

/-- After `next_scalars` with no abort, sealed: `NssPost`, the heap kept, `NEXT` within the budget, no ground
    challenge waiting, and unless `Err` the result of `count` elements. -/
@[irreducible] def NssPostB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (r : Reg → Word)
    (M' : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  NssPost env ret top regs m r M' r' m' ∧ HK env M' m' ∧
    (env.next m').toNat ≤ (env.next M').toNat + Transcript.NextScalarsB.nsBudget r M' ∧
    Ground m' (regs .x12) false ∧
    (m'.getMem (r .x10) ≠ 18446744073709551615#64 → (m'.getMem (r .x10 + 16#64)).toNat = (r .x12).toNat)

/-- **`next_scalars`' contract with no abort at its call**, from `NssPreB` to `NssPostB`. -/
theorem nss_sealedB {p : Lprog (Op Reg) Reg} {j needS : Nat} (hns : NssW env p j needS) (hC : Ctx env top regs m)
    (hCB : CtxB env top regs m) (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat)
    (htop : top.toNat ≤ 0xc0000000) :
    HoldsT env p j needS (NssPreB env ret top regs m) (NssPostB env ret top regs m)
      (NextScalar.Out Layouts.ResultVecE.byteSize) := by
  have hO := hC.tO
  refine Isa.TContract.mono hns (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold NssPreB at hcp
    obtain ⟨hsp, hg, hfit⟩ := hcp
    unfold SlPre at hsp
    obtain ⟨e2, ⟨l1, l2, al⟩, e11, hB⟩ := hsp
    obtain ⟨hw, ho, hap1, hap2⟩ := frs hO hB hlim htop (a := r .x10) (n := 24) l1 (by omega)
    unfold Transcript.NextScalarsB.PreB Transcript.NextScalarsT.PreT Transcript.NextScalarT.PreT
      Transcript.NextSafeT.PreT Fits
    rw [e2, e11]
    exact ⟨⟨⟨hB.2.1, hB.2.2.1.mono (by tn), hw, al, hap1, hap2⟩, ho⟩, hg, sp_at hCB hC hB hlim, hfit⟩
  · have he := hpre.1.1
    have hcp := hpre.1.2.2.2.2.1
    unfold NssPreB at hcp
    obtain ⟨hsp, -, -⟩ := hcp
    unfold SlPre at hsp
    obtain ⟨e2, hS, e11, hB⟩ := hsp
    have e2' : top' = top + 18446744073709550464#64 := he.2.symm.trans e2
    subst e2'
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    unfold NssPostB NssPost
    obtain ⟨⟨⟨hPT, hG⟩, hL⟩, hN⟩ := hP
    unfold Transcript.NextScalarsT.PostT at hPT
    rw [e11] at hPT hG
    have hout := fun a (h : NextScalar.Out Layouts.ResultVecE.byteSize r M' a) => ns_out' e11 h
    obtain ⟨b, k1, k2⟩ := tr_slot_post hO hB hlim hf hc hst hS hPT.1.1 hout
    refine ⟨⟨b, k1, k2, hPT.2.2.2⟩, hk_trc hC hlim hB.1.1.2.1 hf fun a h => ?_, hN, hG, hL⟩
    rcases hout a h with h | h | h
    · unfold InRange at h; have := hS.1; omega
    · exact .inr (.inl h)
    · exact .inr (.inr h)

end Rv64mc.Proof.Bus.BusBalB.PA
