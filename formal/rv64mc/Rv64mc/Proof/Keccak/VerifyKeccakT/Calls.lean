/-
  Rv64mc.Proof.Keccak.VerifyKeccakT.Calls

  `verify_keccak`'s callees' contracts at its calls, sealed: each wrapper's precondition is an `@[irreducible]`
  definition (the call's stack pointer and argument registers, slots at literal offsets `top + s` of the frame, and
  `BaseM` of the memory at the call) and its postcondition another (`BaseM` of the returned memory, `FK`: the frame
  but the call's slot kept, and the callee's result facts). A part's executor run then leaves one goal per call (the
  sealed pre) and one hypothesis (the sealed post). Each wrapper is `Isa.TContract.mono` of the callee's total
  contract, so the ledger's obligations at the calls are discharged inside it.

  ## Main definitions

  * `FK`, `TrPre`, `GcPre`, `TrPost`, `SaPost`, `NsPost`, `NssPost`, `VlPre`, `VlPost`, `OpPre`, `OpPost`, `ScPre`,
    `ScPost`, `EkPre`, `EkPost`, `CcPre`, `CcPost`, `DtPre`, `DtPost`

  ## Main results

  * `fk_rd`, `frs`, `tr_post`
  * `gc_sealed`, `sa_sealed`, `ns_sealed`, `nss_sealed`, `vl_sealed`, `op_sealed`, `sc_sealed`, `ek_sealed`,
    `cc_sealed`, `dt_sealed`
-/

import Rv64mc.Proof.Keccak.VerifyKeccakT.Base
import Rv64mc.Proof.Keccak.VerifyLayerT
import Rv64mc.Proof.Keccak.OpenT
import Rv64mc.Proof.Transcript.SamplesT
import Rv64mc.Proof.Transcript.NextScalarsT
import Rv64mc.Proof.Transcript.GrindCheckT
import Rv64mc.Proof.Multilinear.EqKernelT
import Rv64mc.Proof.Multilinear.DotSafeT
import Rv64mc.Proof.Runtime.ConcatSliceET

namespace Rv64mc.Proof.Keccak.VerifyKeccakT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Multilinear.OwnSliceT (OwnSlice)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState}

/-- **What a call keeps of the frame**: every word outside the `n` bytes of the slot `top + s`. -/
abbrev FK (top s : Word) (n : Nat) (M X : MachineState) : Prop :=
  FKeep top (top.toNat + s.toNat - 18446744073709551616) (top.toNat + s.toNat - 18446744073709551616 + n) M X

/-- **A frame word `top + c` read through `FK`**, the offsets apart by `decide`. -/
theorem fk_rd {s c : Word} {n : Nat} {X : MachineState} (h : FK top s n M X)
    (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat) (hs : 18446744073709549072 ≤ s.toNat)
    (hc : 18446744073709549072 ≤ c.toNat) (hd : c.toNat + 8 ≤ s.toNat ∨ s.toNat + n ≤ c.toNat) :
    X.getMem (top + c) = M.getMem (top + c) := by
  have := c.isLt
  have e : (top + c).toNat = top.toNat + c.toNat - 18446744073709551616 := by rw [BitVec.toNat_add]; omega
  refine h _ (by omega) (by omega) ?_
  omega

/-- A frame slot `top + s` as a number. -/
theorem slot_eq {s : Word} (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat) (hs : 18446744073709549072 ≤ s.toNat) :
    (top + s).toNat = top.toNat - 2544 + (s.toNat - 18446744073709549072) := by
  have := s.isLt
  rw [BitVec.toNat_add]; omega

/-- **A range of the frame**: in a window, owned at the frame's stack pointer, apart from the transcript and its
    proof. -/
theorem frs (hO : OwnedT env m top (regs .x11)) (hB : BaseM env ret top regs m M)
    (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000) {a : Word} {n : Nat}
    (hlo : top.toNat - 2544 ≤ a.toNat) (hhi : a.toNat + n ≤ top.toNat) :
    InWin env a n ∧ env.Owned M (top + 18446744073709549072#64) a n ∧
      Apart a n (regs .x11) Layouts.Transcript.byteSize ∧
      Apart a n (M.getMem (regs .x11 + 328#64)) Layouts.Proof.byteSize := by
  have hsp : (top + 18446744073709549072#64).toNat = top.toNat - 2544 := by tn
  have hap := fr_apart hO hB (a := a) (n := n) (by omega) hhi
  exact ⟨.inr ⟨by omega, by omega⟩, ⟨.inr (by omega), by omega⟩, hap⟩

/-- **After a transcript call writing the slot `top + s`** (`NextScalar.Out n`): `BaseM` and `FK`. -/
theorem tr_post {s : Word} {n : Nat} {r : Reg → Word} {M' X : MachineState}
    (hO : OwnedT env m top (regs .x11)) (hB : BaseM env ret top regs m M')
    (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat) (hs1 : 18446744073709549072 ≤ s.toNat)
    (hs2 : s.toNat + n ≤ 18446744073709551512)
    (hf : env.Frame (top + 18446744073709549072#64) (NextScalar.Out n r M') M' X) (hc : X.code = M'.code)
    (hst : env.Static X) (e10 : r .x10 = top + s) (e11 : r .x11 = regs .x11) (hsT : SpongeT env X (regs .x11)) :
    BaseM env ret top regs m X ∧ FK top s n M' X := by
  have hsl := slot_eq hlim hs1
  refine ⟨base_post hB hlim hf hc hst (fun a h => ns_out (k := s.toNat - 18446744073709549072) (n := n) hlim
    (by rw [e10, hsl]) (by omega) e11 h) hsT, fkeep_of hO hB hlim hf fun a h => ?_⟩
  unfold NextScalar.Out at h
  rw [e10, e11] at h
  rcases h with h | h | h
  · unfold InRange at h; rw [hsl] at h; exact .inl (by omega)
  · exact .inr (.inl h)
  · exact .inr (.inr h)

/-- A transcript call's arguments, sealed: the stack pointer, the slot `top + s`, the transcript, `BaseM`. -/
@[irreducible] def TrPre (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (s : Word)
    (r : Reg → Word) (M' : MachineState) : Prop :=
  r .x2 = top + 18446744073709549072#64 ∧ r .x10 = top + s ∧ r .x11 = regs .x11 ∧ BaseM env ret top regs m M'

/-- `grind_check`'s arguments, sealed: the stack pointer, the transcript in `a0`, `BaseM`. -/
@[irreducible] def GcPre (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (r : Reg → Word)
    (M' : MachineState) : Prop :=
  r .x2 = top + 18446744073709549072#64 ∧ r .x10 = regs .x11 ∧ BaseM env ret top regs m M'

/-- After a call writing nothing of the frame, sealed: `BaseM`, the frame kept. -/
@[irreducible] def TrPost (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (_r : Reg → Word)
    (M' : MachineState) (_r' : Reg → Word) (m' : MachineState) : Prop :=
  BaseM env ret top regs m m' ∧ FKeep top 0 0 M' m'

/-- **`grind_check`'s contract at its call**, from `GcPre` to `TrPost`. -/
theorem gc_sealed {p : Lprog (Op Reg) Reg} {j needG : Nat} (hgc : Transcript.GrindCheckT.specT env p j needG)
    (hO : OwnedT env m top (regs .x11)) (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat) :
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
    have e2' : top' = top + 18446744073709549072#64 := he.2.symm.trans e2
    subst e2'
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    unfold TrPost
    rw [Transcript.GrindCheckT.PostT, e10] at hP
    have ho : ∀ a, GrindCheck.Out r M' a → InRange (regs .x11) Layouts.Sponge.byteSize a ∨
        a = regs .x11 + BitVec.ofNat 64 Layouts.Transcript.stream_offset := fun a h => by
      unfold GrindCheck.Out at h; rwa [e10] at h
    exact ⟨base_post hB hlim hf hc hst (fun a h => .inr (ho a h)) hP.1.1,
      fkeep_of hO hB hlim hf fun a h => .inr (ho a h)⟩

/-- After `samples` into `top + s`, sealed: `BaseM`, `FK`, the challenges `VecT`. -/
@[irreducible] def SaPost (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (s : Word)
    (_r : Reg → Word) (M' : MachineState) (_r' : Reg → Word) (m' : MachineState) : Prop :=
  BaseM env ret top regs m m' ∧ FK top s 24 M' m' ∧ VecT env m' (top + s) 16

/-- **`samples`' contract at a call** into the slot `top + s`, from `TrPre` to `SaPost`. -/
theorem sa_sealed {p : Lprog (Op Reg) Reg} {j needS : Nat} (hsa : Transcript.SamplesT.specT env p j needS)
    (hO : OwnedT env m top (regs .x11)) (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat)
    (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0) {s : Word} (hs1 : 18446744073709549072 ≤ s.toNat)
    (hs2 : s.toNat + 24 ≤ 18446744073709551512) (hs8 : s.toNat % 8 = 0) :
    HoldsT env p j needS (TrPre env ret top regs m s) (SaPost env ret top regs m s)
      (NextScalar.Out Layouts.Vec.byteSize) (Stop := AbortStop) := by
  have hsl := slot_eq hlim hs1
  refine Isa.TContract.mono hsa (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold TrPre at hcp
    obtain ⟨e2, e10, e11, hB⟩ := hcp
    obtain ⟨hw, ho, hap1, -⟩ := frs hO hB hlim htop (a := top + s) (n := 24) (by omega) (by omega)
    unfold Transcript.SamplesT.PreT
    rw [e2, e10, e11]
    refine ⟨ho, hw, by rw [hsl]; omega, hB.2.1.1, (hB.2.2.1.mono (by tn)).sponge, ?_⟩
    unfold Apart at hap1 ⊢
    simp only [Layouts.Transcript.byteSize, Layouts.Sponge.byteSize, Layouts.Vec.byteSize] at hap1 ⊢
    omega
  · have he := hpre.1.1
    have hcp := hpre.1.2.2.2.2.1
    unfold TrPre at hcp
    obtain ⟨e2, e10, e11, hB⟩ := hcp
    have e2' : top' = top + 18446744073709549072#64 := he.2.symm.trans e2
    subst e2'
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    unfold SaPost
    unfold Transcript.SamplesT.PostT at hP
    rw [e10, e11] at hP
    obtain ⟨b, f⟩ := tr_post hO hB hlim hs1 (by simp only [Layouts.Vec.byteSize]; omega) hf hc hst e10 e11 hP.2.2
    exact ⟨b, f, hP.1⟩

/-- After `next_scalar` into `top + s`, sealed: `BaseM`, `FK`. -/
@[irreducible] def NsPost (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (s : Word)
    (_r : Reg → Word) (M' : MachineState) (_r' : Reg → Word) (m' : MachineState) : Prop :=
  BaseM env ret top regs m m' ∧ FK top s 24 M' m'

/-- **`next_scalar`'s contract at a call** into the slot `top + s`, from `TrPre` to `NsPost`. -/
theorem ns_sealed {p : Lprog (Op Reg) Reg} {j needS : Nat} (hns : Transcript.NextScalarT.specT env p j needS)
    (hO : OwnedT env m top (regs .x11)) (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat)
    (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0) {s : Word} (hs1 : 18446744073709549072 ≤ s.toNat)
    (hs2 : s.toNat + 24 ≤ 18446744073709551512) (hs8 : s.toNat % 8 = 0) :
    HoldsT env p j needS (TrPre env ret top regs m s) (NsPost env ret top regs m s)
      (NextScalar.Out Layouts.ResultE.byteSize) (Stop := AbortStop) := by
  have hsl := slot_eq hlim hs1
  refine Isa.TContract.mono hns (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold TrPre at hcp
    obtain ⟨e2, e10, e11, hB⟩ := hcp
    obtain ⟨hw, ho, hap1, hap2⟩ := frs hO hB hlim htop (a := top + s) (n := 24) (by omega) (by omega)
    unfold Transcript.NextScalarT.PreT Transcript.NextSafeT.PreT
    rw [e2, e10, e11]
    exact ⟨⟨hB.2.1, hB.2.2.1.mono (by tn), hw, by rw [hsl]; omega, hap1, hap2⟩, ho⟩
  · have he := hpre.1.1
    have hcp := hpre.1.2.2.2.2.1
    unfold TrPre at hcp
    obtain ⟨e2, e10, e11, hB⟩ := hcp
    have e2' : top' = top + 18446744073709549072#64 := he.2.symm.trans e2
    subst e2'
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    unfold NsPost
    unfold Transcript.NextScalarT.PostT Transcript.NextSafeT.PostT at hP
    rw [e11] at hP
    exact tr_post hO hB hlim hs1 (by omega) hf hc hst e10 e11 hP.1.1

/-- After `next_scalars` into `top + s`, sealed: `BaseM`, `FK`, the scalars `VecT` unless `Err`. -/
@[irreducible] def NssPost (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (s : Word)
    (_r : Reg → Word) (M' : MachineState) (_r' : Reg → Word) (m' : MachineState) : Prop :=
  BaseM env ret top regs m m' ∧ FK top s 24 M' m' ∧
    (m'.getMem (top + s) ≠ 18446744073709551615#64 → VecT env m' (top + s) 16)

/-- **`next_scalars`' contract at a call** into the slot `top + s`, from `TrPre` to `NssPost`. -/
theorem nss_sealed {p : Lprog (Op Reg) Reg} {j needS : Nat} (hns : Transcript.NextScalarsT.specT env p j needS)
    (hO : OwnedT env m top (regs .x11)) (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat)
    (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0) {s : Word} (hs1 : 18446744073709549072 ≤ s.toNat)
    (hs2 : s.toNat + 24 ≤ 18446744073709551512) (hs8 : s.toNat % 8 = 0) :
    HoldsT env p j needS (TrPre env ret top regs m s) (NssPost env ret top regs m s)
      (NextScalar.Out Layouts.ResultVecE.byteSize) (Stop := AbortStop) := by
  have hsl := slot_eq hlim hs1
  refine Isa.TContract.mono hns (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold TrPre at hcp
    obtain ⟨e2, e10, e11, hB⟩ := hcp
    obtain ⟨hw, ho, hap1, hap2⟩ := frs hO hB hlim htop (a := top + s) (n := 24) (by omega) (by omega)
    unfold Transcript.NextScalarsT.PreT Transcript.NextScalarT.PreT Transcript.NextSafeT.PreT
    rw [e2, e10, e11]
    exact ⟨⟨hB.2.1, hB.2.2.1.mono (by tn), hw, by rw [hsl]; omega, hap1, hap2⟩, ho⟩
  · have he := hpre.1.1
    have hcp := hpre.1.2.2.2.2.1
    unfold TrPre at hcp
    obtain ⟨e2, e10, e11, hB⟩ := hcp
    have e2' : top' = top + 18446744073709549072#64 := he.2.symm.trans e2
    subst e2'
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    unfold NssPost
    unfold Transcript.NextScalarsT.PostT Transcript.NextScalarsT.OkVec at hP
    rw [e10, e11] at hP
    obtain ⟨b, f⟩ := tr_post hO hB hlim hs1 (by omega) hf hc hst e10 e11
      hP.1.1
    exact ⟨b, f, hP.2.2.2⟩

/-- `keccak::verify_layer`'s arguments, sealed: the stack pointer, the result `top + s`, the transcript, the claim
    `top + c` `ClaimT`, `BaseM`. -/
@[irreducible] def VlPre (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (s c : Word)
    (r : Reg → Word) (M' : MachineState) : Prop :=
  r .x2 = top + 18446744073709549072#64 ∧ r .x10 = top + s ∧ r .x11 = regs .x11 ∧ r .x15 = top + c ∧
    VerifyLayerT.ClaimT env M' (top + c) ∧ BaseM env ret top regs m M'

/-- After `keccak::verify_layer` into `top + s`, sealed: `BaseM`, `FK`, the result `ClaimT` unless `Err`. -/
@[irreducible] def VlPost (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (s : Word)
    (_r : Reg → Word) (M' : MachineState) (_r' : Reg → Word) (m' : MachineState) : Prop :=
  BaseM env ret top regs m m' ∧ FK top s 88 M' m' ∧
    (m'.getMem (top + s) ≠ 18446744073709551615#64 → VerifyLayerT.ClaimT env m' (top + s))

/-- **`keccak::verify_layer`'s contract at a call**, the result `top + s` and the claim `top + c` apart, from
    `VlPre` to `VlPost`. -/
theorem vl_sealed {p : Lprog (Op Reg) Reg} {j needV : Nat} (hvl : VerifyLayerT.specT env p j needV)
    (hO : OwnedT env m top (regs .x11)) (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat)
    (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0) {s c : Word} (hs1 : 18446744073709549072 ≤ s.toNat)
    (hs2 : s.toNat + 88 ≤ 18446744073709551512) (hs8 : s.toNat % 8 = 0) (hc1 : 18446744073709549072 ≤ c.toNat)
    (hc2 : c.toNat + 88 ≤ 18446744073709551512) (hcs : c.toNat + 88 ≤ s.toNat ∨ s.toNat + 88 ≤ c.toNat) :
    HoldsT env p j needV (VlPre env ret top regs m s c) (VlPost env ret top regs m s) VerifyLayerT.Out
      (Stop := AbortStop) := by
  have hsl := slot_eq hlim hs1
  have hcl := slot_eq hlim hc1
  refine Isa.TContract.mono hvl (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold VlPre at hcp
    obtain ⟨e2, e10, e11, e15, hcl', hB⟩ := hcp
    obtain ⟨hw, ho, hap1, hap2⟩ := frs hO hB hlim htop (a := top + s) (n := 88) (by omega) (by omega)
    obtain ⟨-, hoc, hapc, -⟩ := frs hO hB hlim htop (a := top + c) (n := 88) (by omega) (by omega)
    unfold VerifyLayerT.PreT
    rw [e2, e10, e11, e15]
    refine ⟨hB.2.1, hB.2.2.1.mono (by tn), hw, by rw [hsl]; omega, ho, hap1, hap2, hcl', hoc, hapc, ?_⟩
    unfold Apart; rw [hsl, hcl]; omega
  · have he := hpre.1.1
    have hcp := hpre.1.2.2.2.2.1
    unfold VlPre at hcp
    obtain ⟨e2, e10, e11, -, -, hB⟩ := hcp
    have e2' : top' = top + 18446744073709549072#64 := he.2.symm.trans e2
    subst e2'
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    unfold VlPost
    unfold VerifyLayerT.PostT at hP
    rw [e10, e11] at hP
    obtain ⟨b, f⟩ := tr_post hO hB hlim hs1 hs2 hf hc hst e10 e11 hP.1.1
    exact ⟨b, f, hP.2.2.2⟩

/-- `keccak::open`'s arguments, sealed: the stack pointer, the result `top + s`, the transcript, the claim `top + c`
    `ClaimT`, `BaseM`. -/
@[irreducible] def OpPre (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (s c : Word)
    (r : Reg → Word) (M' : MachineState) : Prop :=
  r .x2 = top + 18446744073709549072#64 ∧ r .x10 = top + s ∧ r .x11 = regs .x11 ∧ r .x14 = top + c ∧
    VerifyLayerT.ClaimT env M' (top + c) ∧ BaseM env ret top regs m M'

/-- After `keccak::open` into `top + s`, sealed: `BaseM`, `FK`, the slot's challenges `VecT` unless `Err`. -/
@[irreducible] def OpPost (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (s : Word)
    (_r : Reg → Word) (M' : MachineState) (_r' : Reg → Word) (m' : MachineState) : Prop :=
  BaseM env ret top regs m m' ∧ FK top s 1064 M' m' ∧
    (m'.getMem (top + s) ≠ 18446744073709551615#64 → VecT env m' (top + s) 16)

/-- **`keccak::open`'s contract at a call**, the result `top + s` and the claim `top + c` apart, from `OpPre` to
    `OpPost`. -/
theorem op_sealed {p : Lprog (Op Reg) Reg} {j needO : Nat} (hop : OpenT.specT env p j needO)
    (hO : OwnedT env m top (regs .x11)) (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat)
    (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0) {s c : Word} (hs1 : 18446744073709549072 ≤ s.toNat)
    (hs2 : s.toNat + 1064 ≤ 18446744073709551512) (hs8 : s.toNat % 8 = 0) (hc1 : 18446744073709549072 ≤ c.toNat)
    (hc2 : c.toNat + 88 ≤ 18446744073709551512) (hcs : c.toNat + 88 ≤ s.toNat ∨ s.toNat + 1064 ≤ c.toNat) :
    HoldsT env p j needO (OpPre env ret top regs m s c) (OpPost env ret top regs m s) OpenT.Out
      (Stop := AbortStop) := by
  have hsl := slot_eq hlim hs1
  have hcl := slot_eq hlim hc1
  refine Isa.TContract.mono hop (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold OpPre at hcp
    obtain ⟨e2, e10, e11, e14, hcl', hB⟩ := hcp
    obtain ⟨hw, ho, hap1, hap2⟩ := frs hO hB hlim htop (a := top + s) (n := 1064) (by omega) (by omega)
    obtain ⟨-, hoc, hapc, -⟩ := frs hO hB hlim htop (a := top + c) (n := 88) (by omega) (by omega)
    unfold OpenT.PreT
    rw [e2, e10, e11, e14]
    refine ⟨hB.2.1, hB.2.2.1.mono (by tn), hw, by rw [hsl]; omega, ho, hap1, hap2, hcl', hoc, hapc, ?_⟩
    unfold Apart; rw [hsl, hcl]; omega
  · have he := hpre.1.1
    have hcp := hpre.1.2.2.2.2.1
    unfold OpPre at hcp
    obtain ⟨e2, e10, e11, -, -, hB⟩ := hcp
    have e2' : top' = top + 18446744073709549072#64 := he.2.symm.trans e2
    subst e2'
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    unfold OpPost
    unfold OpenT.PostT at hP
    rw [e10, e11] at hP
    obtain ⟨b, f⟩ := tr_post hO hB hlim hs1 hs2 hf hc hst e10 e11 hP.1.1
    exact ⟨b, f, hP.2.2.2⟩

/-- `sumcheck`'s arguments, sealed: the stack pointer, the result `top + s`, the transcript, the equalities (`a5`,
    `a6`) as `SumcheckT.PreT` asks, `BaseM`. -/
@[irreducible] def ScPre (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (s : Word)
    (r : Reg → Word) (M' : MachineState) : Prop :=
  r .x2 = top + 18446744073709549072#64 ∧ r .x10 = top + s ∧ r .x11 = regs .x11 ∧
    (r .x16 = 0#64 ∨ inWindow (r .x15) (24 * (r .x16).toNat) = true ∧ (r .x15).toNat % 8 = 0) ∧
    BaseM env ret top regs m M'

/-- After `sumcheck` into `top + s`, sealed: `BaseM`, `FK`, the challenges `VecT` unless `Err`. -/
@[irreducible] def ScPost (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (s : Word)
    (_r : Reg → Word) (M' : MachineState) (_r' : Reg → Word) (m' : MachineState) : Prop :=
  BaseM env ret top regs m m' ∧ FK top s 40 M' m' ∧
    (m'.getMem (top + s) ≠ 18446744073709551615#64 → VecT env m' (top + s) 16)

/-- **`sumcheck`'s contract at a call** into `top + s`, from `ScPre` to `ScPost`. -/
theorem sc_sealed {p : Lprog (Op Reg) Reg} {j needC : Nat} (hsc : Transcript.SumcheckT.specT env p j needC)
    (hO : OwnedT env m top (regs .x11)) (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat)
    (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0) {s : Word} (hs1 : 18446744073709549072 ≤ s.toNat)
    (hs2 : s.toNat + 40 ≤ 18446744073709551512) (hs8 : s.toNat % 8 = 0) :
    HoldsT env p j needC (ScPre env ret top regs m s) (ScPost env ret top regs m s) Transcript.SumcheckT.Out
      (Stop := AbortStop) := by
  have hsl := slot_eq hlim hs1
  refine Isa.TContract.mono hsc (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold ScPre at hcp
    obtain ⟨e2, e10, e11, heq, hB⟩ := hcp
    obtain ⟨hw, ho, hap1, hap2⟩ := frs hO hB hlim htop (a := top + s) (n := 40) (by omega) (by omega)
    rw [Transcript.SumcheckT.PreT, e2, e10, e11]
    exact ⟨hB.2.1, hB.2.2.1.mono (by tn), hw, by rw [hsl]; omega, ho, hap1, hap2, heq⟩
  · have he := hpre.1.1
    have hcp := hpre.1.2.2.2.2.1
    unfold ScPre at hcp
    obtain ⟨e2, e10, e11, -, hB⟩ := hcp
    have e2' : top' = top + 18446744073709549072#64 := he.2.symm.trans e2
    subst e2'
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    unfold ScPost
    rw [Transcript.SumcheckT.PostT, e10, e11] at hP
    obtain ⟨b, f⟩ := tr_post hO hB hlim hs1 hs2 hf hc hst e10 e11 hP.1.1
    exact ⟨b, f, fun h => (hP.2.2.2 h).1⟩

/-- **After a call writing at most the 24 bytes at `top + s`** (`InRange (r .x10) 24`, `r .x10 = top + s`):
    `BaseM` and `FK`. -/
theorem sret_post {s : Word} {r : Reg → Word} {M' X : MachineState} {out' : Word → Prop}
    (hO : OwnedT env m top (regs .x11)) (hB : BaseM env ret top regs m M')
    (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat) (hs1 : 18446744073709549072 ≤ s.toNat)
    (hs2 : s.toNat + 24 ≤ 18446744073709551512)
    (hf : env.Frame (top + 18446744073709549072#64) out' M' X) (hc : X.code = M'.code)
    (hst : env.Static X) (e10 : r .x10 = top + s) (ho : ∀ a, out' a → InRange (r .x10) 24 a) :
    BaseM env ret top regs m X ∧ FK top s 24 M' X := by
  have hsl := slot_eq hlim hs1
  have hso : ∀ a, out' a → top.toNat - 2544 ≤ a.toNat ∧ a.toNat + 104 < top.toNat := fun a h => by
    have h' := ho a h
    rw [e10] at h'
    unfold InRange at h'
    rw [hsl] at h'
    omega
  have hnM := hB.1.1.2.1
  have hsp : (top + 18446744073709549072#64).toNat = top.toNat - 2544 := by tn
  refine ⟨base_post hB hlim hf hc hst (fun a h => .inl (hso a h))
    (sponge_keep (out' := out') hB hlim (fun a h1 h2 => ?_) hso),
    fkeep_of hO hB hlim hf fun a h => .inl ?_⟩
  · rcases h1 with h1 | h1
    · exact hf.getMem_below_next hnM h1 h2
    · exact hf.getMem_above (by omega) h1 h2
  · have h' := ho a h
    rw [e10] at h'
    unfold InRange at h'
    rw [hsl] at h'
    omega

/-- `eq_kernel`'s arguments, sealed: the stack pointer, the result `top + s`, the point `SliceT`, `BaseM`. -/
@[irreducible] def EkPre (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (s : Word)
    (r : Reg → Word) (M' : MachineState) : Prop :=
  r .x2 = top + 18446744073709549072#64 ∧ r .x10 = top + s ∧
    Multilinear.EqKernelT.SliceT env (r .x11) (r .x12).toNat ∧ BaseM env ret top regs m M'

/-- After a builder into `top + s`, sealed: `BaseM`, `FK`, the result `VecT`. -/
@[irreducible] def VPost (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (s : Word)
    (_r : Reg → Word) (M' : MachineState) (_r' : Reg → Word) (m' : MachineState) : Prop :=
  BaseM env ret top regs m m' ∧ FK top s 24 M' m' ∧ VecT env m' (top + s) 16

/-- **`eq_kernel`'s contract at a call** into `top + s`, from `EkPre` to `VPost`. -/
theorem ek_sealed {p : Lprog (Op Reg) Reg} {j needK : Nat} (hek : Multilinear.EqKernelT.specT env p j needK)
    (hO : OwnedT env m top (regs .x11)) (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat)
    (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0) {s : Word} (hs1 : 18446744073709549072 ≤ s.toNat)
    (hs2 : s.toNat + 24 ≤ 18446744073709551512) (hs8 : s.toNat % 8 = 0) :
    HoldsT env p j needK (EkPre env ret top regs m s) (VPost env ret top regs m s)
      (Spec.Whir.SretOut Layouts.Vec.byteSize) (Stop := AbortStop) := by
  have hsl := slot_eq hlim hs1
  refine Isa.TContract.mono hek (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold EkPre at hcp
    obtain ⟨e2, e10, hsl', hB⟩ := hcp
    obtain ⟨hw, ho, -, -⟩ := frs hO hB hlim htop (a := top + s) (n := 24) (by omega) (by omega)
    unfold Multilinear.EqKernelT.PreT
    rw [e2, e10]
    exact ⟨hw, by rw [hsl]; omega, ho, hsl'⟩
  · have he := hpre.1.1
    have hcp := hpre.1.2.2.2.2.1
    unfold EkPre at hcp
    obtain ⟨e2, e10, -, hB⟩ := hcp
    have e2' : top' = top + 18446744073709549072#64 := he.2.symm.trans e2
    subst e2'
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    unfold VPost
    unfold Multilinear.EqKernelT.PostT at hP
    rw [e10] at hP
    obtain ⟨b, f⟩ := sret_post hO hB hlim hs1 hs2 hf hc hst e10 fun a h => h
    exact ⟨b, f, hP.1⟩

/-- `concat`'s arguments, sealed: the stack pointer, the result `top + s`, the array of `n` slices at `top + a`
    (`1 ≤ n ≤ 3`), each `SliceT` at the call's stack pointer, `BaseM`. -/
@[irreducible] def CcPre (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (s a : Word)
    (r : Reg → Word) (M' : MachineState) : Prop :=
  r .x2 = top + 18446744073709549072#64 ∧ r .x10 = top + s ∧ r .x11 = top + a ∧ 0 < (r .x12).toNat ∧
    (r .x12).toNat ≤ 3 ∧ (∀ k, k < (r .x12).toNat →
      Runtime.ConcatSliceET.SliceT env M' (top + 18446744073709549072#64) (Runtime.ConcatSliceET.sptr M' (top + a) k)
        (Runtime.ConcatSliceET.slen M' (top + a) k)) ∧ BaseM env ret top regs m M'

/-- **`concat`'s contract at a call** into `top + s` with the array at `top + a`, from `CcPre` to `VPost`. -/
theorem cc_sealed {p : Lprog (Op Reg) Reg} {j needC : Nat} (hcc : Runtime.ConcatSliceET.SpecT env p j needC)
    (hO : OwnedT env m top (regs .x11)) (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat)
    (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0) {s a : Word} (hs1 : 18446744073709549072 ≤ s.toNat)
    (hs2 : s.toNat + 24 ≤ 18446744073709551512) (hs8 : s.toNat % 8 = 0) (ha1 : 18446744073709549072 ≤ a.toNat)
    (ha2 : a.toNat + 48 ≤ 18446744073709551512) (ha8 : a.toNat % 8 = 0) :
    HoldsT env p j needC (CcPre env ret top regs m s a) (VPost env ret top regs m s) SretVecOut
      (Stop := AbortStop) := by
  have hsl := slot_eq hlim hs1
  have hal' := slot_eq hlim ha1
  refine Isa.TContract.mono hcc (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold CcPre at hcp
    obtain ⟨e2, e10, e11, hn0, hn3, hsl', hB⟩ := hcp
    obtain ⟨hw, ho, -, -⟩ := frs hO hB hlim htop (a := top + s) (n := 24) (by omega) (by omega)
    obtain ⟨hwa, hoa, -, -⟩ := frs hO hB hlim htop (a := top + a) (n := 16 * (r .x12).toNat) (by omega)
      (by omega)
    unfold Runtime.ConcatSliceET.PreT SretPre
    rw [e2, e10, e11]
    exact ⟨ho, hw, by rw [hsl]; omega, hn0, hoa, hwa, by rw [hal']; omega, hsl'⟩
  · have he := hpre.1.1
    have hcp := hpre.1.2.2.2.2.1
    unfold CcPre at hcp
    obtain ⟨e2, e10, -, -, -, -, hB⟩ := hcp
    have e2' : top' = top + 18446744073709549072#64 := he.2.symm.trans e2
    subst e2'
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    unfold VPost
    unfold Runtime.ConcatSliceET.PostT at hP
    rw [e10] at hP
    obtain ⟨b, f⟩ := sret_post hO hB hlim hs1 hs2 hf hc hst e10 fun a h => h
    exact ⟨b, f, hP.1⟩

/-- `dot`'s arguments, sealed: the stack pointer, both slices owned at the call's stack pointer and, unless empty,
    in a window and 8-byte aligned, `BaseM`. -/
@[irreducible] def DtPre (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (r : Reg → Word)
    (M' : MachineState) : Prop :=
  r .x2 = top + 18446744073709549072#64 ∧
    env.Owned M' (top + 18446744073709549072#64) (r .x10) (16 * (r .x11).toNat) ∧
    env.Owned M' (top + 18446744073709549072#64) (r .x12) (16 * (r .x13).toNat) ∧
    ((r .x11).toNat = 0 ∨ (InWin env (r .x10) (16 * (r .x11).toNat) ∧ (r .x10).toNat % 8 = 0)) ∧
    ((r .x13).toNat = 0 ∨ (InWin env (r .x12) (16 * (r .x13).toNat) ∧ (r .x12).toNat % 8 = 0)) ∧
    BaseM env ret top regs m M'

/-- **`dot`'s contract at a call**, from `DtPre` to `TrPost`. -/
theorem dt_sealed {p : Lprog (Op Reg) Reg} {j needD : Nat} (hdt : Multilinear.DotOwnT.specT env p j needD)
    (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat) :
    HoldsT env p j needD (DtPre env ret top regs m) (TrPost env ret top regs m) (Stop := AbortStop) := by
  intro Q ret' top' rest r M' ⟨⟨he, hs, hst, hn, hP, hal⟩, hW⟩ hstop hk
  have hP' := hP
  unfold DtPre at hP'
  obtain ⟨e2, ho1, ho2, hw1, hw2, hB⟩ := hP'
  refine hdt (Multilinear.DotSafeT.elemsAt M' (r .x10) (r .x11).toNat)
    (Multilinear.DotSafeT.elemsAt M' (r .x12) (r .x13).toNat) Q ret' top' rest r M'
    ⟨⟨he, hs, hst, hn, ?_, hal⟩, hW⟩ hstop fun r' m' ⟨⟨ha', hf, hs', _⟩, hc⟩ => hk r' m' ⟨⟨ha', hf, hs', ?_⟩, hc⟩
  · have e2' : top' = top + 18446744073709549072#64 := he.2.symm.trans e2
    subst e2'
    simp only [Multilinear.DotOwnT.PreT, Multilinear.DotSafeT.elemsAt_length, Layouts.E.byteSize]
    have h1 := ho1.2
    have h2 := ho2.2
    refine ⟨Multilinear.DotSafeT.sliceArgs_elemsAt (by omega), Multilinear.DotSafeT.sliceArgs_elemsAt (by omega),
      by rw [e2]; exact ho1, by rw [e2]; exact ho2, hw1, hw2⟩
  · have e2' : top' = top + 18446744073709549072#64 := he.2.symm.trans e2
    subst e2'
    unfold TrPost
    have hsp : (top + 18446744073709549072#64).toNat = top.toNat - 2544 := by tn
    obtain ⟨b, k⟩ := base_none hB hlim hf hc hs' (fun a h => hf.getMem_above (by omega) h id)
    exact ⟨b, fun a h1 h2 _ => k a (.inr h1)⟩

end Rv64mc.Proof.Keccak.VerifyKeccakT
