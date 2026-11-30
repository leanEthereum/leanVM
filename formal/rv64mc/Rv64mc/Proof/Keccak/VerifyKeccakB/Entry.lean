/-
  Rv64mc.Proof.Keccak.VerifyKeccakB.Entry

  The first parts of `verify_keccak`'s no-abort proof (`VerifyKeccakB`), `VerifyKeccakT.Entry`'s with the callees'
  second contracts and heap use: `ent_okB` (labels 14 to 81: the shape's checks, `grinding_bits(6)` and
  `grind_check` with zero bits, the other four rungs of the depth's ladder refuted by `8 < depth ≤ 12`), `p81B`
  (the segment's `samples(1)` and the point's `concat`), `p103B` (the lanes' `samples(5)` and their `eq_kernel`).
  Each invariant is `VerifyKeccakT`'s with `XK` (`NEXT` within the budgets so far, the tag `0`) and the lengths the
  later parts read: the segment's `1` (`sp + 0x60`), the point's `n` (`sp + 0x78`), the lanes' `32` (`sp + 0x90`).

  The callees' contracts are sealed as in `VerifyKeccakT.Calls`, each B wrapper's pre and post the T wrapper's with
  the no-abort facts (`Fits` of the callee's budget, the ground tag, the stream, the lengths) added.

  ## Main definitions

  * `GcPreB`, `GcPostB`, `SaPreB`, `SaPostB`, `CcPreB`, `CcPostB`, `EkPreB`, `EkPostB`, `I81B`, `J103B`, `I114B`

  ## Main results

  * `tag_call`, `gc_sealedB`, `sa_sealedB`, `cc_sealedB`, `ek_sealedB`, `ent_okB`, `p81B`, `p103B`
-/

import Rv64mc.Proof.Keccak.VerifyKeccakB.Defs

namespace Rv64mc.Proof.Keccak.VerifyKeccakB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.TranscriptOkB (StreamPlaced)
open Rv64mc.Proof.Multilinear.OwnSliceT (OwnSlice)
open Rv64mc.Proof.Keccak.VerifyKeccakT (Ctx BaseM FInv I81 J103 I114 EInv GcPre TrPre TrPost SaPost CcPre EkPre
  VPost FK frs tr_post sret_post slot_eq fk_rd bs_slot base_post base_none fkeep_of vecOk_of VecOk err2 err3 chk_ok
  sp_le e_sliceT_own e_sliceT_vec e_ekSlice sub4 sub4_toNat next_slot)
open Rv64mc.Gen.Verifier.Keccak.VerifyKeccak (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState}

/-- **The tag kept by a call** writing at most the frame below the saved slots: the transcript lies below `NEXT` at
    the entry or at or above `top`. -/
theorem tag_call {out' : Word → Prop} {X : MachineState} (hC : Ctx env top regs m) (hB : BaseM env ret top regs m M)
    (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat)
    (hf : env.Frame (top + 18446744073709549072#64) out' M X)
    (hout : ∀ a, out' a → top.toNat - 2544 ≤ a.toNat ∧ a.toNat + 104 < top.toNat) :
    X.getMem (regs .x11) = M.getMem (regs .x11) := by
  have hlay := env.layout
  have hnM := hB.1.1.2.1
  have hn0 := hB.1.1.1
  have hsp : (top + 18446744073709549072#64).toNat = top.toNat - 2544 := by tn
  have h1 := hC.tO.1.1
  simp only [Layouts.Transcript.byteSize] at h1
  rcases h1 with h | h
  · exact hf.getMem_below_next hnM (by omega) fun ho => by have := hout _ ho; omega
  · exact hf.getMem_above (by omega) (by omega) fun ho => by have := hout _ ho; omega

/-- `grind_check`'s arguments with no abort, sealed: `GcPre`, zero bits, no ground challenge waiting. -/
@[irreducible] def GcPreB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (r : Reg → Word)
    (M' : MachineState) : Prop :=
  GcPre env ret top regs m r M' ∧ r .x11 = 0#64 ∧ M'.getMem (regs .x11) = 0#64

/-- After `grind_check` with zero bits, sealed: `TrPost`, `NEXT` kept, no ground challenge waiting. -/
@[irreducible] def GcPostB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (r : Reg → Word)
    (M' : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  TrPost env ret top regs m r M' r' m' ∧ (env.next m').toNat ≤ (env.next M').toNat ∧ m'.getMem (regs .x11) = 0#64

/-- **`grind_check`'s no-abort contract at its call**, from `GcPreB` to `GcPostB`. -/
theorem gc_sealedB {p : Lprog (Op Reg) Reg} {j needG : Nat} (hgc : GcW env p j needG) (hC : Ctx env top regs m)
    (hCB : CtxB env regs m) (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat) :
    HoldsT env p j needG (GcPreB env ret top regs m) (GcPostB env ret top regs m) GrindCheck.Out := by
  refine Isa.TContract.mono hgc (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold GcPreB at hcp
    obtain ⟨hcp, -, ht⟩ := hcp
    unfold GcPre at hcp
    obtain ⟨e2, e10, hB⟩ := hcp
    unfold Transcript.GrindCheckB.PreBP Transcript.GrindCheckB.PreB Transcript.GrindCheckT.PreT
    rw [e2, e10]
    exact ⟨⟨⟨hB.2.1, hB.2.2.1.mono (by tn)⟩, ht⟩, sp_at hCB hC hB hlim⟩
  · have he := hpre.1.1
    have hcp := hpre.1.2.2.2.2.1
    unfold GcPreB at hcp
    obtain ⟨hcp, h11, -⟩ := hcp
    unfold GcPre at hcp
    obtain ⟨e2, e10, hB⟩ := hcp
    have e2' : top' = top + 18446744073709549072#64 := he.2.symm.trans e2
    subst e2'
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    unfold GcPostB TrPost
    obtain ⟨⟨hP, hG⟩, hN⟩ := hP
    rw [Transcript.GrindCheckT.PostT, e10] at hP
    have hg : m'.getMem (regs .x11) = 0#64 := by have := hG h11; rwa [e10] at this
    have ho : ∀ a, GrindCheck.Out r M' a → InRange (regs .x11) Layouts.Sponge.byteSize a ∨
        a = regs .x11 + BitVec.ofNat 64 Layouts.Transcript.stream_offset := fun a h => by
      unfold GrindCheck.Out at h; rwa [e10] at h
    exact ⟨⟨base_post hB hlim hf hc hst (fun a h => .inr (ho a h)) hP.1.1,
      fkeep_of hC.tO hB hlim hf fun a h => .inr (ho a h)⟩, by omega, hg⟩

/-- `samples(k)`'s arguments with no abort, sealed: `TrPre`, the count `k`, the heap holding its budget. -/
@[irreducible] def SaPreB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (s : Word) (k : Nat)
    (r : Reg → Word) (M' : MachineState) : Prop :=
  TrPre env ret top regs m s r M' ∧ r .x12 = BitVec.ofNat 64 k ∧ (env.next M').toNat + bSa k ≤ env.heapEnd.toNat

/-- After `samples(k)` into `top + s`, sealed: `SaPost`, `NEXT` within its budget, `k` challenges, no ground
    challenge waiting. -/
@[irreducible] def SaPostB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (s : Word) (k : Nat)
    (r : Reg → Word) (M' : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  SaPost env ret top regs m s r M' r' m' ∧ (env.next m').toNat ≤ (env.next M').toNat + bSa k ∧
    (m'.getMem (top + s + 16#64)).toNat = k ∧ m'.getMem (regs .x11) = 0#64

/-- **`samples`' no-abort contract at a call** into the slot `top + s`, from `SaPreB` to `SaPostB`. -/
theorem sa_sealedB {p : Lprog (Op Reg) Reg} {j needS : Nat} (hsa : SasW env p j needS)
    (hO : OwnedT env m top (regs .x11)) (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat)
    (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0) {s : Word} (hs1 : 18446744073709549072 ≤ s.toNat)
    (hs2 : s.toNat + 24 ≤ 18446744073709551512) (hs8 : s.toNat % 8 = 0) {k : Nat} (hk0 : 0 < k) (hk : k < 2 ^ 64) :
    HoldsT env p j needS (SaPreB env ret top regs m s k) (SaPostB env ret top regs m s k)
      (NextScalar.Out Layouts.Vec.byteSize) := by
  have hsl := slot_eq hlim hs1
  have ek : (BitVec.ofNat 64 k).toNat = k := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hk
  refine Isa.TContract.mono hsa (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold SaPreB at hcp
    obtain ⟨hcp, h12, hfit⟩ := hcp
    unfold TrPre at hcp
    obtain ⟨e2, e10, e11, hB⟩ := hcp
    obtain ⟨hw, ho, hap1, -⟩ := frs hO hB hlim htop (a := top + s) (n := 24) (by omega) (by omega)
    unfold Transcript.SamplesB.PreB Transcript.SamplesT.PreT Fits Transcript.SamplesB.samplesBudget
    rw [e2, e10, e11, h12, ek]
    refine ⟨⟨ho, hw, by rw [hsl]; omega, hB.2.1.1, (hB.2.2.1.mono (by tn)).sponge, ?_⟩, by unfold bSa at hfit; omega⟩
    unfold Apart at hap1 ⊢
    simp only [Layouts.Transcript.byteSize, Layouts.Sponge.byteSize, Layouts.Vec.byteSize] at hap1 ⊢
    omega
  · have he := hpre.1.1
    have hcp := hpre.1.2.2.2.2.1
    unfold SaPreB at hcp
    obtain ⟨hcp, h12, -⟩ := hcp
    unfold TrPre at hcp
    obtain ⟨e2, e10, e11, hB⟩ := hcp
    have e2' : top' = top + 18446744073709549072#64 := he.2.symm.trans e2
    subst e2'
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    unfold SaPostB SaPost
    obtain ⟨⟨hP, hG⟩, hN⟩ := hP
    unfold Transcript.SamplesT.PostT at hP
    unfold Transcript.SamplesB.samplesBudget at hN
    rw [e10, e11] at hP
    rw [e11] at hG
    obtain ⟨b, f⟩ := tr_post hO hB hlim hs1 (by simp only [Layouts.Vec.byteSize]; omega) hf hc hst e10 e11 hP.2.2
    have hl := hP.2.1
    rw [Runtime.VecHdrT.vecLen_eq, h12] at hl
    rw [h12, ek] at hN
    refine ⟨⟨b, f, hP.1⟩, by unfold bSa; omega, by rw [hl, ek], hG ?_⟩
    rw [h12]
    intro h0
    have := congrArg BitVec.toNat h0
    rw [ek] at this
    simp only [BitVec.toNat_ofNat] at this
    omega

/-- `concat`'s arguments with no abort, sealed: `CcPre`, `c` slices of `S` elements in all, the heap holding its
    budget. -/
@[irreducible] def CcPreB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (s a : Word)
    (S c : Nat) (r : Reg → Word) (M' : MachineState) : Prop :=
  CcPre env ret top regs m s a r M' ∧ r .x12 = BitVec.ofNat 64 c ∧
    Runtime.ConcatSliceET.lenSum M' (top + a) c = S ∧ (env.next M').toNat + bCc S c ≤ env.heapEnd.toNat

/-- After a builder into `top + s` with no abort, sealed: `VPost`, `NEXT` within `b`, the result's length `l`, the
    tag kept. -/
@[irreducible] def LPostB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (s : Word) (b l : Nat)
    (r : Reg → Word) (M' : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  VPost env ret top regs m s r M' r' m' ∧ (env.next m').toNat ≤ (env.next M').toNat + b ∧
    (m'.getMem (top + s + 16#64)).toNat = l ∧ m'.getMem (regs .x11) = M'.getMem (regs .x11)

/-- The frame range written by a builder into `top + s` (`InRange (top + s) 24`). -/
theorem sret_in {s a : Word} (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat) (hs1 : 18446744073709549072 ≤ s.toNat)
    (hs2 : s.toNat + 24 ≤ 18446744073709551512) (h : InRange (top + s) 24 a) :
    top.toNat - 2544 ≤ a.toNat ∧ a.toNat + 104 < top.toNat := by
  have hsl := slot_eq hlim hs1
  unfold InRange at h
  rw [hsl] at h
  omega

/-- **`concat`'s no-abort contract at a call** into `top + s` with the array at `top + a`, from `CcPreB` to
    `LPostB`. -/
theorem cc_sealedB {p : Lprog (Op Reg) Reg} {j needC : Nat} (hcc : CcW env p j needC) (hC : Ctx env top regs m)
    (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0)
    {s a : Word} (hs1 : 18446744073709549072 ≤ s.toNat) (hs2 : s.toNat + 24 ≤ 18446744073709551512)
    (hs8 : s.toNat % 8 = 0) (ha1 : 18446744073709549072 ≤ a.toNat) (ha2 : a.toNat + 48 ≤ 18446744073709551512)
    (ha8 : a.toNat % 8 = 0) {S c : Nat} (hc : c < 2 ^ 64) :
    HoldsT env p j needC (CcPreB env ret top regs m s a S c) (LPostB env ret top regs m s (bCc S c) S)
      SretVecOut := by
  have hsl := slot_eq hlim hs1
  have hal' := slot_eq hlim ha1
  have ec : (BitVec.ofNat 64 c).toNat = c := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hc
  refine Isa.TContract.mono hcc (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc'⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold CcPreB at hcp
    obtain ⟨hcp, h12, hS, hfit⟩ := hcp
    unfold CcPre at hcp
    obtain ⟨e2, e10, e11, hn0, hn3, hsl', hB⟩ := hcp
    obtain ⟨hw, ho, -, -⟩ := frs hC.tO hB hlim htop (a := top + s) (n := 24) (by omega) (by omega)
    obtain ⟨hwa, hoa, -, -⟩ := frs hC.tO hB hlim htop (a := top + a) (n := 16 * (r .x12).toNat) (by omega)
      (by omega)
    unfold Runtime.ConcatSliceEB.PreB Runtime.ConcatSliceET.PreT SretPre Fits Runtime.ConcatSliceEB.csBudget
    rw [e2, e10, e11]
    refine ⟨⟨ho, hw, by rw [hsl]; omega, hn0, hoa, hwa, by rw [hal']; omega, hsl'⟩, ?_⟩
    rw [h12, ec, hS]
    unfold bCc at hfit
    omega
  · have he := hpre.1.1
    have hcp := hpre.1.2.2.2.2.1
    unfold CcPreB at hcp
    obtain ⟨hcp, h12, hS, -⟩ := hcp
    unfold CcPre at hcp
    obtain ⟨e2, e10, e11, -, -, -, hB⟩ := hcp
    have e2' : top' = top + 18446744073709549072#64 := he.2.symm.trans e2
    subst e2'
    refine ⟨⟨ha, hf, hst, ?_⟩, hc'⟩
    unfold LPostB VPost
    obtain ⟨hP, hN⟩ := hP
    unfold Runtime.ConcatSliceET.PostT at hP
    unfold Runtime.ConcatSliceEB.csBudget at hN
    rw [e10, e11, h12, ec, hS] at hP
    rw [e11, h12, ec, hS] at hN
    obtain ⟨b, f⟩ := sret_post hC.tO hB hlim hs1 hs2 hf hc' hst e10 fun a h => h
    have hl := hP.2.1
    rw [Runtime.VecHdrT.vecLen_eq] at hl
    refine ⟨⟨b, f, hP.1⟩, by unfold bCc; omega, hl, tag_call hC hB hlim hf fun a h => ?_⟩
    have h' : InRange (r .x10) 24 a := h
    rw [e10] at h'
    exact sret_in hlim hs1 hs2 h'

/-- `eq_kernel`'s arguments with no abort, sealed: `EkPre`, `k` coordinates, the heap holding its budget, the point
    `Placed`. -/
@[irreducible] def EkPreB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (s : Word) (k : Nat)
    (r : Reg → Word) (M' : MachineState) : Prop :=
  EkPre env ret top regs m s r M' ∧ r .x12 = BitVec.ofNat 64 k ∧
    (env.next M').toNat + (64 * 2 ^ k + 160 + Field.ScaledNewB.scaledBudget * k) ≤ env.heapEnd.toNat ∧
    (k = 0 ∨ Runtime.WinB.Placed env M' (r .x11) (16 * k))

/-- **`eq_kernel`'s no-abort contract at a call** into `top + s` at `k` coordinates, from `EkPreB` to `LPostB`. -/
theorem ek_sealedB {p : Lprog (Op Reg) Reg} {j needK : Nat} (hek : OpenB.EkW env p j needK)
    (hC : Ctx env top regs m) (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000)
    (hal : top.toNat % 16 = 0) {s : Word} (hs1 : 18446744073709549072 ≤ s.toNat)
    (hs2 : s.toNat + 24 ≤ 18446744073709551512) (hs8 : s.toNat % 8 = 0) {k : Nat} (hk : k < 2 ^ 64)
    (hlen : (1#64 <<< (BitVec.ofNat 64 k &&& 63#64).toNat).toNat = 2 ^ k) :
    HoldsT env p j needK (EkPreB env ret top regs m s k)
      (LPostB env ret top regs m s (64 * 2 ^ k + 160 + Field.ScaledNewB.scaledBudget * k) (2 ^ k))
      (Spec.Whir.SretOut Layouts.Vec.byteSize) := by
  have hsl := slot_eq hlim hs1
  have ek : (BitVec.ofNat 64 k).toNat = k := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hk
  refine Isa.TContract.mono hek (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold EkPreB at hcp
    obtain ⟨hcp, h12, hfit, hpl⟩ := hcp
    unfold EkPre at hcp
    obtain ⟨e2, e10, hsl', hB⟩ := hcp
    obtain ⟨hw, ho, -, -⟩ := frs hC.tO hB hlim htop (a := top + s) (n := 24) (by omega) (by omega)
    unfold Multilinear.EqKernelT.PreT Fits Multilinear.EqKernelB.eqBudget
    rw [e2, e10, h12, ek]
    exact ⟨⟨hw, by rw [hsl]; omega, ho, by rw [← ek, ← h12]; exact hsl'⟩, hfit, hpl⟩
  · have he := hpre.1.1
    have hcp := hpre.1.2.2.2.2.1
    unfold EkPreB at hcp
    obtain ⟨hcp, h12, -, -⟩ := hcp
    unfold EkPre at hcp
    obtain ⟨e2, e10, -, hB⟩ := hcp
    have e2' : top' = top + 18446744073709549072#64 := he.2.symm.trans e2
    subst e2'
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    unfold LPostB VPost
    obtain ⟨hP, hN⟩ := hP
    unfold Multilinear.EqKernelT.PostT at hP
    unfold Multilinear.EqKernelB.eqBudget at hN
    rw [e10, h12] at hP
    rw [h12, ek] at hN
    obtain ⟨b, f⟩ := sret_post hC.tO hB hlim hs1 hs2 hf hc hst e10 fun a h => h
    have hl := hP.2.1
    rw [Runtime.VecHdrT.vecLen_eq] at hl
    refine ⟨⟨b, f, hP.1⟩, hN, by rw [hl, hlen], tag_call hC hB hlim hf fun a h => ?_⟩
    have h' : InRange (r .x10) 24 a := h
    rw [e10] at h'
    exact sret_in hlim hs1 hs2 h'

/-- `PostX` of an `Err`'s two words stored into the result: vacuous. -/
theorem postX_err2 {X : MachineState} (hC : Ctx env top regs m) (a : Word) :
    PostX regs ((X.setMem (regs .x10) 18446744073709551615#64).setMem (regs .x10 + 8#64) a) := fun h => absurd (by
  have hl := hC.wS.lt
  rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [toNat_add_ofNat (by omega)]; omega))]
  exact MachineState.getMem_setMem_eq) h

/-- `PostX` of an `Err`'s three words stored into the result: vacuous. -/
theorem postX_err3 {X : MachineState} (hC : Ctx env top regs m) (a b : Word) :
    PostX regs (((X.setMem (regs .x10) 18446744073709551615#64).setMem (regs .x10 + 8#64) a).setMem
      (regs .x10 + 16#64) b) := fun h => absurd (by
  have hl := hC.wS.lt
  rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [toNat_add_ofNat (by omega)]; omega)),
    MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [toNat_add_ofNat (by omega)]; omega))]
  exact MachineState.getMem_setMem_eq) h

/-- After the grind (label 81): `I81`, `NEXT` and the tag as at the entry, the segment's bits' complement `0x3f` in
    `s0` (`8 < depth ≤ 12`). -/
def I81B (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  I81 env ret top regs m R M ∧ XK env regs m 0 M ∧ R .x8 = 63#64

set_option rv_sym.heap true in
/-- **From the prologue to the segment's challenges with no abort** (labels 14 to 81): the shape's checks (an
    error to the epilogue), `grinding_bits(6)` (zero bits), `grind_check` (its error to the epilogue); the depth's
    ladder reaches the call with `8 < depth ≤ 12` only. -/
theorem ent_okB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needB needG : Nat} (hnB : 2544 + needB ≤ need) (hnG : 2544 + needG ≤ need)
    (hgb : GbW env p L.grindingBits.idx needB) (hgc : GcW env p L.grindCheck.idx needG)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env regs m)
    (hfin : ∀ R M, FInvB env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 130, ret, top⟩ :: rest, R, M⟩)
    (hnext : ∀ R M, I81B env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 162, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, EInvB env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 28, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, h10, h11, h12, h13, h14, h15, h16', hB⟩, hX⟩
  have hlim : env.stackLimit.toNat + 2544 ≤ top.toNat := by omega
  have hgc' := gc_sealedB (ret := ret) hgc hC hCB hlim
  have hR : R .x2 = top + 18446744073709549584#64 ∧ R .x10 = regs .x10 ∧ R .x11 = regs .x11 ∧
    R .x12 = regs .x12 ∧ R .x13 = regs .x13 ∧ R .x14 = regs .x14 ∧ R .x15 = regs .x15 ∧ R .x16 = regs .x16 :=
    ⟨h2, h10, h11, h12, h13, h14, h15, h16'⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hd1 := hCB.d1
  have hd2 := hCB.d2
  have hY := PLift.up (And.intro hB hX)
  have hwS := hC.wS
  have haS := hC.aS
  clear hB hX h2 h10 h11 h12 h13 h14 h15 h16'
  rv_introT hR
  rv_symT hp stop [130, 162] with [hL, hlim] using [hgb, hgc']
  all_goals try (
    exfalso
    first
    | (have := BitVec.le_def.1 hc; simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at this; omega)
    | (have := BitVec.le_def.1 hc_2; simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at this; omega)
    | (have := BitVec.le_def.1 hc_3; simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at this; omega))
  · exact hfin _ _ ⟨⟨rfl, err2 hY.down.1 hC hlim _⟩, postX_err2 hC _⟩
  all_goals
    have b0 := bs_slot (c := 18446744073709549144#64) (v := regs .x16) hC.tO hlim (by decide) (by decide) hY.down.1
    obtain ⟨b1, -⟩ := base_none b0 hlim hret3_14 hret3_18 hret3_15 keep3_1
    have hg1 : m3.getMem (regs .x11) = 0#64 := by
      rw [keep3_2 _ (by rw [next_slot hlim (by decide)]; exact tag_lt hC hY.down.1 hlim),
        tag_store hC hY.down.1 hlim (by decide)]
      exact hY.down.2.2
    have hn1 : (env.next m3).toNat ≤ (env.next m).toNat := by
      have := hret3_17; have := hY.down.2.1; omega
  · unfold GcPreB GcPre
    refine ⟨⟨rfl, rfl, b1⟩, ?_, hg1⟩
    simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
    decide
  · unfold GcPostB TrPost at hret4_16
    obtain ⟨⟨b2, k2⟩, hn2, hg2⟩ := hret4_16
    obtain ⟨e15, h4⟩ := chk_ok hc_1
    have h48 : m4.getMem (top + 18446744073709549144#64) = regs .x16 := by
      rw [k2 _ (by rw [slot_eq hlim (by decide)]; omega) (by rw [slot_eq hlim (by decide)]; omega)
        (.inr (Nat.zero_le _)), keep3_1 _ (sp_le hlim (by decide))]
      exact MachineState.getMem_setMem_eq
    exact hnext _ _ ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, by rw [e15]; exact h4, h48, b2⟩, ⟨by omega, hg2⟩, rfl⟩
  · unfold GcPostB TrPost at hret4_16
    exact hfin _ _ ⟨⟨rfl, err3 hret4_16.1.1 hC hlim _ _⟩, postX_err3 hC _ _⟩

/-- The heap holds the budget to `mu`'s `eq_kernel` (`kH`) above `NEXT` at the entry. -/
theorem fit_kH (hCB : CtxB env regs m) : (env.next m).toNat + (1011715 + 272 * nK regs) ≤ env.heapEnd.toNat := by
  have h := hCB.fit
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hv⟩ := k_vals (nK regs) (regs .x13).toNat
  rw [hv] at h
  generalize (regs .x13).toNat * VerifyLayerB.vlB (nK regs) = W at h
  omega

/-- After the point's `concat` (label 103): `J103`, `XK` within `kB`, the segment's `1` (`sp + 0x60`), the point's
    `n` (`sp + 0x78`). -/
def J103B (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  J103 env ret top regs m R M ∧ XK env regs m (kB (nK regs)) M ∧
    (M.getMem (top + 18446744073709549168#64)).toNat = 1 ∧ (M.getMem (top + 18446744073709549192#64)).toNat = nK regs

set_option rv_sym.heap true in
/-- **The segment's challenges and the point with no abort** (labels 81 to 103): `samples(1)` into `sp + 0x50`,
    `concat(instance[4..], segment)` into `sp + 0x68`. -/
theorem p81B (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needS needC : Nat} (hnS : 2544 + needS ≤ need) (hnC : 2544 + needC ≤ need)
    (hsa : SasW env p L.samples.idx needS) (hcc : CcW env p L.concat.idx needC)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env regs m)
    (hnext : ∀ R M, J103B env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 206, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, I81B env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 162, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, h9, h18, h19, h20, h21, h4, h48, hB⟩, hX, h8⟩
  have hlim : env.stackLimit.toNat + 2544 ≤ top.toNat := by omega
  have htop := hW.top_le
  have hsa1 := sa_sealedB (ret := ret) hsa hC.tO hlim htop h16 (s := 18446744073709549152#64) (k := 1) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  have hcc' := cc_sealedB (ret := ret) hcc hC hlim htop h16 (s := 18446744073709549176#64)
    (a := 18446744073709550448#64) (S := nK regs) (c := 2) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have hR : R .x2 = top + 18446744073709549072#64 ∧ R .x9 = regs .x10 ∧ R .x18 = regs .x11 ∧
    R .x19 = regs .x15 ∧ R .x20 = regs .x13 ∧ R .x21 = regs .x14 ∧ R .x8 = 63#64 :=
    ⟨h2, h9, h18, h19, h20, h21, h8⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hfk := fit_kH hCB
  have hx1 := hX.1
  have hX := PLift.up (And.intro hB (And.intro h48 hX))
  clear hB h2 h9 h18 h19 h20 h21 h48 h8
  rv_introT hR
  rv_symT hp stop [206] with [hL, hlim] using [hsa1, hcc']
  · unfold SaPreB TrPre
    refine ⟨⟨rfl, rfl, rfl, bs_slot hC.tO hlim (by decide) (by decide) hX.down.1⟩, rfl, ?_⟩
    rw [next_slot hlim (by decide)]
    unfold bSa
    omega
  · unfold SaPostB SaPost at hret1_16
    obtain ⟨⟨b1, f1, v1⟩, hn1, hl1, hg1⟩ := hret1_16
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hl1
    rw [next_slot hlim (by decide)] at hn1
    have b6 := bs_slot hC.tO hlim (by decide) (by decide) (bs_slot hC.tO hlim (by decide) (by decide)
      (bs_slot hC.tO hlim (by decide) (by decide) (bs_slot hC.tO hlim (by decide) (by decide)
      (bs_slot hC.tO hlim (by decide) (by decide) (bs_slot hC.tO hlim (by decide) (by decide) b1
        (c := 18446744073709549104#64) (v := regs .x14))
        (c := 18446744073709550448#64) (v := regs .x14 + 64#64))
        (c := 18446744073709549088#64) (v := regs .x15 + 18446744073709551612#64))
        (c := 18446744073709550456#64) (v := regs .x15 + 18446744073709551612#64))
        (c := 18446744073709550464#64) (v := m1.getMem (top + 18446744073709549160#64)))
        (c := 18446744073709550472#64) (v := m1.getMem (top + 18446744073709549168#64))
    have hn6 := b6.1.1.1
    have hx6 := b6.1.1.2.1
    have ok1 := vecOk_of v1
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at ok1
    unfold CcPreB CcPre
    refine ⟨⟨rfl, rfl, rfl, (by show 0 < (2#64).toNat; decide), (by show (2#64).toNat ≤ 3; decide),
      fun k hk => ?_, b6⟩, rfl, ?_, ?_⟩
    · have hk2 : k = 0 ∨ k = 1 := by change k < (2#64).toNat at hk; simp only [BitVec.toNat_ofNat] at hk; omega
      rcases hk2 with rfl | rfl
      · simp only [Runtime.ConcatSliceET.sptr, Runtime.ConcatSliceET.slen, Nat.mul_zero, Nat.zero_add]
        rdf
        refine e_sliceT_own hW (m0 := m) (n := regs .x15 + 18446744073709551612#64) ?_ (le_trans hn6 hx6)
          (by rw [slot_eq hlim (by decide)]; omega) (by omega) hn6
        rw [sub4_toNat h4]
        have hs := hC.sI.drop (k := 4) h4
        simp only [Nat.reduceMul] at hs
        exact hs
      · simp only [Runtime.ConcatSliceET.sptr, Runtime.ConcatSliceET.slen, Nat.reduceMul, Nat.reduceAdd]
        rdf
        have hn1 : (env.next m1).toNat ≤ (env.next ((((((MachineState.setMem m1 (top + 18446744073709549104#64)
            (regs .x14)).setMem (top + 18446744073709550448#64) (regs .x14 + 64#64)).setMem
            (top + 18446744073709549088#64) (regs .x15 + 18446744073709551612#64)).setMem
            (top + 18446744073709550456#64) (regs .x15 + 18446744073709551612#64)).setMem
            (top + 18446744073709550464#64) (MachineState.getMem m1 (top + 18446744073709549160#64))).setMem
            (top + 18446744073709550472#64) (MachineState.getMem m1 (top + 18446744073709549168#64)))).toNat := by
          rw [next_slot hlim (by decide), next_slot hlim (by decide), next_slot hlim (by decide),
            next_slot hlim (by decide), next_slot hlim (by decide), next_slot hlim (by decide)]
        refine e_sliceT_vec (c := m1.getMem (top + 18446744073709549152#64)) hW ?_ ?_
        · exact ok1.mono hn1
        · exact hx6
    · simp only [Runtime.ConcatSliceET.lenSum, Runtime.ConcatSliceET.slen, Nat.reduceMul, Nat.reduceAdd,
        Nat.mul_zero, Nat.zero_add, BitVec.add_assoc, BitVec.reduceAdd]
      rdf
      rw [sub4_toNat h4, hl1]
      unfold nK
      omega
    · simp (disch := decide) only [next_slot hlim]
      have := hX.down.2.2.1
      unfold bSa at hn1
      unfold bCc Runtime.ConcatSliceEB.csQ
      omega
  · unfold SaPostB SaPost at hret1_16
    obtain ⟨⟨b1, f1, v1⟩, hn1, hl1, hg1⟩ := hret1_16
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hl1
    rw [next_slot hlim (by decide)] at hn1
    unfold LPostB VPost at hret2_16
    obtain ⟨⟨b2, f2, v2⟩, hn2, hl2, hg2⟩ := hret2_16
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hl2
    have rd2 := fun c h1 h2 => fk_rd (c := c) f2 hlim (by decide) h1 h2
    have rd1 := fun c h1 h2 => fk_rd (c := c) f1 hlim (by decide) h1 h2
    have hn2' : (env.next m1).toNat ≤ (env.next m2).toNat := by
      have := hret2_14.1
      rw [next_slot hlim (by decide), next_slot hlim (by decide), next_slot hlim (by decide),
        next_slot hlim (by decide), next_slot hlim (by decide), next_slot hlim (by decide)] at this
      exact this
    simp (disch := decide) only [next_slot hlim] at hn2
    have hX2 := hX.down.2.1
    have hx0 := hX.down.2.2.1
    refine hnext _ _ ⟨⟨rfl, rfl, rfl, rfl, h4, ?_, ?_, ?_, ?_, ?_, ?_, ?_, v2, b2⟩, ⟨?_, ?_⟩, ?_, hl2⟩
    · rw [rd2 _ (by decide) (by decide)]; rdf
      rw [rd1 _ (by decide) (by decide)]; rdf; exact hX2
    · rw [rd2 _ (by decide) (by decide)]; rdf
      rw [rd1 _ (by decide) (by decide)]; rdf
    · rw [rd2 _ (by decide) (by decide)]; rdf
    · rw [rd2 _ (by decide) (by decide)]; rdf; exact sub4
    · refine VerifyLayerT.vec_keep3 v1 hn2' ?_ ?_ ?_ <;>
        ((try simp only [BitVec.add_assoc, BitVec.reduceAdd]); rw [rd2 _ (by decide) (by decide)]; rdf)
    · show m1.getMem (top + 18446744073709549160#64) = _
      rw [rd2 _ (by decide) (by decide)]; rdf
    · show m1.getMem (top + 18446744073709549168#64) = _
      rw [rd2 _ (by decide) (by decide)]; rdf
    · unfold kB kA bSa at *
      omega
    · rw [hg2]
      simp (disch := decide) only [tag_store hC b1 hlim]
      exact hg1
    · rw [rd2 _ (by decide) (by decide)]; rdf; exact hl1

/-- After the lanes' `eq_kernel` (label 114): `I114`, `XK` within `kD`, the segment's `1` (`sp + 0x60`), the
    point's `n` (`sp + 0x78`), the lanes' `32` (`sp + 0x90`). -/
def I114B (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  I114 env ret top regs m R M ∧ XK env regs m (kD (nK regs)) M ∧
    (M.getMem (top + 18446744073709549168#64)).toNat = 1 ∧
    (M.getMem (top + 18446744073709549192#64)).toNat = nK regs ∧
    (M.getMem (top + 18446744073709549216#64)).toNat = 32

set_option rv_sym.heap true in
/-- **The lanes' challenges and kernel with no abort** (labels 103 to 114): the transcript into `sp + 0x38`,
    `samples(5)` into `sp + 0x560`, `eq_kernel` of them (five coordinates, `32` values) into `sp + 0x80`. -/
theorem p103B (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needS needK : Nat} (hnS : 2544 + needS ≤ need) (hnK : 2544 + needK ≤ need)
    (hsa : SasW env p L.samples.idx needS) (hek : OpenB.EkW env p L.eqKernel.idx needK)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env regs m)
    (hnext : ∀ R M, I114B env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 228, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, J103B env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 206, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, h18, h19, h20, h4, w48, w40, w20, w10, v50, h8, h9, v68, hB⟩, hX, hl60, hl78⟩
  have hlim : env.stackLimit.toNat + 2544 ≤ top.toNat := by omega
  have htop := hW.top_le
  have hsa2 := sa_sealedB (ret := ret) hsa hC.tO hlim htop h16 (s := 18446744073709550448#64) (k := 5)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have hek' := ek_sealedB (ret := ret) hek hC hlim htop h16 (s := 18446744073709549200#64) (k := 5) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  have hR : R .x2 = top + 18446744073709549072#64 ∧ R .x18 = regs .x11 ∧ R .x19 = regs .x15 ∧
    R .x20 = regs .x13 := ⟨h2, h18, h19, h20⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hfk := fit_kH hCB
  have hx1 := hX.1
  have hX := PLift.up (And.intro hB (And.intro w48 (And.intro w40 (And.intro w20 (And.intro w10
    (And.intro v50 (And.intro h8 (And.intro h9 (And.intro v68 (And.intro hX (And.intro hl60 hl78)))))))))))
  clear hB h2 h18 h19 h20 w48 w40 w20 w10 v50 h8 h9 v68 hl60 hl78
  rv_introT hR
  rv_symT hp stop [228] with [hL, hlim] using [hsa2, hek']
  · unfold SaPreB TrPre
    refine ⟨⟨rfl, rfl, rfl, bs_slot hC.tO hlim (by decide) (by decide) hX.down.1⟩, rfl, ?_⟩
    rw [next_slot hlim (by decide)]
    unfold kB kA bSa at hx1
    unfold bSa
    unfold bCc Runtime.ConcatSliceEB.csQ at hx1
    omega
  · unfold SaPostB SaPost at hret1_16
    obtain ⟨⟨b1, f1, v1⟩, hn1, hl1, hg1⟩ := hret1_16
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hl1
    rw [next_slot hlim (by decide)] at hn1
    have ok1 := vecOk_of v1
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at ok1
    have hp1 := VerifyLayerB.vec_placed v1 b1.1.1.2.1 (le_refl _)
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp1
    unfold EkPreB EkPre
    refine ⟨⟨rfl, rfl, e_ekSlice ok1 b1.1.1.2.1, b1⟩, BitVec.eq_of_toNat_eq (by
      show (MachineState.getMem m1 (top + 18446744073709550464#64)).toNat = (5#64).toNat
      rw [hl1]; rfl), ?_, ?_⟩
    · unfold kB kA bSa at hx1
      unfold bSa at hn1
      unfold bCc Runtime.ConcatSliceEB.csQ at hx1
      simp only [Field.ScaledNewB.scaledBudget, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd]
      omega
    · rw [hl1] at hp1
      exact .inr (hp1.resolve_left (by decide))
  · unfold SaPostB SaPost at hret1_16
    obtain ⟨⟨b1, f1, v1⟩, hn1, hl1, hg1⟩ := hret1_16
    rw [next_slot hlim (by decide)] at hn1
    unfold LPostB VPost at hret2_16
    obtain ⟨⟨b2, f2, v2⟩, hn2, hl2, hg2⟩ := hret2_16
    simp only [BitVec.add_assoc, BitVec.reduceAdd, Nat.reducePow] at hl2
    obtain ⟨-, w48, w40, w20, w10, v50, h8, h9, v68, hX0, hl60, hl78⟩ := hX.down
    have rd2 := fun c h1 h2 => fk_rd (c := c) f2 hlim (by decide) h1 h2
    have rd1 := fun c h1 h2 => fk_rd (c := c) f1 hlim (by decide) h1 h2
    have hn2' : (env.next M).toNat ≤ (env.next m2).toNat := by
      have := le_trans hret1_14.1 hret2_14.1
      rw [next_slot hlim (by decide)] at this
      exact this
    have rd : ∀ c : Word, 18446744073709549072 ≤ c.toNat →
        (c.toNat + 8 ≤ 18446744073709549200 ∨ 18446744073709549224 ≤ c.toNat) →
        (c.toNat + 8 ≤ 18446744073709550448 ∨ 18446744073709550472 ≤ c.toNat) → c ≠ 18446744073709549128#64 →
        m2.getMem (top + c) = M.getMem (top + c) := fun c h1 h2 h3 h4 => by
      rw [rd2 _ h1 h2, rd1 _ h1 h3, Transcript.getMem_setMem_off h4]
    refine hnext _ _ ⟨⟨rfl, rfl, rfl, h4, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, v2, b2⟩, ⟨?_, ?_⟩, ?_, ?_, hl2⟩
    · rw [rd _ (by decide) (by decide) (by decide) (by decide)]; exact w40
    · rw [rd2 _ (by decide) (by decide), rd1 _ (by decide) (by decide)]
      exact MachineState.getMem_setMem_eq
    · rw [rd _ (by decide) (by decide) (by decide) (by decide)]; exact w20
    · rw [rd _ (by decide) (by decide) (by decide) (by decide)]; exact w10
    · rw [rd _ (by decide) (by decide) (by decide) (by decide)]; exact w48
    · refine VerifyLayerT.vec_keep3 v50 hn2' ?_ ?_ ?_ <;>
        ((try simp only [BitVec.add_assoc, BitVec.reduceAdd]); exact rd _ (by decide) (by decide) (by decide)
          (by decide))
    · show R .x8 = _
      rw [rd _ (by decide) (by decide) (by decide) (by decide)]; exact h8
    · show R .x9 = _
      rw [rd _ (by decide) (by decide) (by decide) (by decide)]; exact h9
    · refine VerifyLayerT.vec_keep3 v68 hn2' ?_ ?_ ?_ <;>
        ((try simp only [BitVec.add_assoc, BitVec.reduceAdd]); exact rd _ (by decide) (by decide) (by decide)
          (by decide))
    · have h0 := hX0.1
      obtain ⟨-, hkB, -, hkD, -⟩ := k_vals (nK regs) 0
      rw [hkB] at h0
      rw [hkD]
      unfold bSa at hn1
      simp only [Field.ScaledNewB.scaledBudget, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at hn2
      omega
    · rw [hg2, hg1]
    · rw [rd _ (by decide) (by decide) (by decide) (by decide)]; exact hl60
    · rw [rd _ (by decide) (by decide) (by decide) (by decide)]; exact hl78

end Rv64mc.Proof.Keccak.VerifyKeccakB
