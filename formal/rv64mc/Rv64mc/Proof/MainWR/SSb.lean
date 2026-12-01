/-
  Rv64mc.Proof.MainWR.SSb

  `main`'s combined part `SSbWR` (labels 219 to 231): one sibling, `MainT.sSb`'s run with `Input::digest` called by
  its no-abort contract `MainB.DigW` and `memcpy` by `MainB.CpW`, whose postconditions hold both `MainW.sSbW`'s
  (`SbDgPostW`: the digest's bytes; `SbCpPostW`: the copy) and `MainB.sSbB`'s (`SbDgPostB`, `NEXT` not higher), sealed
  together (`sbDgSealedWR`, `sbCpSealedWR`); each end cut closing the `MainW` half by `MainW.isbW_next'` and the
  `MainB` half by `MainB.isbB_next'`.

  ## Main definitions

  * `SbDgPostWR`, `SbCpPostWR`

  ## Main results

  * `sbDgSealedWR`, `sbCpSealedWR`, `sSbWR`
-/

import Rv64mc.Proof.MainWR.Defs
import Rv64mc.Proof.MainW.SSb
import Rv64mc.Proof.MainB.SSb

namespace Rv64mc.Proof.MainWR

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.MainDecode
open Rv64mc.Proof.Runtime.InputDigestT (ReaderB DigestPreT)
open Rv64mc.Proof.WalkT (Inv Goes offs slots)
open Rv64mc.Proof.MainT (Mem sp Fr PL PA MBuf Grow ISb MCtx SbDgPre SbCpPre rdPtrS rdLenS sbDgOut sbCpOut)
open Rv64mc.Proof.MainB (DigW CpW SbDgPreB SbDgPostB SbCpPreB isbB_next')
open Rv64mc.Proof.MainW (SbDgPostW SbCpPostW isbW_next')
open Rv64mc.Gen.Main (Link tmpl)

variable {env : Env}

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- `Input::digest`'s postcondition at step 222 for both halves, sealed. -/
@[irreducible] def SbDgPostWR (env : Env) (top : Word) (M M' : MachineState) : Prop :=
  SbDgPostW env top M M' ∧ SbDgPostB env top M M'

theorem SbDgPostWR.w {top : Word} {M M' : MachineState} (h : SbDgPostWR env top M M') : SbDgPostW env top M M' := by
  unfold SbDgPostWR at h; exact h.1

theorem SbDgPostWR.b {top : Word} {M M' : MachineState} (h : SbDgPostWR env top M M') : SbDgPostB env top M M' := by
  unfold SbDgPostWR at h; exact h.2

/-- `memcpy`'s postcondition at step 227 for both halves, sealed. -/
@[irreducible] def SbCpPostWR (env : Env) (top a : Word) (M M' : MachineState) : Prop :=
  SbCpPostW top a M M' ∧ (env.next M').toNat ≤ (env.next M).toNat

theorem SbCpPostWR.w {top a : Word} {M M' : MachineState} (h : SbCpPostWR env top a M M') : SbCpPostW top a M M' := by
  unfold SbCpPostWR at h; exact h.1

theorem SbCpPostWR.b {top a : Word} {M M' : MachineState} (h : SbCpPostWR env top a M M') :
    (env.next M').toNat ≤ (env.next M).toNat := by
  unfold SbCpPostWR at h; exact h.2

/-- **`Input::digest`'s contract at step 222 for both halves**, with no abort. -/
theorem sbDgSealedWR {p : Lprog (Op Reg) Reg} {j needD : Nat} (hdg : DigW env p j needD) {top : Word}
    (hlim : env.stackLimit.toNat + 416 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0)
    (hheap : env.heapEnd.toNat = 0x78000000) :
    HoldsT env p j needD (SbDgPreB env top) (fun _ M _ M' => SbDgPostWR env top M M') DigestOut := by
  have hlay := env.layout
  have e432 : (top + 18446744073709551432#64).toNat = top.toNat - 184 := by tn
  have e272 : (top + 18446744073709551272#64).toNat = top.toNat - 344 := by tn
  have esp : (sp top).toNat = top.toNat - 416 := by tn
  refine Isa.TContract.mono hdg (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' M'' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ =>
      ⟨⟨ha, hf, hst, ?_⟩, hc⟩) (fun _ _ _ _ _ _ _ h => h)
  · unfold SbDgPreB at hcp
    obtain ⟨hcp, h4⟩ := hcp
    unfold SbDgPre at hcp
    obtain ⟨e2, e10, e11, hRB⟩ := hcp
    have hq := hRB.2.2.2
    rw [rdPtrS, rdLenS] at hq
    refine ⟨⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩, ?_⟩, ?_⟩
    · rw [e11, e272]; omega
    · rw [e11, e272]; simp only [Layouts.Input.byteSize]; omega
    · rw [e2, e10, esp, e432]; omega
    · rw [e10, e432]; simp only [Layouts.Digest.byteSize]; omega
    · intro b h1 h2
      unfold InRange at h1 h2
      rw [e11, e272] at h1
      rw [e10, toNat_alignToDword, e432] at h2
      simp only [Layouts.Input.byteSize, Layouts.Digest.byteSize] at h1 h2
      omega
    · rw [e11, rdPtrS]; omega
    · rw [e10]; exact .inr ⟨by rw [e432]; omega, by rw [e432]; simp only [Layouts.Digest.byteSize]; omega⟩
    · rw [e2, e11, esp, e272]; omega
    · rw [e11]; exact hRB.1
    · rw [e11]; exact hRB
    · rw [e11, rdLenS]; exact h4
  · have hcp := hpre.1.2.2.2.2.1
    unfold SbDgPreB SbDgPre at hcp
    have e10 := hcp.1.2.1
    have e11 := hcp.1.2.2.1
    obtain ⟨⟨hR, h4, hby, hq, hl, -⟩, hn⟩ := hP
    rw [e11] at hR hq hl h4 hby
    rw [rdPtrS] at hq hby
    rw [rdLenS] at hl h4
    rw [e10] at hby
    unfold SbDgPostWR SbDgPostW SbDgPostB
    exact ⟨⟨hR, hq, hl, h4, fun k hk => hby k hk⟩, hR, hq, hl, by omega⟩

/-- **`memcpy`'s contract at step 227 for both halves**, into the heap below `NEXT`. -/
theorem sbCpSealedWR {p : Lprog (Op Reg) Reg} {j needM : Nat} (hcp : CpW env p j needM) {top a : Word}
    (hlim : env.stackLimit.toNat + 416 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0)
    (hna : 0xa0000000 ≤ env.nextAddr.toNat) (ha1 : 0x10000000 ≤ a.toNat)
    (ha2 : a.toNat + 32 ≤ env.heapEnd.toNat) :
    HoldsT env p j needM (SbCpPreB env top a) (fun _ M _ M' => SbCpPostWR env top a M M') CopyOut := by
  have hlay := env.layout
  have e432 : (top + 18446744073709551432#64).toNat = top.toNat - 184 := by tn
  have esp : (sp top).toNat = top.toNat - 416 := by tn
  refine Isa.TContract.mono hcp (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' M'' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ =>
      ⟨⟨ha, hf, hst, ?_⟩, hc⟩) (fun _ _ _ _ _ _ _ h => h)
  · unfold SbCpPreB at hcp
    obtain ⟨hcp, hpl⟩ := hcp
    unfold SbCpPre at hcp
    obtain ⟨e2, e10, e11, e12⟩ := hcp
    refine ⟨?_, .inr (by rw [e10, e12]; exact .inl hpl)⟩
    unfold CopyPreT CopyPre NoWrap OffStack
    rw [e10, e11, e12, e2, e432, esp]
    simp only [BitVec.toNat_ofNat]
    refine ⟨⟨by omega, by omega, fun _ _ => ?_⟩,
      .inr ⟨.inl ⟨ha1, ha2⟩, .inl (by omega), ?_, .inr (by omega)⟩⟩
    · unfold InRange; rw [e432]; omega
    · rw [inWindow_iff, e432]; omega
  · have hcp := hpre.1.2.2.2.2.1
    unfold SbCpPreB SbCpPre at hcp
    obtain ⟨⟨-, e10, e11, e12⟩, -⟩ := hcp
    have h2 := hP.1.2.1
    rw [e10, e11, e12] at h2
    unfold SbCpPostWR SbCpPostW
    exact ⟨fun k hk => h2 k hk, by have := hP.2; omega⟩

/-- **`SSbWR`**: one sibling read and copied, then `ISbWR k i j` or, the last, `IPsWR k i`; no abort. -/
theorem sSbWR (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needD needM : Nat} (hnD : 416 + needD ≤ need) (hnM : 416 + needM ≤ need)
    (hdg : DigW env p L.digest.idx needD) (hcp : CpW env p L.memcpy.idx needM) (words : List Word) :
    SSbWR env words p i need := by
  intro k i' j Q ret top rest regs m hstk hal hW h2 hC houts R M hI
  have gS : Goes env p i Q ret top rest regs m 438 (ISbWR words k i' j) := houts (438, ISbWR words k i' j) (by simp)
  have gP : Goes env p i Q ret top rest regs m 308 (IPsWR words k i') := houts (308, IPsWR words k i') (by simp)
  clear houts
  have hlim : env.stackLimit.toNat + 416 ≤ top.toNat := by omega
  obtain ⟨hnm, hheap⟩ := hC.mctx.numsS
  have hCW := hC.mctxW
  have hlay := env.layout
  have htop := hW.top_le
  obtain ⟨hIW, hIB⟩ := hI
  obtain ⟨M0, Mh, Mp, ⟨hF, ⟨-, -, -, -, hin, -, -, hN0h, -, -, hGp, hQ⟩, -, hb2, -, -, hj, h26⟩, -, q, idx, leaf,
    sacc, ⟨pos, hDA, -⟩, -, -⟩ := id hIB
  have hR : R .x2 = top + 18446744073709551200#64 := hF.1
  have hRB : ReaderB env (top + 18446744073709551272#64) M := hF.2.2.1
  have hMem := hF.2.1
  have hst : env.Static M := hMem.2.2.1
  have hnxM : (env.next M).toNat ≤ env.heapEnd.toNat := hMem.1.2.1
  have esp : (top + 18446744073709551200#64).toNat = top.toNat - 416 := by tn
  have hW' : Windows env (top + 18446744073709551200#64) M := (hW.after hMem.2.1 hMem.1.1).callee (by omega)
  have hN0 := hF.2.2.2.2.2.2
  have hGpn := hGp.1
  obtain ⟨hq1, hq2, -⟩ := hQ.resolve_left (by omega)
  obtain ⟨hb1', hb2', hb3'⟩ := hb2.resolve_left (by omega)
  have ha1 : 0x10000000 ≤ (R .x26).toNat := by omega
  have ha2 : (R .x26).toNat + 32 ≤ env.heapEnd.toNat := by omega
  have ha3 : (R .x26).toNat + 32 ≤ (env.next M).toNat := by omega
  have ha8 : (R .x26).toNat % 8 = 0 := by omega
  -- four words left in the reader
  have h4 : 4 ≤ (M.getMem (top + 18446744073709551280#64)).toNat := by
    have hs := Tracks.sib_le hDA.2.2.2.2 hC.2.2.1
    rw [List.length_drop] at hs
    rw [hDA.len_toNat]; omega
  have hdg' := sbDgSealedWR hdg hlim htop hal hheap
  have hcp' := sbCpSealedWR hcp (a := R .x26) hlim htop hal hW.nextAddr_ge ha1 ha2
  clear hF hN0h hGp hQ hb2 hj h26 hN0 hGpn hb1' hb2' hb3' hq1 hq2 hin ha1 ha2 hDA
  rv_introT hR
  rv_symT hp stop [438, 308] with [hL, hlim] using [hdg', hcp']
  · unfold SbDgPreB SbDgPre; exact ⟨⟨rfl, rfl, rfl, hRB⟩, h4⟩
  · exact hret1_14.2.1
  · unfold SbCpPreB SbCpPre; exact ⟨⟨rfl, rfl, rfl, rfl⟩, by have := hret1_14.1; omega⟩
  all_goals
    obtain ⟨hS, hP⟩ := isbW_next' (R' := Tactic.rf (r2 .x0) (r2 .x1) (top + 18446744073709551200#64) (r2 .x3)
      (r2 .x4) (r2 .x5) (r2 .x6) (r2 .x7) (R .x8) (R .x9) (r2 .x10) (r2 .x11) (r2 .x12) (r2 .x13) (r2 .x14)
      (r2 .x15) (r2 .x16) (r2 .x17) (R .x18) (R .x19) (R .x20) (R .x21) (R .x22) (R .x23)
      (R .x24 + 18446744073709551615#64) (R .x25) (R .x26 + 32#64) (R .x27) (r2 .x28) (r2 .x29) (r2 .x30) (r2 .x31))
      hIW hlim hW hal hCW hret1_14 (fun a ha => sbDgOut (by omega) hal rfl rfl ha) hret1_17 hret1_15 hret1_16.w
      hret2_14 (fun a ha => sbCpOut ha8 rfl rfl ha) hret2_17 hret2_15 hret2_16.w (Tactic.rf_get_x2 ..)
      (Tactic.rf_get_x8 ..) (Tactic.rf_get_x9 ..) (Tactic.rf_get_x19 ..) (Tactic.rf_get_x20 ..)
      (Tactic.rf_get_x21 ..) (Tactic.rf_get_x22 ..) (Tactic.rf_get_x24 ..) (Tactic.rf_get_x26 ..)
      (Tactic.rf_get_x27 ..) (Tactic.rf_get_x18 ..) (Tactic.rf_get_x23 ..) (Tactic.rf_get_x25 ..)
    obtain ⟨hSB, hPB⟩ := isbB_next' (R' := Tactic.rf (r2 .x0) (r2 .x1) (top + 18446744073709551200#64) (r2 .x3)
      (r2 .x4) (r2 .x5) (r2 .x6) (r2 .x7) (R .x8) (R .x9) (r2 .x10) (r2 .x11) (r2 .x12) (r2 .x13) (r2 .x14)
      (r2 .x15) (r2 .x16) (r2 .x17) (R .x18) (R .x19) (R .x20) (R .x21) (R .x22) (R .x23)
      (R .x24 + 18446744073709551615#64) (R .x25) (R .x26 + 32#64) (R .x27) (r2 .x28) (r2 .x29) (r2 .x30) (r2 .x31))
      hIB hlim hW hC hret1_14 (fun a ha => sbDgOut (by omega) hal rfl rfl ha) hret1_17 hret1_15 hret1_16.b
      hret2_14 (fun a ha => sbCpOut ha8 rfl rfl ha) hret2_17 hret2_15 hret2_16.b (Tactic.rf_get_x2 ..)
      (Tactic.rf_get_x8 ..) (Tactic.rf_get_x9 ..) (Tactic.rf_get_x19 ..) (Tactic.rf_get_x20 ..)
      (Tactic.rf_get_x21 ..) (Tactic.rf_get_x22 ..) (Tactic.rf_get_x24 ..) (Tactic.rf_get_x26 ..)
      (Tactic.rf_get_x27 ..)
  · exact gS _ _ ⟨hS hc, hSB hc⟩
  · exact gP _ _ ⟨hP hc, hPB hc⟩

end Rv64mc.Proof.MainWR

/-- info: 'Rv64mc.Proof.MainWR.sbDgSealedWR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.MainWR.sbDgSealedWR

/-- info: 'Rv64mc.Proof.MainWR.sbCpSealedWR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.MainWR.sbCpSealedWR

/-- info: 'Rv64mc.Proof.MainWR.sSbWR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.MainWR.sSbWR
