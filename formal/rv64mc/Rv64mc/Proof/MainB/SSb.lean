/-
  Rv64mc.Proof.MainB.SSb

  `main`'s part `SSbB` with no abort (labels 219 to 231): one sibling of path `i`, as `MainT.sSb`, through the
  no-abort contracts of `Input::digest` (`DigW`) and `memcpy` (`CpW`). The decoder is in the siblings' loop with
  `j + 1` left, so on an input that decodes at least four words are left (`Tracks.sib_le`): `Input::digest`'s
  precondition holds, and its post (`InputDigestPostS`) moves the reader in memory by four words, the decoder's step
  to `j` left (`sb_step`), with `NEXT` kept. The copy's destination `s10` lies in the siblings' buffer, below `NEXT`
  (`Placed`), and it keeps `NEXT` too, so the budget gains the four words' `256` bytes against the `32` of `owe`.
  Both calls are sealed (`SbDgPreB`, `SbDgPostB`, `SbCpPreB`), as `MainT.SSbCall`'s. Then `ISbB … j` or, none left
  (the decoder's step to the paths' loop), `IPsB` (`isbB_next'`, as `MainT.isb_next'` with the same `M0`).

  ## Main definitions

  * `SbDgPreB`, `SbDgPostB`, `SbCpPreB`

  ## Main results

  * `sbDgSealedB`, `sbCpSealedB`, `sb_step`, `isbB_next'`, `sSbB`
-/

import Rv64mc.Proof.MainB.SPaBase
import Rv64mc.Proof.MainT.SSb

namespace Rv64mc.Proof.MainB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.MainDecode
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Rv64mc.Proof.Runtime.InputDigestT (ReaderB DigestPreT)
open Rv64mc.Proof.WalkT (Inv Goes offs slots)
open Rv64mc.Proof.MainT (Mem sp Fr PL PA MBuf Grow ISb MCtx SbDgPre SbCpPre rdPtrS rdLenS sbDgOut sbCpOut Fr.keepSR
  PL.keepS Grow.ofKeepS)
open Rv64mc.Gen.Main (Link tmpl)

variable {env : Env}

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-! ## `Input::digest` at step 222 -/

/-- `Input::digest`'s arguments at step 222 with no abort, sealed: `SbDgPre`, four words left. -/
@[irreducible] def SbDgPreB (env : Env) (top : Word) (r : Reg → Word) (M : MachineState) : Prop :=
  SbDgPre env top r M ∧ 4 ≤ (M.getMem (top + 18446744073709551280#64)).toNat

/-- `Input::digest`'s postcondition at step 222 with no abort, sealed: the reader `ReaderB`, four words on, `NEXT`
    not higher. -/
@[irreducible] def SbDgPostB (env : Env) (top : Word) (M M' : MachineState) : Prop :=
  ReaderB env (top + 18446744073709551272#64) M' ∧
    M'.getMem (top + 18446744073709551272#64) = M.getMem (top + 18446744073709551272#64) + 32#64 ∧
    M'.getMem (top + 18446744073709551280#64) = M.getMem (top + 18446744073709551280#64) - 4#64 ∧
    (env.next M').toNat ≤ (env.next M).toNat

/-- **`Input::digest`'s no-abort contract at step 222.** -/
theorem sbDgSealedB {p : Lprog (Op Reg) Reg} {j needD : Nat} (hdg : DigW env p j needD) {top : Word}
    (hlim : env.stackLimit.toNat + 416 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0)
    (hheap : env.heapEnd.toNat = 0x78000000) :
    HoldsT env p j needD (SbDgPreB env top) (fun _ M _ M' => SbDgPostB env top M M') DigestOut := by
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
    have e11 := hcp.1.2.2.1
    obtain ⟨⟨hR, -, -, hq, hl, -⟩, hn⟩ := hP
    rw [e11] at hR hq hl
    rw [rdPtrS] at hq
    rw [rdLenS] at hl
    unfold SbDgPostB
    exact ⟨hR, hq, hl, by omega⟩

/-! ## `memcpy` at step 227 -/

/-- `memcpy`'s arguments at step 227 with no abort, sealed: `SbCpPre`, the destination's `32` bytes below `NEXT`. -/
@[irreducible] def SbCpPreB (env : Env) (top a : Word) (r : Reg → Word) (M : MachineState) : Prop :=
  SbCpPre top a r M ∧ a.toNat + 32 ≤ (env.next M).toNat

/-- **`memcpy`'s no-abort contract at step 227**, into the heap below `NEXT`: `NEXT` not higher. -/
theorem sbCpSealedB {p : Lprog (Op Reg) Reg} {j needM : Nat} (hcp : CpW env p j needM) {top a : Word}
    (hlim : env.stackLimit.toNat + 416 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0)
    (hna : 0xa0000000 ≤ env.nextAddr.toNat) (ha1 : 0x10000000 ≤ a.toNat)
    (ha2 : a.toNat + 32 ≤ env.heapEnd.toNat) :
    HoldsT env p j needM (SbCpPreB env top a) (fun _ M _ M' => (env.next M').toNat ≤ (env.next M).toNat)
      CopyOut := by
  have hlay := env.layout
  have e432 : (top + 18446744073709551432#64).toNat = top.toNat - 184 := by tn
  have esp : (sp top).toNat = top.toNat - 416 := by tn
  refine Isa.TContract.mono hcp (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' M'' _ ⟨⟨ha, hf, hst, hP⟩, hc⟩ =>
      ⟨⟨ha, hf, hst, by have := hP.2; omega⟩, hc⟩) (fun _ _ _ _ _ _ _ h => h)
  unfold SbCpPreB at hcp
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

/-! ## The decoder and the cuts -/

/-- **One sibling read**: the decoder's step on four words, the reader `32` bytes and four words on. -/
theorem sb_step {words : List Word} {q : Loop} {idx : Nat} {leaf : List K} {j : Nat} {sacc : List Digest}
    {pos : Nat} {ptr len : Word} (hd : decodeInput words ≠ none)
    (h : DecodeAt words (.sib q idx leaf (j + 1) sacc) pos ptr len) :
    pos + 4 ≤ words.length ∧
      ∃ d, DecodeAt words (.sib q idx leaf j (sacc ++ [d])) (pos + 4) (ptr + 32#64) (len - 4#64) := by
  have hs := Tracks.sib_le h.2.2.2.2 hd
  rw [List.length_drop] at hs
  have h0 : pos < words.length := by omega
  have h1 : pos + 1 < words.length := by omega
  have h2 : pos + 1 + 1 < words.length := by omega
  have h3 : pos + 1 + 1 + 1 < words.length := by omega
  exact ⟨by omega, _, h.advance (k := 4) (by omega) (by
    rw [spa_drop h0, spa_drop h1, spa_drop h2, spa_drop h3]
    simp only [MainDecode.step]
    rfl)⟩

/-- **After one sibling**, as `MainT.isb_next'` with the same `M0`: the reader in memory four words on, `NEXT` not
    higher, the decoder one sibling on: `ISbB k i j` or, the counter `0`, `IPsB k i`. -/
theorem isbB_next' {words : List Word} {k i j : Nat} {ret top : Word} {regs R R' : Reg → Word}
    {m M M1 M2 : MachineState} {out1 out2 : Word → Prop} (hI : ISbB words k i (j + 1) env ret top regs m R M)
    (hlim : env.stackLimit.toNat + 416 ≤ top.toNat) (hW : Windows env top m) (hC : MCtxB env words regs m)
    (hf1 : env.Frame (sp top) out1 M M1)
    (hd1 : ∀ a, out1 a → top.toNat ≤ a.toNat + 344 ∧ a.toNat + 152 < top.toNat ∧
      (a.toNat + 328 < top.toNat ∨ top.toNat ≤ a.toNat + 184))
    (hc1 : M1.code = M.code) (hs1 : env.Static M1) (hR1 : SbDgPostB env top M M1)
    (hf2 : env.Frame (sp top) out2 M1 M2)
    (hd2 : ∀ a, out2 a → (R .x26).toNat ≤ a.toNat ∧ a.toNat < (R .x26).toNat + 32)
    (hc2 : M2.code = M1.code) (hs2 : env.Static M2) (hn2 : (env.next M2).toNat ≤ (env.next M1).toNat)
    (h2 : R' .x2 = sp top) (h8 : R' .x8 = R .x8) (h9 : R' .x9 = R .x9) (h19 : R' .x19 = R .x19)
    (h20 : R' .x20 = R .x20) (h21 : R' .x21 = R .x21) (h22 : R' .x22 = R .x22)
    (h24 : R' .x24 = R .x24 + 18446744073709551615#64) (h26 : R' .x26 = R .x26 + 32#64) (h27 : R' .x27 = R .x27) :
    (R .x24 + 18446744073709551615#64 ≠ 0#64 → ISbB words k i j env ret top regs m R' M2) ∧
      (R .x24 + 18446744073709551615#64 = 0#64 → IPsB words k i env ret top regs m R' M2) := by
  obtain ⟨M0, Mh, Mp, ⟨hF, ⟨hPL, hk, hkph, hi, hin, hD, hGh, hN0h, hPh, hDP, hGp, hQ⟩, hb1, hb2, h24', -, hj,
    h26'⟩, hBc, q, idx, leaf, sacc, ⟨pos, hDA, hbud⟩, hph, hpa⟩ := hI
  obtain ⟨hnm, hheap⟩ := hC.mctx.numsS
  unfold SbDgPostB at hR1
  obtain ⟨hR1, r272, r280, hn1'⟩ := hR1
  have hlay := env.layout
  have htop := hW.top_le
  have esp : (sp top).toNat = top.toNat - 416 := by tn
  have hMem := hF.2.1
  have hN0 := hF.2.2.2.2.2.2
  have hnxM : (env.next M).toNat ≤ env.heapEnd.toNat := hMem.1.2.1
  obtain ⟨hQ1, hQ2, hQ3⟩ := hQ.resolve_left (by omega)
  have hGpn := hGp.1
  obtain ⟨hs1', hs2', hs3'⟩ := hb2.resolve_left (by omega)
  obtain ⟨hM1, rd1⟩ := hMem.call_at slots (F := 416) (by decide) hlim esp hf1
    (fun a ha => by have := hd1 a ha; omega) (fun a ha ho => hf1.getMem_above (by omega) (BitVec.le_def.1 ha) ho)
    hc1 hs1
  have hn1 := hf1.1
  have hnxM1 : (env.next M1).toNat ≤ env.heapEnd.toNat := hf1.2.1
  have hn2' := hf2.1
  have below1 : ∀ b : Word, b.toNat < (env.next M).toNat → M1.getMem b = M.getMem b := fun b hb =>
    hf1.getMem_below_next hnxM hb fun ho => by have := hd1 b ho; omega
  have hM2 : Mem env ret top regs m M2 := hM1.call slots (by omega) (by omega) hf2 hc2 hs2
    (fun a ha => by have := hd2 a ha; exact .inr (.inl ⟨by omega, by omega⟩))
    fun a h1 h2 => hf2.getMem_above (by omega) (by omega) fun ho => by have := hd2 a ho; omega
  have above2 : ∀ b : Word, top.toNat ≤ b.toNat + 416 → M2.getMem b = M1.getMem b := fun b hb =>
    hf2.getMem_above (by omega) (by omega) fun ho => by have := hd2 b ho; omega
  have below2 : ∀ b : Word, b.toNat < (env.next Mp).toNat → M2.getMem b = M1.getMem b := fun b hb =>
    hf2.getMem_below_next hnxM1 (by omega) fun ho => by have := hd2 b ho; omega
  have frame : ∀ b : Word, top.toNat ≤ b.toNat + 416 → ¬ out1 b → M2.getMem b = M.getMem b := fun b h1 h2 =>
    (above2 b h1).trans (rd1 b (by omega) h2)
  have below : ∀ b : Word, b.toNat < (env.next Mp).toNat → M2.getMem b = M.getMem b := fun b hb =>
    (below2 b hb).trans (below1 b (by omega))
  have g272 : M2.getMem (top + 18446744073709551272#64) = M.getMem (top + 18446744073709551272#64) + 32#64 := by
    rw [above2 _ (by tn), r272]
  have g280 : M2.getMem (top + 18446744073709551280#64) = M.getMem (top + 18446744073709551280#64) - 4#64 := by
    rw [above2 _ (by tn), r280]
  have hR2 : ReaderB env (top + 18446744073709551272#64) M2 :=
    hR1.of_eq (by rw [rdPtrS]; exact above2 _ (by tn)) (by rw [rdLenS]; exact above2 _ (by tn))
  have hF' : Fr env ret top regs m M0 R' M2 := hF.keepSR h2 hM2 (by omega) (by omega) hR2 fun b hb => by
    rcases hb with hb | hb
    · exact below b (by omega)
    · exact frame b (by omega) fun ho => by have := hd1 b ho; omega
  have hPL' : PL env top M0 M2 :=
    hPL.keepS (by omega) (by omega) fun b h1 h2 => frame b (by omega) fun ho => by have := hd1 b ho; omega
  have g240 : M2.getMem (top + 18446744073709551240#64) = M.getMem (top + 18446744073709551240#64) :=
    frame _ (by tn) fun ho => by
      have := hd1 _ ho
      have : (top + 18446744073709551240#64).toNat = top.toNat - 376 := by tn
      omega
  have g248 : M2.getMem (top + 18446744073709551248#64) = M.getMem (top + 18446744073709551248#64) :=
    frame _ (by tn) fun ho => by
      have := hd1 _ ho
      have : (top + 18446744073709551248#64).toNat = top.toNat - 368 := by tn
      omega
  have g264 : M2.getMem (top + 18446744073709551264#64) = M.getMem (top + 18446744073709551264#64) :=
    frame _ (by tn) fun ho => by
      have := hd1 _ ho
      have : (top + 18446744073709551264#64).toNat = top.toNat - 352 := by tn
      omega
  have hGh' : Grow env Mh M2 := hGh.ofKeepS (by omega) fun b hb => below b (by omega)
  have hGp' : Grow env Mp M2 := hGp.ofKeepS (by omega) fun b hb => below b hb
  have hPA' : PA env top M0 Mh Mp k i R' M2 := by
    refine ⟨hPL', by rw [g264]; exact hk, by rw [g240]; exact hkph, by rw [h9]; exact hi, by rw [h20]; exact hin,
      ?_⟩
    rw [g240, g248, h8, h20]
    exact ⟨hD, hGh', hN0h, hPh, hDP, hGp', .inr ⟨hQ1, hQ2, hQ3⟩⟩
  have hb1' : MBuf env Mp M2 (R' .x21) (8 * (R' .x22).toNat) := by rw [h21, h22]; exact hb1.grow (by omega)
  have hb2' : MBuf env Mp M2 (R' .x27) (32 * (R' .x19).toNat) := by rw [h27, h19]; exact hb2.grow (by omega)
  -- the decoder: four words read, `NEXT` not higher
  obtain ⟨hp4, d, hDA'⟩ := sb_step hC.2.2.1 hDA
  have hDB : DB env words (.sib q idx leaf j (sacc ++ [d])) (M2.getMem (top + 18446744073709551272#64))
      (M2.getMem (top + 18446744073709551280#64)) M2 := by
    rw [g272, g280]
    have := hDA.len_toNat
    have := hDA'.len_toNat
    refine ⟨pos + 4, hDA', ?_⟩
    simp only [owe] at hbud ⊢
    omega
  have hph' : q.phases + 1 + k = (M2.getMem (top + 18446744073709551240#64)).toNat := by rw [g240]; exact hph
  have hpa' : q.paths + 1 + i = (R' .x20).toNat := by rw [h20]; exact hpa
  have ej : (R .x24 + 18446744073709551615#64).toNat = j := by
    rw [BitVec.toNat_add, h24']; simp only [BitVec.toNat_ofNat]; omega
  refine ⟨fun hc => ⟨M0, Mh, Mp, ⟨hF', hPA', hb1', hb2', ?_, by rw [h24]; exact hc, by rw [h19]; omega, ?_⟩, hBc,
    q, idx, leaf, sacc ++ [d], hDB, hph', hpa'⟩, fun hc => ⟨M0, Mh, Mp, ⟨hF', hPA', hb1', hb2'⟩, hBc,
    q.push idx leaf (sacc ++ [d]), ?_, hph', hpa'⟩⟩
  · rw [h24, ej]
  · rw [h26, h27, h19, BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  · have hj0 : j = 0 := by have := congrArg BitVec.toNat hc; rw [ej] at this; simpa using this
    subst hj0
    exact spa_sib0 hDB

/-- **`SSbB`**: one sibling read and copied, then `ISbB k i j` or `IPsB k i`; no abort. -/
theorem sSbB (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needD needM : Nat} (hnD : 416 + needD ≤ need) (hnM : 416 + needM ≤ need)
    (hdg : DigW env p L.digest.idx needD) (hcp : CpW env p L.memcpy.idx needM) (words : List Word) :
    SSbB env words p i need := by
  intro k i' j Q ret top rest regs m hstk hal hW h2 hC houts R M hI
  have gS : Goes env p i Q ret top rest regs m 438 (ISbB words k i' j) := houts (438, ISbB words k i' j) (by simp)
  have gP : Goes env p i Q ret top rest regs m 308 (IPsB words k i') := houts (308, IPsB words k i') (by simp)
  clear houts
  have hlim : env.stackLimit.toNat + 416 ≤ top.toNat := by omega
  obtain ⟨hnm, hheap⟩ := hC.mctx.numsS
  have hlay := env.layout
  have htop := hW.top_le
  obtain ⟨M0, Mh, Mp, ⟨hF, ⟨-, -, -, -, hin, -, -, hN0h, -, -, hGp, hQ⟩, -, hb2, -, -, hj, h26⟩, -, q, idx, leaf,
    sacc, ⟨pos, hDA, -⟩, -, -⟩ := id hI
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
  have hdg' := sbDgSealedB hdg hlim htop hal hheap
  have hcp' := sbCpSealedB hcp (a := R .x26) hlim htop hal hW.nextAddr_ge ha1 ha2
  clear hF hN0h hGp hQ hb2 hj h26 hN0 hGpn hb1' hb2' hb3' hq1 hq2 hin ha1 ha2 hDA
  rv_introT hR
  rv_symT hp stop [438, 308] with [hL, hlim] using [hdg', hcp']
  · unfold SbDgPreB SbDgPre; exact ⟨⟨rfl, rfl, rfl, hRB⟩, h4⟩
  · exact hret1_14.2.1
  · unfold SbCpPreB SbCpPre; exact ⟨⟨rfl, rfl, rfl, rfl⟩, by have := hret1_14.1; omega⟩
  all_goals
    obtain ⟨hS, hP⟩ := isbB_next' (R' := Tactic.rf (r2 .x0) (r2 .x1) (top + 18446744073709551200#64) (r2 .x3)
      (r2 .x4) (r2 .x5) (r2 .x6) (r2 .x7) (R .x8) (R .x9) (r2 .x10) (r2 .x11) (r2 .x12) (r2 .x13) (r2 .x14)
      (r2 .x15) (r2 .x16) (r2 .x17) (R .x18) (R .x19) (R .x20) (R .x21) (R .x22) (R .x23)
      (R .x24 + 18446744073709551615#64) (R .x25) (R .x26 + 32#64) (R .x27) (r2 .x28) (r2 .x29) (r2 .x30) (r2 .x31))
      hI hlim hW hC hret1_14 (fun a ha => sbDgOut (by omega) hal rfl rfl ha) hret1_17 hret1_15 hret1_16 hret2_14
      (fun a ha => sbCpOut ha8 rfl rfl ha) hret2_17 hret2_15 hret2_16 (Tactic.rf_get_x2 ..) (Tactic.rf_get_x8 ..)
      (Tactic.rf_get_x9 ..) (Tactic.rf_get_x19 ..) (Tactic.rf_get_x20 ..) (Tactic.rf_get_x21 ..)
      (Tactic.rf_get_x22 ..) (Tactic.rf_get_x24 ..) (Tactic.rf_get_x26 ..) (Tactic.rf_get_x27 ..)
  · exact gS _ _ (hS hc)
  · exact gP _ _ (hP hc)

end Rv64mc.Proof.MainB

/-- info: 'Rv64mc.Proof.MainB.sSbB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.MainB.sSbB
