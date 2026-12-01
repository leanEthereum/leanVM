/-
  Rv64mc.Proof.MainW.SSb

  `main`'s part `SSbW` (labels 219 to 231), functionally: `MainT.sSb`'s run, one sibling of path `i`. `Input::digest`
  (its functional contract, `inputDigestBS`, stopping the run with fewer than four words left) reads the four words at
  the reader `w0 .. w3`, the input's words `pos` to `pos + 3`, into the result slot `sp + 0xe8`: its bytes are
  `digestBits (digestOf w0 w1 w2 w3)` (`digestAt_of_words`); it moves the reader four words on, the decoder's step
  (`DecodeAt.advance` with `k = 4`, `sbW_step`). `memcpy` (`CopyPostT`) copies the slot's `32` bytes to `s10`, the
  end of the siblings read, so `ArrayAt DigestAt` grows by one. Both calls are sealed as `MainT.SSbCall`'s, with their
  functional posts (`SbDgPostW`, `SbCpPostW`). The digest writes only the reader's words, its result and its stack,
  the copy only `[s10, s10 + 32)` and its stack, so the leaf (below the siblings' buffer, `ISbW`'s last conjunct), the
  digests read before (below `s10`) and `PC` are kept. Then `ISbW … j` or, none left, the decoder's zero-word step and
  `IPsW` (`isbW_next'`, as `MainT.isb_next'` with the snapshots named).

  ## Main definitions

  * `SbDgPostW`, `SbCpPostW`

  ## Main results

  * `sbDgSealedW`, `sbCpSealedW`, `sbW_step`, `isbW_next'`, `sSbW`
-/

import Rv64mc.Proof.MainW.SPaBase
import Rv64mc.Proof.MainW.Content
import Rv64mc.Proof.MainW.Bytes
import Rv64mc.Proof.MainT.SSb
import Rv64mc.Proof.Runtime.InputDigestB

namespace Rv64mc.Proof.MainW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.MainDecode Rv64mc.Spec.Transcript
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile
open Rv64mc.Proof.MainB (DecodeAt spa_word spa_drop)
open Rv64mc.Proof.Runtime.InputDigestT (ReaderB DigestPreT)
open Rv64mc.Proof.Runtime.MemcpyT (MemcpySpecT)
open Rv64mc.Proof.WalkT (Inv Goes offs slots)
open Rv64mc.Proof.MainT (Mem sp Fr PL PA MBuf Grow ISb MCtx SbDgPre SbCpPre rdPtrS rdLenS sbDgOut sbCpOut Fr.keepSR
  PL.keepS Grow.ofKeepS)
open Rv64mc.Gen.Main (Link tmpl)

variable {env : Env}

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-! ## The calls -/

/-- `Input::digest`'s functional postcondition at step 222, sealed: the reader `ReaderB`, four words on (four were
    left), byte `k` of the result slot byte `k % 8` of the word `k / 8` past the reader. -/
@[irreducible] def SbDgPostW (env : Env) (top : Word) (M M' : MachineState) : Prop :=
  ReaderB env (top + 18446744073709551272#64) M' ∧
    M'.getMem (top + 18446744073709551272#64) = M.getMem (top + 18446744073709551272#64) + 32#64 ∧
    M'.getMem (top + 18446744073709551280#64) = M.getMem (top + 18446744073709551280#64) - 4#64 ∧
    4 ≤ (M.getMem (top + 18446744073709551280#64)).toNat ∧
    ∀ k, k < 32 → M'.getByte (top + 18446744073709551432#64 + BitVec.ofNat 64 k) =
      extractByte (M.getMem (M.getMem (top + 18446744073709551272#64) + BitVec.ofNat 64 (8 * (k / 8)))) (k % 8)

/-- **`Input::digest`'s functional contract at step 222**, its stop an abort. -/
theorem sbDgSealedW {p : Lprog (Op Reg) Reg} {j needD : Nat}
    (hdg : HoldsT env p j needD (fun regs m => DigestPreT env regs m ∧ ReaderB env (regs .x11) m)
      (Runtime.InputDigestB.PostW env) Spec.Runtime.DigestOut Runtime.InputDigestB.DigestStop) {top : Word}
    (hlim : env.stackLimit.toNat + 416 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0)
    (hheap : env.heapEnd.toNat = 0x78000000) :
    HoldsT env p j needD (SbDgPre env top) (fun _ M _ M' => SbDgPostW env top M M') DigestOut AbortStop := by
  have hlay := env.layout
  have e432 : (top + 18446744073709551432#64).toNat = top.toNat - 184 := by tn
  have e272 : (top + 18446744073709551272#64).toNat = top.toNat - 344 := by tn
  have esp : (sp top).toNat = top.toNat - 416 := by tn
  refine Isa.TContract.mono hdg (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' M'' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ =>
      ⟨⟨ha, hf, hst, ?_⟩, hc⟩) (fun _ _ _ _ _ _ _ h => h.1)
  · unfold SbDgPre at hcp
    obtain ⟨e2, e10, e11, hRB⟩ := hcp
    have hq := hRB.2.2.2
    rw [rdPtrS, rdLenS] at hq
    refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩, ?_⟩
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
  · have hcp := hpre.1.2.2.2.2.1
    unfold SbDgPre at hcp
    obtain ⟨-, e10, e11, -⟩ := hcp
    obtain ⟨⟨hR, h4, hby, hq, hl, -⟩, -⟩ := hP
    rw [e11] at hR hq hl h4 hby
    rw [rdPtrS] at hq hby
    rw [rdLenS] at hl h4
    rw [e10] at hby
    unfold SbDgPostW
    exact ⟨hR, hq, hl, h4, fun k hk => hby k hk⟩

/-- `memcpy`'s functional postcondition at step 227, sealed: the slot's `32` bytes at `a`. -/
@[irreducible] def SbCpPostW (top a : Word) (M M' : MachineState) : Prop :=
  ∀ k, k < 32 → M'.getByte (a + BitVec.ofNat 64 k) = M.getByte (top + 18446744073709551432#64 + BitVec.ofNat 64 k)

/-- **`memcpy`'s functional contract at step 227**, into the heap. -/
theorem sbCpSealedW {p : Lprog (Op Reg) Reg} {j needM : Nat} (hcp : MemcpySpecT env p j needM) {top a : Word}
    (hlim : env.stackLimit.toNat + 416 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0)
    (hna : 0xa0000000 ≤ env.nextAddr.toNat) (ha1 : 0x10000000 ≤ a.toNat)
    (ha2 : a.toNat + 32 ≤ env.heapEnd.toNat) :
    HoldsT env p j needM (SbCpPre top a) (fun _ M _ M' => SbCpPostW top a M M') CopyOut := by
  have hlay := env.layout
  have e432 : (top + 18446744073709551432#64).toNat = top.toNat - 184 := by tn
  have esp : (sp top).toNat = top.toNat - 416 := by tn
  refine Isa.TContract.mono hcp (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' M'' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ =>
      ⟨⟨ha, hf, hst, ?_⟩, hc⟩) (fun _ _ _ _ _ _ _ h => h)
  · unfold SbCpPre at hcp
    obtain ⟨e2, e10, e11, e12⟩ := hcp
    unfold CopyPreT CopyPre NoWrap OffStack
    rw [e10, e11, e12, e2, e432, esp]
    simp only [BitVec.toNat_ofNat]
    refine ⟨⟨by omega, by omega, fun _ _ => ?_⟩,
      .inr ⟨.inl ⟨ha1, ha2⟩, .inl (by omega), ?_, .inr (by omega)⟩⟩
    · unfold InRange; rw [e432]; omega
    · rw [inWindow_iff, e432]; omega
  · have hcp := hpre.1.2.2.2.2.1
    unfold SbCpPre at hcp
    obtain ⟨-, e10, e11, e12⟩ := hcp
    have h2 := hP.2.1
    rw [e10, e11, e12] at h2
    unfold SbCpPostW
    exact fun k hk => h2 k hk

/-! ## The decoder and the cuts -/

/-- **One sibling read**: the decoder's step on four words, the reader `32` bytes and four words on. -/
theorem sbW_step {words : List Word} {q : Loop} {idx : Nat} {leaf : List K} {j : Nat} {sacc : List Digest}
    {pos : Nat} {ptr len : Word} (h : DecodeAt words (.sib q idx leaf (j + 1) sacc) pos ptr len)
    (h4 : pos + 4 ≤ words.length) :
    DecodeAt words (.sib q idx leaf j (sacc ++ [digestOf words[pos] words[pos + 1] words[pos + 2] words[pos + 3]]))
      (pos + 4) (ptr + 32#64) (len - 4#64) := by
  have h0 : pos < words.length := by omega
  have h1 : pos + 1 < words.length := by omega
  have h2 : pos + 1 + 1 < words.length := by omega
  have h3 : pos + 1 + 1 + 1 < words.length := by omega
  exact h.advance (k := 4) h4 (by
    rw [spa_drop h0, spa_drop h1, spa_drop h2, spa_drop h3]
    simp only [MainDecode.step])

/-- **After one sibling**, as `MainT.isb_next'` with the snapshots named: the digest's bytes at `s10`, appended to the
    siblings read, the decoder one sibling on: `ISbW k i j` or, the counter `0`, `IPsW k i`. -/
theorem isbW_next' {words : List Word} {k i j : Nat} {ret top : Word} {regs R R' : Reg → Word}
    {m M M1 M2 : MachineState} {out1 out2 : Word → Prop} (hI : ISbW words k i (j + 1) env ret top regs m R M)
    (hlim : env.stackLimit.toNat + 416 ≤ top.toNat) (hW : Windows env top m) (hal : top.toNat % 16 = 0)
    (hC : MCtxW env words regs m)
    (hf1 : env.Frame (sp top) out1 M M1)
    (hd1 : ∀ a, out1 a → top.toNat ≤ a.toNat + 344 ∧ a.toNat + 152 < top.toNat ∧
      (a.toNat + 328 < top.toNat ∨ top.toNat ≤ a.toNat + 184))
    (hc1 : M1.code = M.code) (hs1 : env.Static M1) (hR1 : SbDgPostW env top M M1)
    (hf2 : env.Frame (sp top) out2 M1 M2)
    (hd2 : ∀ a, out2 a → (R .x26).toNat ≤ a.toNat ∧ a.toNat < (R .x26).toNat + 32)
    (hc2 : M2.code = M1.code) (hs2 : env.Static M2) (hR2 : SbCpPostW top (R .x26) M1 M2)
    (h2 : R' .x2 = sp top) (h8 : R' .x8 = R .x8) (h9 : R' .x9 = R .x9) (h19 : R' .x19 = R .x19)
    (h20 : R' .x20 = R .x20) (h21 : R' .x21 = R .x21) (h22 : R' .x22 = R .x22)
    (h24 : R' .x24 = R .x24 + 18446744073709551615#64) (h26 : R' .x26 = R .x26 + 32#64) (h27 : R' .x27 = R .x27)
    (h18 : R' .x18 = R .x18) (h23 : R' .x23 = R .x23) (h25 : R' .x25 = R .x25) :
    (R .x24 + 18446744073709551615#64 ≠ 0#64 → ISbW words k i j env ret top regs m R' M2) ∧
      (R .x24 + 18446744073709551615#64 = 0#64 → IPsW words k i env ret top regs m R' M2) := by
  obtain ⟨M0, Mh, Mp, ⟨hF, ⟨hPL, hk, hkph, hi, hin, hD, hGh, hN0h, hPh, hDP, hGp, hQ⟩, hb1, hb2, h24', -, hj,
    h26'⟩, q, idx, leaf, sacc, hHd, ⟨pos, hDA⟩, hx18, hph, hpa, hacc, hpl, hSt, hPhW, hO, hPa, hQW, hWB, hAr, hsl,
    hcap1, hcap2, hLv, hlb⟩ := hI
  have hnm : (env.next m).toNat = 0x20000000 := by rw [hC.1.2.2.2]; rfl
  have hheap : env.heapEnd.toNat = 0x78000000 := by rw [hC.2]; rfl
  unfold SbDgPostW at hR1
  obtain ⟨hR1, r272, r280, h4, hby⟩ := hR1
  unfold SbCpPostW at hR2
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
  have hn2 := hf2.1
  have below1 : ∀ b : Word, b.toNat < (env.next M).toNat → M1.getMem b = M.getMem b := fun b hb =>
    hf1.getMem_below_next hnxM hb fun ho => by have := hd1 b ho; omega
  have hM2 : Mem env ret top regs m M2 := hM1.call slots (by omega) (by omega) hf2 hc2 hs2
    (fun a ha => by have := hd2 a ha; exact .inr (.inl ⟨by omega, by omega⟩))
    fun a h1 h2 => hf2.getMem_above (by omega) (by omega) fun ho => by have := hd2 a ho; omega
  have above2 : ∀ b : Word, top.toNat ≤ b.toNat + 416 → M2.getMem b = M1.getMem b := fun b hb =>
    hf2.getMem_above (by omega) (by omega) fun ho => by have := hd2 b ho; omega
  have keepLo : ∀ b : Word, b.toNat < (env.next M).toNat →
      b.toNat < (R .x26).toNat ∨ (R .x26).toNat + 32 ≤ b.toNat → M2.getMem b = M.getMem b := fun b hb hb' =>
    (hf2.getMem_below_next hnxM1 (by omega) fun ho => by have := hd2 b ho; omega).trans (below1 b hb)
  have frame : ∀ b : Word, top.toNat ≤ b.toNat + 416 → ¬ out1 b → M2.getMem b = M.getMem b := fun b h1 h2 =>
    (above2 b h1).trans (rd1 b (by omega) h2)
  have below : ∀ b : Word, b.toNat < (env.next Mp).toNat → M2.getMem b = M.getMem b := fun b hb =>
    keepLo b (by omega) (.inl (by omega))
  have hR2' : ReaderB env (top + 18446744073709551272#64) M2 :=
    hR1.of_eq (by rw [rdPtrS]; exact above2 _ (by tn)) (by rw [rdLenS]; exact above2 _ (by tn))
  have hF' : Fr env ret top regs m M0 R' M2 := hF.keepSR h2 hM2 (by omega) (by omega) hR2' fun b hb => by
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
  -- the content kept
  have hK : FwK top M M2 := fun b hb => frame b (by omega) fun ho => by have := hd1 b ho; omega
  obtain ⟨hHd', hph', hacc', hSt', hPhW', hO', hQW'⟩ :=
    (show PC env top R M0 Mh M q k from ⟨hHd, hph, hacc, hSt, hPhW, hO, hQW⟩).fwk (R' := R') hK (by omega)
      (by omega) (by omega) h8 h20
  have hx26 : (R .x26).toNat = (R .x27).toNat + 32 * sacc.length := by omega
  have hWB' : WBufW env M2 (R .x21) (R .x23) (R .x22) (leaf.map BF64.toBitVec) := hWB.keep (fun b hb => keepLo b
    (by unfold InRange at hb; have := hWB.2.2.2.2.1; unfold Env.Live at this; omega)
    (.inl (by unfold InRange at hb; omega))) (by omega)
  have hAr' : ArrayAt Layouts.Digest.byteSize DigestAt M2 (R .x27) (sacc.map Model.digestBits) :=
    digests_keep hAr (.inr hs3') (by simp only [List.length_map]; omega) fun b hb => keepLo b
      (by unfold InRange at hb; simp only [List.length_map] at hb; unfold Env.Live at hLv; omega)
      (.inl (by unfold InRange at hb; simp only [List.length_map] at hb; omega))
  -- the decoder and the digest read
  have hlen := hDA.len_toNat
  have hp4 : pos + 4 ≤ words.length := by omega
  have hDA' := sbW_step hDA hp4
  have hq0 : pos < words.length := by omega
  have hq1 : pos + 1 < words.length := by omega
  have hq2 : pos + 2 < words.length := by omega
  have hq3 : pos + 3 < words.length := by omega
  obtain ⟨w0, e0⟩ : ∃ w, words[pos]'hq0 = w := ⟨_, rfl⟩
  obtain ⟨w1, e1⟩ : ∃ w, words[pos + 1]'hq1 = w := ⟨_, rfl⟩
  obtain ⟨w2, e2⟩ : ∃ w, words[pos + 2]'hq2 = w := ⟨_, rfl⟩
  obtain ⟨w3, e3⟩ : ∃ w, words[pos + 3]'hq3 = w := ⟨_, rfl⟩
  rw [e0, e1, e2, e3] at hDA'
  have hw : ∀ c (hc : c < 4), M.getMem (M.getMem (top + 18446744073709551272#64) + BitVec.ofNat 64 (8 * c)) =
      [w0, w1, w2, w3][c]'(by simp only [List.length_cons, List.length_nil]; omega) := fun c hc => by
    rw [spa_word hDA hC.1 hMem (by omega)]
    rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3) with rfl | rfl | rfl | rfl
    · simpa using e0
    · simpa using e1
    · simpa using e2
    · simpa using e3
  have hd1' := digestAt_of_words (M := M1) (a := top + 18446744073709551432#64) (by tn) hw
    (fun k hk => hby k hk)
  have hdig : DigestAt M2 (R .x26)
      (Model.digestBits (digestOf w0 w1 w2 w3)) :=
    ⟨hd1'.1, by rw [hd1'.1]; simp only [Layouts.Digest.byteSize]; omega, fun c hc =>
      (hR2 c (by rw [hd1'.1] at hc; exact hc)).trans (hd1'.2.2 c hc)⟩
  have hAr2 : ArrayAt Layouts.Digest.byteSize DigestAt M2 (R .x27)
      ((sacc ++ [digestOf w0 w1 w2 w3]).map Model.digestBits) := by
    intro c hc
    simp only [List.map_append, List.map_cons, List.map_nil, List.length_append, List.length_map,
      List.length_singleton] at hc ⊢
    rcases Nat.lt_succ_iff_lt_or_eq.1 hc with hc | rfl
    · rw [List.getElem_append_left (by simp only [List.length_map]; exact hc)]
      exact hAr' c (by simp only [List.length_map]; exact hc)
    · have e1 : (sacc.map Model.digestBits ++
          [Model.digestBits (digestOf w0 w1 w2 w3)])[sacc.length]'(by
            simp) = Model.digestBits (digestOf w0 w1 w2 w3) := by simp
      have e2 : R .x27 + BitVec.ofNat 64 (Layouts.Digest.byteSize * sacc.length) = R .x26 :=
        BitVec.eq_of_toNat_eq (by rw [toNat_add_ofNat (by simp only [Layouts.Digest.byteSize]; omega), hx26])
      rw [e1, e2]; exact hdig
  have g272 : M2.getMem (top + 18446744073709551272#64) = M.getMem (top + 18446744073709551272#64) + 32#64 := by
    rw [above2 _ (by tn), r272]
  have g280 : M2.getMem (top + 18446744073709551280#64) = M.getMem (top + 18446744073709551280#64) - 4#64 := by
    rw [above2 _ (by tn), r280]
  have hDW : DW words (.sib q idx leaf j
      (sacc ++ [digestOf w0 w1 w2 w3]))
      (M2.getMem (top + 18446744073709551272#64)) (M2.getMem (top + 18446744073709551280#64)) := by
    rw [g272, g280]; exact ⟨pos + 4, hDA'⟩
  have eL : loQ R' = loQ R := by simp only [loQ, h8, h20]
  have hPa' : PaW env Mp (R' .x8) (loQ R') q.pacc := by rw [h8, eL]; exact hPa
  have ej : (R .x24 + 18446744073709551615#64).toNat = j := by
    rw [BitVec.toNat_add, h24']; simp only [BitVec.toNat_ofNat]; omega
  have hLv' : env.Live M2 (R .x27) (32 * (R .x19).toNat) := by unfold Env.Live at hLv ⊢; omega
  refine ⟨fun hc => ⟨M0, Mh, Mp, ⟨hF', hPA', hb1', hb2', ?_, by rw [h24]; exact hc, by rw [h19]; omega, ?_⟩, q, idx,
    leaf, sacc ++ [digestOf w0 w1 w2 w3], hHd', hDW,
    by rw [h18]; exact hx18, hph', by rw [h20]; exact hpa, hacc', hpl, hSt', hPhW', hO', hPa', hQW',
    by rw [h21, h23, h22]; exact hWB', by rw [h27]; exact hAr2, ?_, by rw [h19, h25]; exact hcap1,
    by rw [h25]; exact hcap2, by rw [h27, h19]; exact hLv', by rw [h22, h19, h21, h27]; exact hlb⟩,
    fun hc => ⟨M0, Mh, Mp, ⟨hF', hPA', hb1', hb2'⟩, q.push idx leaf
      (sacc ++ [digestOf w0 w1 w2 w3]),
      { leafIndex := idx, leaf := leaf,
        path := sacc ++ [digestOf w0 w1 w2 w3] }, hHd', ?_, hph',
      by rw [h20]; exact hpa, hacc', hSt', hPhW', hO', hQW', ⟨q.pacc, rfl, hpl, hPa'⟩, by rw [h18]; exact hx18,
      by rw [h21, h23, h22]; exact hWB', ?_⟩⟩
  · rw [h24, ej]
  · rw [h26, h27, h19, BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  · rw [h19]; simp only [List.length_append, List.length_singleton]; omega
  · have hj0 : j = 0 := by have := congrArg BitVec.toNat hc; rw [ej] at this; simpa using this
    subst hj0
    exact sib0 hDW
  · have hj0 : j = 0 := by have := congrArg BitVec.toNat hc; rw [ej] at this; simpa using this
    subst hj0
    rw [h27, h25, h19]
    exact ⟨hAr2, by simp only [List.length_append, List.length_singleton]; omega, hcap1, hcap2, hLv'⟩

/-- **`SSbW`**: one sibling read and copied, then `ISbW k i j` or `IPsW k i`, or the abort. -/
theorem sSbW (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needD needM : Nat} (hnD : 416 + needD ≤ need) (hnM : 416 + needM ≤ need)
    (hdg : HoldsT env p L.digest.idx needD (fun regs m => DigestPreT env regs m ∧ ReaderB env (regs .x11) m)
      (Runtime.InputDigestB.PostW env) Spec.Runtime.DigestOut Runtime.InputDigestB.DigestStop)
    (hcp : MemcpySpecT env p L.memcpy.idx needM) (words : List Word) : SSbW env words p i need := by
  intro k i' j Q ret top rest regs m hstop hstk hal hW h2 hC houts R M hI
  have gS : Goes env p i Q ret top rest regs m 438 (ISbW words k i' j) := houts (438, ISbW words k i' j) (by simp)
  have gP : Goes env p i Q ret top rest regs m 308 (IPsW words k i') := houts (308, IPsW words k i') (by simp)
  clear houts
  have hlim : env.stackLimit.toNat + 416 ≤ top.toNat := by omega
  have hheap : env.heapEnd.toNat = 0x78000000 := by rw [hC.2]; rfl
  have hlay := env.layout
  have htop := hW.top_le
  obtain ⟨M0, Mh, Mp, ⟨hF, ⟨-, -, -, -, hin, -, -, hN0h, -, -, hGp, hQ⟩, -, hb2, -, -, hj, h26⟩, -⟩ := id hI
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
  have ha8 : (R .x26).toNat % 8 = 0 := by omega
  have hdg' := sbDgSealedW hdg hlim htop hal hheap
  have hcp' := sbCpSealedW hcp (a := R .x26) hlim htop hal hW.nextAddr_ge ha1 ha2
  clear hF hN0h hGp hQ hb2 hj h26 hN0 hGpn hb1' hb2' hb3' hq1 hq2 hin ha1 ha2
  rv_introT hR
  rv_symT hp stop [438, 308] with [hL, hlim] using [hdg', hcp']
  · unfold SbDgPre; exact ⟨rfl, rfl, rfl, hRB⟩
  · exact hret1_14.2.1
  · unfold SbCpPre; exact ⟨rfl, rfl, rfl, rfl⟩
  all_goals
    obtain ⟨hS, hP⟩ := isbW_next' (R' := Tactic.rf (r2 .x0) (r2 .x1) (top + 18446744073709551200#64) (r2 .x3)
      (r2 .x4) (r2 .x5) (r2 .x6) (r2 .x7) (R .x8) (R .x9) (r2 .x10) (r2 .x11) (r2 .x12) (r2 .x13) (r2 .x14)
      (r2 .x15) (r2 .x16) (r2 .x17) (R .x18) (R .x19) (R .x20) (R .x21) (R .x22) (R .x23)
      (R .x24 + 18446744073709551615#64) (R .x25) (R .x26 + 32#64) (R .x27) (r2 .x28) (r2 .x29) (r2 .x30) (r2 .x31))
      hI hlim hW hal hC hret1_14 (fun a ha => sbDgOut (by omega) hal rfl rfl ha) hret1_17 hret1_15 hret1_16 hret2_14
      (fun a ha => sbCpOut ha8 rfl rfl ha) hret2_17 hret2_15 hret2_16 (Tactic.rf_get_x2 ..) (Tactic.rf_get_x8 ..)
      (Tactic.rf_get_x9 ..) (Tactic.rf_get_x19 ..) (Tactic.rf_get_x20 ..) (Tactic.rf_get_x21 ..)
      (Tactic.rf_get_x22 ..) (Tactic.rf_get_x24 ..) (Tactic.rf_get_x26 ..) (Tactic.rf_get_x27 ..)
      (Tactic.rf_get_x18 ..) (Tactic.rf_get_x23 ..) (Tactic.rf_get_x25 ..)
  · exact gS _ _ (hS hc)
  · exact gP _ _ (hP hc)

end Rv64mc.Proof.MainW

/-- info: 'Rv64mc.Proof.MainW.sSbW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.MainW.sSbW
