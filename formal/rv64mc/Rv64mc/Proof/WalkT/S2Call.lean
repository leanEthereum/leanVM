/-
  Rv64mc.Proof.WalkT.S2Call

  `S2`'s calls behind sealed contracts, and what its stores keep. `memcpy` at step 89 copies the `Layout`'s last 168
  bytes from the slot `sp + 0x2c0` to `sp + 0x218` (`cpSealed`: its words, `CpPost`); `Digest::from_halves` at step
  116 writes the root at `sp + 0x380` (`fhSealed`); `read_ood` at step 121 writes the slot and the transcript
  (`roSealed`: the transcript kept, the point a `Vec<E>` unless `Err`). A store into the frame below the slots and
  apart from the transcript keeps `BaseM` (`BaseM.slot`); the three stores after the copy and the copy move the
  `Layout` (`moved`, then `LayW.move`).

  ## Main definitions

  * `CpPre`, `CpPost`, `FhPre`, `RoPre`, `RoPost`

  ## Main results

  * `cpOut`, `cpSealed`, `fhOut`, `fhSealed`, `roOut`, `roSealed`, `BaseM.slot`, `moved`, `LayW.set_out`,
    `LayW.out2`, `LayW.out3`, `tOut`, `LayS.keep`, `stk_of`, `ld4`, `ld_goals`
-/

import Rv64mc.Proof.WalkT.S1
import Rv64mc.Proof.WalkT.S2Lay
import Rv64mc.Proof.Runtime.MemcpyT
import Rv64mc.Proof.Hash.DigestFromHalvesT
import Rv64mc.Proof.Whir.ReadOodT
import Rv64mc.Proof.Transcript.Bytes

namespace Rv64mc.Proof.WalkT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Proof.Runtime.MemcpyT (MemcpySpecT)
open Rv64mc.Proof.Transcript.TranscriptReprT

variable {env : Env}

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-! ## `memcpy` at step 89 -/

/-- `memcpy`'s arguments at step 89, sealed: the stack pointer, `sp + 0x218` from `sp + 0x2d8`, `168` bytes, the
    memory `M1`. -/
@[irreducible] def CpPre (top : Word) (M1 : MachineState) (r : Reg → Word) (M' : MachineState) : Prop :=
  r .x2 = sp top ∧ r .x10 = top + 18446744073709550888#64 ∧ r .x11 = top + 18446744073709551080#64 ∧
    r .x12 = 168#64 ∧ M' = M1

/-- `memcpy`'s postcondition at step 89, sealed: the words from `24` to `192` of `sp + 0x200` those of the slot
    `sp + 0x2c0` in `M1`. -/
@[irreducible] def CpPost (top : Word) (M1 : MachineState) (_r : Reg → Word) (_M : MachineState)
    (_r' : Reg → Word) (M' : MachineState) : Prop :=
  ∀ c : Word, 24 ≤ c.toNat → c.toNat + 8 ≤ 192 → c.toNat % 8 = 0 →
    M'.getMem (top + 18446744073709550864#64 + c) = M1.getMem (top + 18446744073709551056#64 + c)

/-- What `memcpy` may write at step 89: `[sp + 0x218, sp + 0x2c0)`. -/
theorem cpOut {top : Word} {r : Reg → Word} {M : MachineState} {a : Word} (hlim : 1264 ≤ top.toNat)
    (hal : top.toNat % 16 = 0) (e10 : r .x10 = top + 18446744073709550888#64) (e12 : r .x12 = 168#64)
    (h : CopyOut r M a) : top.toNat ≤ a.toNat + 728 ∧ a.toNat + 560 ≤ top.toNat := by
  have e : (top + 18446744073709550888#64).toNat = top.toNat - 728 := by tn
  unfold CopyOut DwordsOf InRange at h
  rw [e10, e12, toNat_alignToDword, e] at h
  simp only [BitVec.toNat_ofNat] at h
  omega

/-- **`memcpy`'s contract at step 89.** -/
theorem cpSealed {p : Lprog (Op Reg) Reg} {j needM : Nat} (hcp : MemcpySpecT env p j needM) {top : Word}
    {M1 : MachineState} (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000)
    (hal : top.toNat % 16 = 0) (hna : 0xa0000000 ≤ env.nextAddr.toNat) :
    HoldsT env p j needM (CpPre top M1) (CpPost top M1) CopyOut := by
  have hlay := env.layout
  have e1 : (top + 18446744073709550888#64).toNat = top.toNat - 728 := by tn
  have e2 : (top + 18446744073709551080#64).toNat = top.toNat - 536 := by tn
  have esp : (sp top).toNat = top.toNat - 1264 := by tn
  refine Isa.TContract.mono hcp (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' M'' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ =>
      ⟨⟨ha, hf, hst, ?_⟩, hc⟩) (fun _ _ _ _ _ _ _ h => h)
  · unfold CpPre at hcp
    obtain ⟨e2', e10, e11, e12, rfl⟩ := hcp
    unfold CopyPreT CopyPre NoWrap
    rw [e10, e11, e12, e2', e1, e2]
    simp only [BitVec.toNat_ofNat, OffStack, esp, e1, e2]
    refine ⟨⟨by omega, by omega, fun _ _ => ?_⟩, .inr ⟨.inr ⟨by omega, by omega⟩, ?_, ?_, ?_⟩⟩
    · unfold InRange; rw [e1, e2]; omega
    · omega
    · rw [inWindow_iff, e2]; omega
    · omega
  · have hcp := hpre.1.2.2.2.2.1
    unfold CpPre at hcp
    obtain ⟨e2', e10, e11, e12, rfl⟩ := hcp
    obtain ⟨-, hby, -⟩ := hP
    rw [e10, e11, e12] at hby
    unfold CpPost
    intro c c1 c2 c3
    have ec : (top + 18446744073709550864#64 + c).toNat = top.toNat - 752 + c.toNat := by
      rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have es : (top + 18446744073709551056#64 + c).toNat = top.toNat - 560 + c.toNat := by
      rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    refine Transcript.getMem_of_bytes (by rw [ec]; omega) (by rw [es]; omega) fun k hk => ?_
    have := hby (c.toNat - 24 + k) (by simp only [BitVec.toNat_ofNat]; omega)
    have a1 : top + 18446744073709550864#64 + c + BitVec.ofNat 64 k =
        top + 18446744073709550888#64 + BitVec.ofNat 64 (c.toNat - 24 + k) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, ec, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, e1]; omega
    have a2 : top + 18446744073709551056#64 + c + BitVec.ofNat 64 k =
        top + 18446744073709551080#64 + BitVec.ofNat 64 (c.toNat - 24 + k) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, es, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, e2]; omega
    rw [a1, a2]; exact this

/-! ## `Digest::from_halves` at step 116 -/

/-- `from_halves`' arguments at step 116, sealed: the stack pointer, the root's slot `sp + 0x380`. -/
@[irreducible] def FhPre (top : Word) (r : Reg → Word) (_M' : MachineState) : Prop :=
  r .x2 = sp top ∧ r .x10 = top + 18446744073709551248#64

/-- What `from_halves` may write at step 116: `[sp + 0x380, sp + 0x3a0)`. -/
theorem fhOut {top : Word} {r : Reg → Word} {M : MachineState} {a : Word} (hlim : 1264 ≤ top.toNat)
    (hal : top.toNat % 16 = 0) (e10 : r .x10 = top + 18446744073709551248#64)
    (h : Spec.Hash.DigestFromHalves.Out r M a) : top.toNat ≤ a.toNat + 368 ∧ a.toNat + 336 ≤ top.toNat := by
  have e : (top + 18446744073709551248#64).toNat = top.toNat - 368 := by tn
  unfold Spec.Hash.DigestFromHalves.Out DwordsOf InRange at h
  rw [e10, toNat_alignToDword, e] at h
  simp only [Layouts.Digest.byteSize] at h
  omega

/-- **`from_halves`' contract at step 116**: nothing of its result is needed. -/
theorem fhSealed {p : Lprog (Op Reg) Reg} {j needF : Nat} (hfh : Hash.DigestFromHalvesT.specT env p j needF)
    {top : Word} (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000)
    (hal : top.toNat % 16 = 0) :
    HoldsT env p j needF (FhPre top) (fun _ _ _ _ => True) Spec.Hash.DigestFromHalves.Out (Stop := AbortStop) := by
  have hlay := env.layout
  have e : (top + 18446744073709551248#64).toNat = top.toNat - 368 := by tn
  refine Isa.TContract.mono hfh (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' M'' _ ⟨⟨ha, hf, hst, _⟩, hc⟩ =>
      ⟨⟨ha, hf, hst, trivial⟩, hc⟩) (fun _ _ _ _ _ _ _ h => h.elim)
  unfold FhPre at hcp
  obtain ⟨e2', e10⟩ := hcp
  have esp : (sp top).toNat = top.toNat - 1264 := by tn
  unfold Hash.DigestFromHalvesT.PreT Spec.Hash.DigestFromHalves.Pre Env.Owned
  rw [e10, e2', toNat_alignToDword, e, esp]
  simp only [Layouts.Digest.byteSize]
  exact ⟨⟨.inr (by omega), by omega⟩, .inr ⟨by omega, by omega⟩⟩

/-! ## `read_ood` at step 121 -/

/-- `read_ood`'s arguments at step 121, sealed: the stack pointer, the slot, the transcript, the memory `M1`. -/
@[irreducible] def RoPre (top : Word) (M1 : MachineState) (r : Reg → Word) (M' : MachineState) : Prop :=
  r .x2 = sp top ∧ r .x10 = (top + 18446744073709551056#64) ∧ r .x11 = tr top ∧ M' = M1

/-- `read_ood`'s postcondition at step 121, sealed: the transcript kept `TranscriptAtT` and owned, its proof's
    address kept, the slot a `Vec<E>` unless `Err`. -/
@[irreducible] def RoPost (env : Env) (top : Word) (M1 : MachineState) (_r : Reg → Word) (_M : MachineState)
    (_r' : Reg → Word) (M' : MachineState) : Prop :=
  TranscriptAtT env M' (tr top) ∧ OwnedT env M' (sp top) (tr top) ∧
    M'.getMem (tr top + 328#64) = M1.getMem (tr top + 328#64) ∧
    (M'.getMem (top + 18446744073709551056#64) ≠ 18446744073709551615#64 →
      VecT env M' (top + 18446744073709551056#64) 16)

/-- What `read_ood` may write at step 121: the slot (40 bytes) and the transcript. -/
theorem roOut {top : Word} {r : Reg → Word} {M : MachineState} {a : Word} (hlim : 1264 ≤ top.toNat)
    (e10 : r .x10 = top + 18446744073709551056#64) (e11 : r .x11 = tr top)
    (h : Spec.Whir.Transcript.TOut Layouts.ResultVecEE.byteSize r M a) :
    top.toNat ≤ a.toNat + 1112 ∧ a.toNat + 520 ≤ top.toNat := by
  have es : (top + 18446744073709551056#64).toNat = top.toNat - 560 := by tn
  have et : (tr top).toNat = top.toNat - 1112 := by tn
  unfold Spec.Whir.Transcript.TOut NextScalar.Out InRange at h
  rw [e10, e11] at h
  simp only [Layouts.ResultVecEE.byteSize, Layouts.Sponge.byteSize, Layouts.Transcript.stream_offset] at h
  rcases h with h | h | h
  · omega
  · omega
  · rw [h, toNat_add_ofNat (by omega)]; omega

/-- **`read_ood`'s contract at step 121**, from the transcript in the memory `M1` the call sees. -/
theorem roSealed {p : Lprog (Op Reg) Reg} {j needR : Nat} (hro : Whir.ReadOodT.specT env p j needR)
    {top : Word} {M1 : MachineState}
    (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0)
    (hT : TranscriptAtT env M1 (tr top)) (hO : OwnedT env M1 (sp top) (tr top))
    (hpO : env.Owned M1 top (M1.getMem (tr top + 328#64)) Layouts.Proof.byteSize) :
    HoldsT env p j needR (RoPre top M1) (RoPost env top M1)
      (Spec.Whir.Transcript.TOut Layouts.ResultVecEE.byteSize) (Stop := AbortStop) := by
  have hlay := env.layout
  have es : (top + 18446744073709551056#64).toNat = top.toNat - 560 := by tn
  have etr : (tr top).toNat = top.toNat - 1112 := by tn
  have esp : (sp top).toNat = top.toNat - 1264 := by tn
  refine Isa.TContract.mono hro (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' M'' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ =>
      ⟨⟨ha, hf, hst, ?_⟩, hc⟩) (fun _ _ _ _ _ _ _ h => h)
  · unfold RoPre at hcp
    obtain ⟨e2, e10, e11, rfl⟩ := hcp
    simp only [Layouts.Proof.byteSize] at hpO
    unfold Whir.ReadOodT.PreT
    rw [e10, e11, e2]
    simp only [Layouts.ResultVecEE.byteSize, Layouts.Transcript.byteSize]
    refine ⟨hT, hO, .inr ⟨by omega, by omega⟩, by rw [es]; omega, ⟨.inr (by omega), by omega⟩,
      .inr (by omega), ?_⟩
    unfold Apart; simp only [Layouts.Proof.byteSize]; rcases hpO.1 with h | h <;> omega
  · have hcp := hpre.1.2.2.2.2.1
    unfold RoPre at hcp
    obtain ⟨e2, e10, e11, rfl⟩ := hcp
    obtain ⟨h1, h2, h3, h4⟩ := hP
    unfold RoPost
    unfold Whir.ReadOodT.OkVec at h4
    rw [e10, e11, e2] at *
    exact ⟨h1, h2, h3, h4⟩

/-! ## Stores into the frame, the `Layout` moved -/

/-- **A store into the frame** below the slots and apart from the transcript keeps `BaseM`, and agrees. -/
theorem BaseM.slot {ret top a v : Word} {regs : Reg → Word} {m X : MachineState}
    (hB : BaseM env ret top regs m X) (hpO : env.Owned X top (regs .x13) Layouts.Proof.byteSize)
    (hlo : top.toNat ≤ a.toNat + 1264) (hhi : a.toNat + 112 ≤ top.toNat)
    (htr : top.toNat ≤ a.toNat + 752 ∨ a.toNat + 1120 ≤ top.toNat)
    (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) :
    BaseM env ret top regs m (X.setMem a v) ∧ Agree env top X (X.setMem a v) := by
  have hlay := env.layout
  have hnX : (env.next X).toNat ≤ env.heapEnd.toNat := hB.1.1.2.1
  obtain ⟨hM, -⟩ := hB.1.slot (K := 104) (F := 1264) (a := a) (v := v) slots hlim (by omega) (by omega)
  have hA : Agree env top X (X.setMem a v) :=
    Agree.rfl'.setMem (by omega) (by omega) fun h => by rw [h] at hlo hhi; omega
  exact ⟨hB.keep hM hpO hA (by omega) fun b h1 h2 =>
    MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), hA⟩

/-- **The `Layout`'s words moved**: after the copy of its last 168 bytes and three stores of its first three words
    from the slot `sp + 0x2c0`, the 24 words at `sp + 0x200` are the slot's. -/
theorem moved {top : Word} {M M1 : MachineState} (hlim : 1264 ≤ top.toNat) (hal : top.toNat % 16 = 0)
    (hcp : ∀ c : Word, 24 ≤ c.toNat → c.toNat + 8 ≤ 192 → c.toNat % 8 = 0 →
      M1.getMem (top + 18446744073709550864#64 + c) = M.getMem (top + 18446744073709551056#64 + c)) :
    ∀ c : Word, c.toNat + 8 ≤ 192 → c.toNat % 8 = 0 →
      (((M1.setMem (top + 18446744073709550864#64) (M.getMem (top + 18446744073709551056#64))).setMem
        (top + 18446744073709550872#64) (M.getMem (top + 18446744073709551064#64))).setMem
        (top + 18446744073709550880#64) (M.getMem (top + 18446744073709551072#64))).getMem
        (top + 18446744073709550864#64 + c) = M.getMem (top + 18446744073709551056#64 + c) := by
  intro c c1 c2
  have ec : (top + 18446744073709550864#64 + c).toNat = top.toNat - 752 + c.toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e0 : (top + 18446744073709550864#64).toNat = top.toNat - 752 := by tn
  have e8 : (top + 18446744073709550872#64).toNat = top.toNat - 744 := by tn
  have e16 : (top + 18446744073709550880#64).toNat = top.toNat - 736 := by tn
  have hc : c = 0#64 ∨ c = 8#64 ∨ c = 16#64 ∨ 24 ≤ c.toNat := by
    by_cases h24 : 24 ≤ c.toNat
    · exact .inr (.inr (.inr h24))
    · have : c.toNat = 0 ∨ c.toNat = 8 ∨ c.toNat = 16 := by omega
      rcases this with h | h | h
      · exact .inl (BitVec.eq_of_toNat_eq h)
      · exact .inr (.inl (BitVec.eq_of_toNat_eq h))
      · exact .inr (.inr (.inl (BitVec.eq_of_toNat_eq h)))
  rcases hc with rfl | rfl | rfl | h24
  · simp only [BitVec.add_zero]
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), MachineState.getMem_setMem_eq]
  · simp only [BitVec.add_assoc, BitVec.reduceAdd]
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), MachineState.getMem_setMem_eq]
  · simp only [BitVec.add_assoc, BitVec.reduceAdd, MachineState.getMem_setMem_eq]
  · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
    exact hcp c h24 c1 c2

/-- **A store into the result** (at or above `top`) keeps a `Layout` below `top`, and `NEXT`. -/
theorem LayW.set_out {X : MachineState} {top a bc lm r v : Word} {nh : Nat} (h : LayW env X a bc lm nh)
    (hr : top.toNat ≤ r.toNat) (ha : a.toNat + 192 ≤ top.toNat) (hnx : (env.next X).toNat ≤ env.heapEnd.toNat)
    (hlim : env.stackLimit.toNat ≤ top.toNat) :
    LayW env (X.setMem r v) a bc lm nh ∧ env.next (X.setMem r v) = env.next X := by
  have hlay := env.layout
  have hn : env.next (X.setMem r v) = env.next X := Tactic.next_setMem (Tactic.ne_of_toNat (by omega))
  refine ⟨h.keep (by rw [hn]) (fun b hb => MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)))
    (fun b _ hb => MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))) (by omega), hn⟩

/-- **Two stores into the result** keep a `Layout` below `top`. -/
theorem LayW.out2 {X : MachineState} {top a bc lm r v0 v1 : Word} {nh : Nat} (h : LayW env X a bc lm nh)
    (hr : top.toNat ≤ r.toNat) (hr' : r.toNat + 80 ≤ 0xc0000000) (ha : a.toNat + 192 ≤ top.toNat)
    (hnx : (env.next X).toNat ≤ env.heapEnd.toNat) (hlim : env.stackLimit.toNat ≤ top.toNat) :
    LayW env ((X.setMem r v0).setMem (r + 8#64) v1) a bc lm nh := by
  obtain ⟨l1, n1⟩ := h.set_out (r := r) (v := v0) hr ha hnx hlim
  exact (l1.set_out (r := r + 8#64) (v := v1) (by rw [toNat_add_ofNat (by omega)]; omega) ha (by rw [n1]; exact hnx)
    hlim).1

/-- **Three stores into the result** keep a `Layout` below `top`. -/
theorem LayW.out3 {X : MachineState} {top a bc lm r v0 v1 v2 : Word} {nh : Nat} (h : LayW env X a bc lm nh)
    (hr : top.toNat ≤ r.toNat) (hr' : r.toNat + 80 ≤ 0xc0000000) (ha : a.toNat + 192 ≤ top.toNat)
    (hnx : (env.next X).toNat ≤ env.heapEnd.toNat) (hlim : env.stackLimit.toNat ≤ top.toNat) :
    LayW env (((X.setMem r v0).setMem (r + 8#64) v1).setMem (r + 16#64) v2) a bc lm nh := by
  obtain ⟨l1, n1⟩ := h.set_out (r := r) (v := v0) hr ha hnx hlim
  obtain ⟨l2, n2⟩ := l1.set_out (r := r + 8#64) (v := v1) (by rw [toNat_add_ofNat (by omega)]; omega) ha
    (by rw [n1]; exact hnx) hlim
  exact (l2.set_out (r := r + 16#64) (v := v2) (by rw [toNat_add_ofNat (by omega)]; omega) ha
    (by rw [n2, n1]; exact hnx) hlim).1

/-- What `next_scalars` or `read_ood` may write at `walk`'s calls: the transcript's first `336` bytes and its stream
    offset, or the slot's first `n` bytes, `n ≤ 40`. -/
theorem tOut {top : Word} {r : Reg → Word} {M : MachineState} {a : Word} {n : Nat} (hn : n ≤ 40)
    (hlim : 1264 ≤ top.toNat) (e10 : r .x10 = top + 18446744073709551056#64) (e11 : r .x11 = tr top)
    (h : NextScalar.Out n r M a) :
    (top.toNat ≤ a.toNat + 1112 ∧ a.toNat + 752 < top.toNat) ∨
      (top.toNat ≤ a.toNat + 560 ∧ a.toNat + 520 < top.toNat) := by
  have es : (top + 18446744073709551056#64).toNat = top.toNat - 560 := by tn
  have et : (tr top).toNat = top.toNat - 1112 := by tn
  unfold NextScalar.Out InRange at h
  rw [e10, e11] at h
  simp only [Layouts.Sponge.byteSize, Layouts.Transcript.stream_offset] at h
  rcases h with h | h | h
  · omega
  · omega
  · rw [h, toNat_add_ofNat (by omega)]; omega

/-- **`LayS` kept** by an agreeing memory keeping the `Layout`'s 192 bytes at `sp + 0x200`. -/
theorem LayS.keep {top : Word} {regs : Reg → Word} {M X : MachineState} (h : LayS env top regs M)
    (hA : Agree env top M X) (hlim : 1264 ≤ top.toNat)
    (hs : ∀ b : Word, top.toNat ≤ b.toNat + 752 → b.toNat + 560 < top.toNat → X.getMem b = M.getMem b) :
    LayS env top regs X := by
  obtain ⟨⟨lm, hl⟩, h1, h2⟩ := h
  have e : (top + 18446744073709550864#64).toNat = top.toNat - 752 := by tn
  have k : X.getMem (top + 18446744073709551032#64) = M.getMem (top + 18446744073709551032#64) :=
    hs _ (by tn) (by tn)
  exact ⟨⟨lm, hl.keep hA.next hA.below (fun b h1 h2 => hs b (by omega) (by omega)) (by omega)⟩, by rw [k]; exact h1,
    by rw [k]; exact h2⟩

/-- `log_memory - 16 < 15`: `stack_log` from `16` to `30`. -/
theorem stk_of {v : Word} (h : v + 18446744073709551600#64 < 15#64) : 16 ≤ v.toNat ∧ v.toNat ≤ 30 := by bv_omega

/-- A word `8 k`, `k < 4`, of a `Vec<E>` of at least two elements, in a window and aligned. -/
theorem ld4 {M m : MachineState} {a top : Word} (hv : VecT env M a 16)
    (hn : (env.next M).toNat ≤ env.heapEnd.toNat) (h2 : 2 ≤ (vecLen M a).toNat) (hW : Windows env top m) (k : Nat)
    (hk : k < 4) : inWindow (vecPtr M a + BitVec.ofNat 64 (8 * k)) 8 = true ∧
      (vecPtr M a + BitVec.ofNat 64 (8 * k)).toNat % 8 = 0 := by
  obtain ⟨hb, hl, -⟩ := Layout.FormReprT.vecT_buf hv
  have hw := hb.inWin hn
  rcases hb with hb | ⟨-, -, ha⟩
  · omega
  rcases hw with hw | hw
  · omega
  have hlt := hw
  unfold InWin at hlt
  have e : (vecPtr M a + BitVec.ofNat 64 (8 * k)).toNat = (vecPtr M a).toNat + 8 * k :=
    toNat_add_ofNat (by have := env.layout; omega)
  exact ⟨(hw.sub (x := vecPtr M a + BitVec.ofNat 64 (8 * k)) (w := 8) (by rw [e]; omega)
    (by rw [e]; omega)).inWindow hW, by rw [e]; omega⟩

/-- The four words steps 110 to 113 load from the vector `next_scalars(2)` left at the slot, once its tag and length
    checks have passed. -/
theorem ld_goals {M m : MachineState} {top : Word}
    (hV : M.getMem (top + 18446744073709551056#64) ≠ 18446744073709551615#64 →
      VecT env M (top + 18446744073709551056#64) 16)
    (hn : (env.next M).toNat ≤ env.heapEnd.toNat) (hW : Windows env top m)
    (c1 : ¬ M.getMem (top + 18446744073709551056#64) = 18446744073709551615#64)
    (c2 : ¬ M.getMem (top + 18446744073709551072#64) = 1#64)
    (c3 : ¬ M.getMem (top + 18446744073709551072#64) = 0#64) :
    inWindow (M.getMem (top + 18446744073709551064#64)) 8 = true ∧
    (M.getMem (top + 18446744073709551064#64)).toNat % 8 = 0 ∧
    inWindow (M.getMem (top + 18446744073709551064#64) + 8#64) 8 = true ∧
    (M.getMem (top + 18446744073709551064#64) + 8#64).toNat % 8 = 0 ∧
    inWindow (M.getMem (top + 18446744073709551064#64) + 16#64) 8 = true ∧
    (M.getMem (top + 18446744073709551064#64) + 16#64).toNat % 8 = 0 ∧
    inWindow (M.getMem (top + 18446744073709551064#64) + 24#64) 8 = true ∧
    (M.getMem (top + 18446744073709551064#64) + 24#64).toNat % 8 = 0 := by
  have hv := hV c1
  obtain ⟨-, -, -, pe, le⟩ := Runtime.SavedT.hdr_at top 18446744073709551056#64 M
  simp only [BitVec.reduceAdd] at pe le
  have h2 : 2 ≤ (vecLen M (top + 18446744073709551056#64)).toNat := by
    rw [le]
    have e1 : (M.getMem (top + 18446744073709551072#64)).toNat ≠ 1 := fun h =>
      c2 (BitVec.eq_of_toNat_eq (by rw [h]; rfl))
    have e0 : (M.getMem (top + 18446744073709551072#64)).toNat ≠ 0 := fun h =>
      c3 (BitVec.eq_of_toNat_eq (by rw [h]; rfl))
    omega
  have L := fun k hk => ld4 hv hn h2 hW k hk
  rw [pe] at L
  have L0 := L 0 (by omega)
  simp only [Nat.mul_zero, BitVec.add_zero] at L0
  exact ⟨L0.1, L0.2, (L 1 (by omega)).1, (L 1 (by omega)).2, (L 2 (by omega)).1, (L 2 (by omega)).2,
    (L 3 (by omega)).1, (L 3 (by omega)).2⟩

end Rv64mc.Proof.WalkT
