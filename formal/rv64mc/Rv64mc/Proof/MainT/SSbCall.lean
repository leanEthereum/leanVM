/-
  Rv64mc.Proof.MainT.SSbCall

  The two calls of `main`'s siblings loop (part `SSb`) behind sealed contracts: `Input::digest` (5) at step 222 reads
  a sibling's digest from the reader at `sp + 0x48` into the result slot `sp + 0xe8` (`sbDgSealed`: the reader kept
  `ReaderB`, writing the reader's two words and the slot, `sbDgOut`); `memcpy` at step 227 copies the slot's `32` bytes
  to the siblings' buffer at `a` (`sbCpSealed`: nothing of the copy is needed, writing `[a, a + 32)`, `sbCpOut`). `Fr`
  across the digest, whose post gives the reader back: `Fr.keepSR`.

  ## Main definitions

  * `SbDgPre`, `SbDgPost`, `SbCpPre`

  ## Main results

  * `sbDgOut`, `sbDgSealed`, `sbCpOut`, `sbCpSealed`, `Fr.keepSR`
-/

import Rv64mc.Proof.MainT.SPsBase
import Rv64mc.Proof.Runtime.MemcpyT

namespace Rv64mc.Proof.MainT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.InputDigestT (ReaderB InputDigestBSpecT DigestPreT)
open Rv64mc.Proof.Runtime.MemcpyT (MemcpySpecT)
open Rv64mc.Proof.WalkT (BcT offs slots)

variable {env : Env}

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

theorem rdPtrS (top : Word) : inputPtrAt (top + 18446744073709551272#64) = top + 18446744073709551272#64 := by
  simp [inputPtrAt]

theorem rdLenS (top : Word) : inputLenAt (top + 18446744073709551272#64) = top + 18446744073709551280#64 := by
  simp only [inputLenAt, Layouts.Input.f0, Layouts.SliceE.len]; rw [BitVec.add_assoc]; rfl

/-! ## `Input::digest` at step 222 -/

/-- `Input::digest`'s arguments at step 222, sealed: the stack pointer, the slot `sp + 0xe8`, the reader `sp + 0x48`
    `ReaderB`. -/
@[irreducible] def SbDgPre (env : Env) (top : Word) (r : Reg → Word) (M : MachineState) : Prop :=
  r .x2 = sp top ∧ r .x10 = top + 18446744073709551432#64 ∧ r .x11 = top + 18446744073709551272#64 ∧
    ReaderB env (top + 18446744073709551272#64) M

/-- `Input::digest`'s postcondition at step 222, sealed: the reader `ReaderB`. -/
@[irreducible] def SbDgPost (env : Env) (top : Word) (M : MachineState) : Prop :=
  ReaderB env (top + 18446744073709551272#64) M

/-- What `Input::digest` may write at step 222: the reader's two words `[sp + 0x48, sp + 0x58)` and the slot
    `[sp + 0xe8, sp + 0x108)`. -/
theorem sbDgOut {top : Word} {r : Reg → Word} {M : MachineState} {a : Word} (htop : 416 ≤ top.toNat)
    (hal : top.toNat % 16 = 0) (e10 : r .x10 = top + 18446744073709551432#64)
    (e11 : r .x11 = top + 18446744073709551272#64) (h : DigestOut r M a) :
    top.toNat ≤ a.toNat + 344 ∧ a.toNat + 152 < top.toNat ∧
      (a.toNat + 328 < top.toNat ∨ top.toNat ≤ a.toNat + 184) := by
  have e432 : (top + 18446744073709551432#64).toNat = top.toNat - 184 := by tn
  have e272 : (top + 18446744073709551272#64).toNat = top.toNat - 344 := by tn
  have e280 : (top + 18446744073709551280#64).toNat = top.toNat - 336 := by tn
  unfold DigestOut InRange at h
  rw [e10, e11, toNat_alignToDword, e432, rdPtrS, rdLenS] at h
  simp only [Layouts.Digest.byteSize] at h
  rcases h with h | h | h
  · omega
  · rw [h, e272]; omega
  · rw [h, e280]; omega

/-- **`Input::digest`'s contract at step 222**: the reader kept `ReaderB`. -/
theorem sbDgSealed {p : Lprog (Op Reg) Reg} {j needD : Nat} (hdg : InputDigestBSpecT env p j needD) {top : Word}
    (hlim : env.stackLimit.toNat + 416 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0)
    (hheap : env.heapEnd.toNat = 0x78000000) :
    HoldsT env p j needD (SbDgPre env top) (fun _ _ _ M' => SbDgPost env top M') DigestOut AbortStop := by
  have hlay := env.layout
  have e432 : (top + 18446744073709551432#64).toNat = top.toNat - 184 := by tn
  have e272 : (top + 18446744073709551272#64).toNat = top.toNat - 344 := by tn
  have esp : (sp top).toNat = top.toNat - 416 := by tn
  refine Isa.TContract.mono hdg (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' M'' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ =>
      ⟨⟨ha, hf, hst, ?_⟩, hc⟩) (fun _ _ _ _ _ _ _ h => h)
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
    have hP' : ReaderB env (r .x11) M'' := hP
    rw [hcp.2.2.1] at hP'
    unfold SbDgPost
    exact hP'

/-! ## `memcpy` at step 227 -/

/-- `memcpy`'s arguments at step 227, sealed: the stack pointer, `a` from the slot `sp + 0xe8`, `32` bytes. -/
@[irreducible] def SbCpPre (top a : Word) (r : Reg → Word) (_M : MachineState) : Prop :=
  r .x2 = sp top ∧ r .x10 = a ∧ r .x11 = top + 18446744073709551432#64 ∧ r .x12 = 32#64

/-- What `memcpy` may write at step 227: `[a, a + 32)`, `a` 8-byte aligned. -/
theorem sbCpOut {a : Word} {r : Reg → Word} {M : MachineState} {b : Word} (ha : a.toNat % 8 = 0)
    (e10 : r .x10 = a) (e12 : r .x12 = 32#64) (h : CopyOut r M b) : a.toNat ≤ b.toNat ∧ b.toNat < a.toNat + 32 := by
  unfold CopyOut DwordsOf InRange at h
  rw [e10, e12, toNat_alignToDword] at h
  simp only [BitVec.toNat_ofNat] at h
  omega

/-- **`memcpy`'s contract at step 227**, into the heap: nothing of the copy is needed. -/
theorem sbCpSealed {p : Lprog (Op Reg) Reg} {j needM : Nat} (hcp : MemcpySpecT env p j needM) {top a : Word}
    (hlim : env.stackLimit.toNat + 416 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0)
    (hna : 0xa0000000 ≤ env.nextAddr.toNat) (ha1 : 0x10000000 ≤ a.toNat)
    (ha2 : a.toNat + 32 ≤ env.heapEnd.toNat) :
    HoldsT env p j needM (SbCpPre top a) (fun _ _ _ _ => True) CopyOut := by
  have hlay := env.layout
  have e432 : (top + 18446744073709551432#64).toNat = top.toNat - 184 := by tn
  have esp : (sp top).toNat = top.toNat - 416 := by tn
  refine Isa.TContract.mono hcp (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' M'' _ ⟨⟨ha, hf, hst, _⟩, hc⟩ =>
      ⟨⟨ha, hf, hst, trivial⟩, hc⟩) (fun _ _ _ _ _ _ _ h => h)
  unfold SbCpPre at hcp
  obtain ⟨e2, e10, e11, e12⟩ := hcp
  unfold CopyPreT CopyPre NoWrap OffStack
  rw [e10, e11, e12, e2, e432, esp]
  simp only [BitVec.toNat_ofNat]
  refine ⟨⟨by omega, by omega, fun _ _ => ?_⟩,
    .inr ⟨.inl ⟨ha1, ha2⟩, .inl (by omega), ?_, .inr (by omega)⟩⟩
  · unfold InRange; rw [e432]; omega
  · rw [inWindow_iff, e432]; omega

/-- **`Fr` across a call that gives the reader back**: the saved slots, `NEXT` not lower, `ReaderB` of the reader, the
    words below `M0`'s `NEXT` and the bytecode's `[sp + 0x58, sp + 0x98)` kept. -/
theorem Fr.keepSR {ret top : Word} {regs R R' : Reg → Word} {m M0 M X : MachineState}
    (h : Fr env ret top regs m M0 R M) (h2 : R' .x2 = sp top) (hM : Mem env ret top regs m X)
    (hn : (env.next M).toNat ≤ (env.next X).toNat) (htop : 416 ≤ top.toNat)
    (hR : ReaderB env (top + 18446744073709551272#64) X)
    (hk : ∀ b : Word, b.toNat < (env.next M0).toNat ∨
        (top.toNat ≤ b.toNat + 328 ∧ b.toNat + 264 < top.toNat) →
      X.getMem b = M.getMem b) :
    Fr env ret top regs m M0 R' X := by
  obtain ⟨-, -, -, hBc, hG, hBy, hN⟩ := h
  have e288 : (top + 18446744073709551288#64).toNat = top.toNat - 328 := by tn
  refine ⟨h2, hM, hR, hBc, hG.ofKeepS hn fun b hb => hk b (.inl hb), fun b h1 h2 => ?_, hN⟩
  rw [hk b (.inr (by omega))]
  exact hBy b h1 h2

end Rv64mc.Proof.MainT
