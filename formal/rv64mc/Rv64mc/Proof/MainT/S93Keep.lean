/-
  Rv64mc.Proof.MainT.S93Keep

  What the parts `S93` and `SPh` keep of `Fr` (`Cuts.lean`): across a store into `main`'s frame outside the
  bytecode's `64` bytes (the reader's two words given `ReaderB` of the new memory), across a callee writing at most
  the result slot at `sp + 0xe8`, and what the guest crate's `try_allocate_in` (`TryAllocRv64Post`) gives on `Ok`:
  a buffer `main` allocated (`MBuf`).

  ## Main results

  * `fr_frame_store`, `readerB_setMem`, `fr_call`, `mbuf_of_post`, `ta_cap`, `ta_ptr`
-/

import Rv64mc.Proof.MainT.Cuts
import Rv64mc.Proof.Runtime.TryAllocateInT

namespace Rv64mc.Proof.MainT.K93

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Proof.MainT
open Rv64mc.Proof.WalkT (slots)

variable {env : Env}

theorem e272 {top : Word} (h : 416 ≤ top.toNat) : (top + 18446744073709551272#64).toNat = top.toNat - 344 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem e288 {top : Word} (h : 416 ≤ top.toNat) : (top + 18446744073709551288#64).toNat = top.toNat - 328 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

/-- The reader's two words' addresses. -/
theorem reader_at {top : Word} (h : 416 ≤ top.toNat) :
    (inputPtrAt (top + 18446744073709551272#64)).toNat = top.toNat - 344 ∧
      (inputLenAt (top + 18446744073709551272#64)).toNat = top.toNat - 336 := by
  have e1 : inputPtrAt (top + 18446744073709551272#64) = top + 18446744073709551272#64 := by simp [inputPtrAt]
  have e2 : inputLenAt (top + 18446744073709551272#64) = top + 18446744073709551272#64 + 8#64 := by
    simp [inputLenAt]
  rw [e1, e2]
  refine ⟨e272 h, ?_⟩
  rw [BitVec.toNat_add, e272 h, BitVec.toNat_ofNat]; omega

/-- **`ReaderB` across a store** apart from the reader's two words. -/
theorem readerB_setMem {top b v : Word} {M : MachineState} (h : Runtime.InputDigestT.ReaderB env
    (top + 18446744073709551272#64) M) (ht : 416 ≤ top.toNat)
    (hb : b.toNat + 8 ≤ top.toNat - 344 ∨ top.toNat - 328 ≤ b.toNat) :
    Runtime.InputDigestT.ReaderB env (top + 18446744073709551272#64) (M.setMem b v) := by
  obtain ⟨e1, e2⟩ := reader_at ht
  exact h.of_eq (MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)))
    (MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)))

/-- **`Fr` across a store into the frame** below the saved slots, apart from the bytecode's `64` bytes, the reader
    `ReaderB` after it. -/
theorem fr_frame_store {ret top : Word} {regs : Reg → Word} {m M0 M : MachineState} {R R' : Reg → Word} {b v : Word}
    (h : Fr env ret top regs m M0 R M) (hR : R' .x2 = sp top) (hlim : env.stackLimit.toNat + 416 ≤ top.toNat)
    (hb1 : top.toNat - 416 ≤ b.toNat) (hb2 : b.toNat + 112 ≤ top.toNat)
    (hbc : b.toNat + 8 ≤ top.toNat - 328 ∨ top.toNat - 264 ≤ b.toNat)
    (hrd : Runtime.InputDigestT.ReaderB env (top + 18446744073709551272#64) (M.setMem b v)) :
    Fr env ret top regs m M0 R' (M.setMem b v) ∧ env.next (M.setMem b v) = env.next M := by
  obtain ⟨-, hM, -, hBc, hG, hk, h0⟩ := h
  obtain ⟨hM', hn⟩ := hM.slot slots (F := 416) hlim hb1 hb2
  have hnx : (env.next M0).toNat ≤ env.heapEnd.toNat := hG.1.trans hM.1.2.1
  have e := e288 (by omega : 416 ≤ top.toNat)
  refine ⟨⟨hR, hM', hrd, hBc, hG.setMem_stack hnx (by omega), fun c h1 h2 => ?_, h0⟩, hn⟩
  rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
  exact hk c h1 h2

/-- **`Fr` across a callee** from `sp`, writing of `main`'s frame at most `out`, within the result slot's `64`
    bytes at `sp + 0xe8`. -/
theorem fr_call {ret top : Word} {regs : Reg → Word} {m M0 M X : MachineState} {R R' : Reg → Word}
    {out : Word → Prop} (h : Fr env ret top regs m M0 R M) (hR : R' .x2 = sp top)
    (hlim : env.stackLimit.toNat + 416 ≤ top.toNat) (hf : env.Frame (sp top) out M X)
    (hout : ∀ a, out a → top.toNat - 184 ≤ a.toNat ∧ a.toNat < top.toNat - 120)
    (hk : ∀ a : Word, sp top ≤ a → ¬ out a → X.getMem a = M.getMem a) (hc : X.code = M.code)
    (hst : env.Static X) : Fr env ret top regs m M0 R' X := by
  obtain ⟨-, hM, hRB, hBc, hG, hkb, h0⟩ := h
  have hlay := env.layout
  have esp : (sp top).toNat = top.toNat - 416 := by
    simp only [sp]; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  obtain ⟨hM', rd⟩ := hM.call_at slots (F := 416) (by decide) hlim esp hf
    (fun a ha => by have := hout a ha; omega) hk hc hst
  have hnx : (env.next M0).toNat ≤ env.heapEnd.toNat := hG.1.trans hM.1.2.1
  obtain ⟨r1, r2⟩ := reader_at (by omega : 416 ≤ top.toNat)
  have e := e288 (by omega : 416 ≤ top.toNat)
  refine ⟨hR, hM', hRB.of_eq (rd _ (by omega) fun ho => by have := hout _ ho; omega)
    (rd _ (by omega) fun ho => by have := hout _ ho; omega), hBc,
    hG.frame hf hnx fun a ha => by have := hout a ha; omega, fun c h1 h2 => ?_, h0⟩
  rw [rd c (by omega) fun ho => by have := hout _ ho; omega]
  exact hkb c h1 h2

theorem ta_cap (o : Word) : taCapAt o = o + 8#64 := rfl

theorem ta_ptr (o : Word) : taPtrAt o = o + 16#64 := rfl

/-- **`try_allocate_in`'s `Ok`**: its buffer one `main` allocated after any memory `B` no later than the call's,
    of the bytes asked for. -/
theorem mbuf_of_post {regs R : Reg → Word} {M X B : MachineState} (hp : TryAllocRv64Post env regs M R X)
    (ht : X.getMem (regs .x10) = 0#64) (hB : (env.next B).toNat ≤ (env.next M).toNat) :
    MBuf env B X (X.getMem (regs .x10 + 16#64)) ((regs .x11).toNat * (regs .x13).toNat) := by
  rcases (hp ht).2 with ⟨h0, -⟩ | ⟨-, -, ⟨hf1, hf2⟩, hal⟩
  · exact .inl h0
  · exact .inr ⟨hB.trans hf1, hf2, hal⟩

end Rv64mc.Proof.MainT.K93
