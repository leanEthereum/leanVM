/-
  Rv64mc.Proof.MainT.S28A

  `main`'s part `S28` up to label 47: `Bytecode::new`'s result checked (the error niche returns `1`), then the
  `Bytecode`'s eight words moved from the result slot `sp + 0xe8` to `sp + 0x58`. Label 47 (`I47`) is cut so that the
  rest of the part (`S28B`) starts from the memory once the bytecode was moved, the `M0` of `Fr`.

  ## Main definitions

  * `I47`

  ## Main results

  * `mem_slot`, `st1`, `bcT_move`, `s28a`
-/

import Rv64mc.Proof.MainT.Cuts
import Rv64mc.Proof.WalkT.S2Lay

namespace Rv64mc.Proof.MainT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT)
open Rv64mc.Proof.Runtime.VecHdrT (vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Bytecode.BlocksReprT (BlocksT)
open Rv64mc.Proof.WalkT (Inv Goes offs slots BcT)
open Rv64mc.Gen.Main (Link tmpl)

variable {env : Env}

/-- **`Mem` across a store into `main`'s frame** below the saved slots, `NEXT` kept. -/
theorem mem_slot {ret top c v : Word} {regs : Reg → Word} {m M : MachineState} (h : Mem env ret top regs m M)
    (hlim : env.stackLimit.toNat + 416 ≤ top.toNat) (hc : 2 ^ 64 - 416 ≤ c.toNat ∧ c.toNat ≤ 2 ^ 64 - 112) :
    Mem env ret top regs m (M.setMem (top + c) v) ∧ env.next (M.setMem (top + c) v) = env.next M := by
  have e := Runtime.SavedT.slot_toNat (top := top) (c := c) (K := 416) (by omega) hc.1
  exact h.slot slots (F := 416) hlim (by omega) (by omega)

/-- **`Mem` and `Grow` across a store into `main`'s frame.** -/
theorem st1 {ret top c v : Word} {regs : Reg → Word} {m M X : MachineState}
    (h : Mem env ret top regs m X ∧ Grow env M X) (hlim : env.stackLimit.toNat + 416 ≤ top.toNat)
    (hc : 2 ^ 64 - 416 ≤ c.toNat ∧ c.toNat ≤ 2 ^ 64 - 112 := by decide) :
    Mem env ret top regs m (X.setMem (top + c) v) ∧ Grow env M (X.setMem (top + c) v) := by
  have e := Runtime.SavedT.slot_toNat (top := top) (c := c) (K := 416) (by omega) hc.1
  have hnx : (env.next X).toNat ≤ env.heapEnd.toNat := h.1.1.2.1
  exact ⟨(mem_slot h.1 hlim hc).1, h.2.setMem_stack (by have := h.2.1; omega) (by omega)⟩

/-- **The bytecode moved**: a vector of blocks at `a` in `M`, its header's three words at `b` in `X`, `X` grown from
    `M`, `b` a 64-byte object of the caller's in a window, 8-byte aligned. -/
theorem bcT_move {M X : MachineState} {top a b : Word} (hv : VecT env M a 24)
    (hb : BlocksT env M (vecPtr M a) (vecLen M a).toNat) (hg : Grow env M X) (hw : InWin env b 64)
    (hal : b.toNat % 8 = 0) (ho : env.Owned X top b 64) (h0 : X.getMem b = M.getMem a)
    (h8 : X.getMem (b + 8#64) = M.getMem (a + 8#64)) (h16 : X.getMem (b + 16#64) = M.getMem (a + 16#64)) :
    BcT env X top b := by
  have ep : vecPtr X b = vecPtr M a := by rw [vecPtr_eq, vecPtr_eq, h8]
  have el : vecLen X b = vecLen M a := by rw [vecLen_eq, vecLen_eq, h16]
  refine ⟨hw, hal, ho, WalkT.vecT_move hv (by unfold InWin at hw ⊢; omega) hal h0 h8 h16 hg.1, ?_⟩
  rw [ep, el]
  refine hb.keep (fun j hj => ⟨fun c hc => ?_, fun c hc => ?_⟩) hg.1
  · obtain ⟨e1, e2⟩ := WalkT.elem_lt (s := 24) hv hj
    unfold InRange at hc; rw [e1] at hc
    exact hg.2 c (by omega)
  · obtain ⟨hbuf, -, -⟩ := Layout.FormReprT.vecT_buf (hb j hj).1
    unfold InRange at hc
    rcases hbuf with h0 | ⟨-, hL, -⟩
    · omega
    · unfold Env.Live at hL; rw [Nat.mul_comm _ 32] at hL; exact hg.2 c (by omega)

/-- Label 47 (pc 94), the bytecode moved: the stack pointer, the saved slots, the reader `ReaderB`, the bytecode at
    `sp + 0x58` `BcT`, `NEXT` at or above the heap's start. -/
def I47 : Inv := fun env ret top regs m R M =>
  R .x2 = sp top ∧ Mem env ret top regs m M ∧ Runtime.InputDigestT.ReaderB env (top + 18446744073709551272#64) M ∧
    BcT env M (sp top) (top + 18446744073709551288#64) ∧ 0x20000000 ≤ (env.next M).toNat

/-- `I47` from the memory after the moves: the saved slots and `Grow` from the memory before them, the reader's and
    the header's words read back. -/
theorem i47_of {ret top : Word} {regs R : Reg → Word} {m M X : MachineState} (hR : R .x2 = sp top)
    (hS : Mem env ret top regs m X ∧ Grow env M X) (hlim : env.stackLimit.toNat + 416 ≤ top.toNat)
    (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0) (hnx : 0x20000000 ≤ (env.next M).toNat)
    (hRB : Runtime.InputDigestT.ReaderB env (top + 18446744073709551272#64) M)
    (hr1 : X.getMem (top + 18446744073709551272#64) = M.getMem (top + 18446744073709551272#64))
    (hr2 : X.getMem (top + 18446744073709551280#64) = M.getMem (top + 18446744073709551280#64))
    (hv : VecT env M (top + 18446744073709551432#64) 24)
    (hb : BlocksT env M (vecPtr M (top + 18446744073709551432#64)) (vecLen M (top + 18446744073709551432#64)).toNat)
    (h0 : X.getMem (top + 18446744073709551288#64) = M.getMem (top + 18446744073709551432#64))
    (h8 : X.getMem (top + 18446744073709551296#64) = M.getMem (top + 18446744073709551440#64))
    (h16 : X.getMem (top + 18446744073709551304#64) = M.getMem (top + 18446744073709551448#64)) :
    I47 env ret top regs m R X := by
  have e1 : inputPtrAt (top + 18446744073709551272#64) = top + 18446744073709551272#64 := by simp [inputPtrAt]
  have e2 : inputLenAt (top + 18446744073709551272#64) = top + 18446744073709551280#64 := by
    simp only [inputLenAt, Layouts.Input.f0, Layouts.SliceE.len]; rw [BitVec.add_assoc]; rfl
  have e288 : (top + 18446744073709551288#64).toNat = top.toNat - 328 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have esp : (top + 18446744073709551200#64).toNat = top.toNat - 416 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have esp' : (sp top).toNat = top.toNat - 416 := esp
  have hlay := env.layout
  refine ⟨hR, hS.1, hRB.of_eq (by rw [e1]; exact hr1) (by rw [e2]; exact hr2), ?_, by have := hS.2.1; omega⟩
  refine bcT_move hv hb hS.2 (.inr ⟨by omega, by omega⟩) (by omega) ⟨.inr (by omega), by omega⟩ h0 ?_ ?_
  · rw [BitVec.add_assoc, BitVec.add_assoc]; exact h8
  · rw [BitVec.add_assoc, BitVec.add_assoc]; exact h16

/-- **`S28` to label 47**: `Bytecode::new`'s error niche returns `1` (`X254`); otherwise the bytecode moved. -/
theorem s28a (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) {need : Nat}
    (hn : 416 ≤ need) : MPart env p i need 56 I28 [(94, I47), (508, X254)] := by
  intro Q ret top rest regs m hstop hstk hal hW h2 hC houts R M hI
  have g47 : Goes env p i Q ret top rest regs m 94 I47 := houts (94, I47) (by simp)
  have g254 : Goes env p i Q ret top rest regs m 508 X254 := houts (508, X254) (by simp)
  have hlim : env.stackLimit.toNat + 416 ≤ top.toNat := by omega
  obtain ⟨words, ⟨-, -, -, hnx⟩, hend⟩ := hC
  obtain ⟨hR, hM, hRB, hres⟩ := hI
  have hR' : R .x2 = top + 18446744073709551200#64 := hR
  clear hR houts
  have hlay := env.layout
  have htop := hW.top_le
  have hW' : Windows env (top + 18446744073709551200#64) M :=
    (hW.after hM.2.1 hM.1.1).callee (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  rv_introT hR'
  rv_symT hp stop [94, 508] with [hlim]
  · exact g254 _ _ ⟨rfl, hM, .inr rfl⟩
  · rcases hres with h | ⟨hv, hb⟩
    · exact absurd h hc
    clear hc
    have hnM : 0x20000000 ≤ (env.next M).toNat := by have := hM.next_le; rw [hnx] at this; exact this
    refine g47 _ _ (i47_of rfl ?_ hlim htop hal hnM hRB ?_ ?_ hv hb ?_ ?_ ?_)
    · iterate 8 refine st1 ?_ hlim
      exact ⟨hM, Grow.refl M⟩
    all_goals simp (disch := decide) only [Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq]

end Rv64mc.Proof.MainT
