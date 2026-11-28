/-
  Rv64mc.Proof.Runtime.WinB

  What `HoldsT.within` (`Core/HoldsB.lean`) asks of a precondition: that it still holds at the environment whose heap
  ends at `NEXT + B` (`Env.lowerHeap`). `InWin` reads the heap's end, so an object in the heap window that a function
  is passed must be one allocated before the entry, or on the stack (`Placed`); every pointer the image passes is.
  Then `InWin`, `RawVecT` and `VecT` hold at the lower end (`InWin.lower`, `RawVecT.lower`, `VecT.lower`); the rest
  of the vocabulary (`Live`, `BufT`, `Owned`) reads `NEXT`, not the heap's end. A precondition that writes the heap
  window out by hand needs its own lemma: `memcpy`'s and `memmove`'s `CopyPreT` (`CopyPreT.lower`, the destination
  `Placed`). A fact `heapEnd ≤ q` holds at a lower end with nothing to show.

  ## Main definitions

  * `Placed`

  ## Main results

  * `InWin.lower`, `RawVecT.lower`, `VecT.lower`, `CopyPreT.lower`, `Placed.of_stack`
-/

import Rv64mc.Core.HoldsB
import Rv64mc.Proof.Runtime.VecReprT
import Rv64mc.Spec.Runtime.MemT

namespace Rv64mc.Proof.Runtime.WinB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)

variable {env : Env} {m : MachineState} {a hE : Word} {n : Nat}

/-- **`n` bytes at `a` allocated before `m`, or on the stack**: below `NEXT`, or from `stackLimit` on. -/
def Placed (env : Env) (m : MachineState) (a : Word) (n : Nat) : Prop :=
  a.toNat + n ≤ (env.next m).toNat ∨ env.stackLimit.toNat ≤ a.toNat

theorem Placed.of_stack (h : env.stackLimit.toNat ≤ a.toNat) : Placed env m a n := .inr h

/-- `InWin` at a heap end no lower than `NEXT`, for an object `Placed`. -/
theorem InWin.lower (h : InWin env a n) (hp : Placed env m a n) (hn : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hle : (env.next m).toNat ≤ hE.toNat) : InWin (env.lowerHeap hE) a n := by
  have hlay := env.layout
  have hl : (env.next m).toNat ≤ (env.lowerHeap hE).heapEnd.toNat := by
    show _ ≤ (if hE.toNat ≤ env.heapEnd.toNat then hE else env.heapEnd).toNat
    split <;> omega
  unfold InWin at h ⊢
  change _ ∨ (env.stackLimit.toNat ≤ a.toNat ∧ a.toNat + n ≤ 0xc0000000)
  unfold Placed at hp
  omega

theorem RawVecT.lower (h : RawVecT env m a n) (hp : Placed env m a Layouts.RawVecInner.byteSize)
    (hn : (env.next m).toNat ≤ env.heapEnd.toNat) (hle : (env.next m).toNat ≤ hE.toNat) :
    RawVecT (env.lowerHeap hE) m a n :=
  ⟨InWin.lower h.1 hp hn hle, h.2⟩

theorem VecT.lower (h : VecT env m a n) (hp : Placed env m a Layouts.Vec.byteSize)
    (hn : (env.next m).toNat ≤ env.heapEnd.toNat) (hle : (env.next m).toNat ≤ hE.toNat) :
    VecT (env.lowerHeap hE) m a n := by
  have hr : Placed env m a Layouts.RawVecInner.byteSize := by
    unfold Placed at hp ⊢
    simp only [Layouts.RawVecInner.byteSize, Layouts.Vec.byteSize] at hp ⊢
    omega
  exact ⟨InWin.lower h.1 hp hn hle, RawVecT.lower h.2.1 hr hn hle, h.2.2⟩

/-- `CopyPreT` at a heap end no lower than `NEXT`, for a destination `Placed` unless there are no bytes. -/
theorem CopyPreT.lower {ov : Bool} {regs : Reg → Word} (h : Spec.Runtime.CopyPreT ov env regs m)
    (hp : (regs .x12).toNat = 0 ∨ Placed env m (regs .x10) (regs .x12).toNat)
    (hn : (env.next m).toNat ≤ env.heapEnd.toNat) (hle : (env.next m).toNat ≤ hE.toNat) :
    Spec.Runtime.CopyPreT ov (env.lowerHeap hE) regs m := by
  obtain ⟨hc, h0 | ⟨hd, ho1, hs, ho2⟩⟩ := h
  · exact ⟨hc, .inl h0⟩
  rcases hp with h0 | hp
  · exact ⟨hc, .inl h0⟩
  have hw : InWin env (regs .x10) (regs .x12).toNat := hd
  exact ⟨hc, .inr ⟨InWin.lower hw hp hn hle, ho1, hs, ho2⟩⟩

end Rv64mc.Proof.Runtime.WinB
