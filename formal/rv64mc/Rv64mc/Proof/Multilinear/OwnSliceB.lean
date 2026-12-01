/-
  Rv64mc.Proof.Multilinear.OwnSliceB

  What `HoldsT.within` asks of the slice preconditions of the field and multilinear leaves (`Proof/Runtime/WinB`):
  an object the caller owns (`Env.Owned` at the stack pointer: below `NEXT`, or at or above the stack pointer, which
  is at or above `stackLimit`) is `Placed`, so its `InWin` holds at a heap end no lower than `NEXT`
  (`inWin_lower`), and an `OwnSlice` too (`lower`). A live object (`Env.Live`: below `NEXT`) is `Placed` likewise
  (`placed_of_live`).

  ## Main results

  * `placed_of_owned`, `placed_of_live`, `inWin_lower`, `lower`
-/

import Rv64mc.Proof.Multilinear.OwnSliceT
import Rv64mc.Proof.Runtime.WinB

namespace Rv64mc.Proof.Multilinear.OwnSliceB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.WinB (Placed)
open Rv64mc.Proof.Multilinear.OwnSliceT (OwnSlice)

variable {env : Env} {m : MachineState} {top a hE : Word} {n : Nat}

theorem placed_of_owned (h : env.Owned m top a n) (hlim : env.stackLimit.toNat ≤ top.toNat) : Placed env m a n := by
  rcases h.1 with h | h
  · exact .inl h
  · exact .inr (by omega)

theorem placed_of_live (h : env.Live m a n) : Placed env m a n := .inl h

theorem inWin_lower (h : InWin env a n) (ho : env.Owned m top a n) (hlim : env.stackLimit.toNat ≤ top.toNat)
    (hn : (env.next m).toNat ≤ env.heapEnd.toNat) (hle : (env.next m).toNat ≤ hE.toNat) :
    InWin (env.lowerHeap hE) a n :=
  Runtime.WinB.InWin.lower h (placed_of_owned ho hlim) hn hle

theorem lower (h : OwnSlice env m top a n) (hlim : env.stackLimit.toNat ≤ top.toNat)
    (hn : (env.next m).toNat ≤ env.heapEnd.toNat) (hle : (env.next m).toNat ≤ hE.toNat) :
    OwnSlice (env.lowerHeap hE) m top a n :=
  h.imp id fun ⟨ho, hw, ha⟩ => ⟨ho, inWin_lower hw ho hlim hn hle, ha⟩

end Rv64mc.Proof.Multilinear.OwnSliceB
