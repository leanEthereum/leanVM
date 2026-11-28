/-
  Rv64mc.Proof.Runtime.ReserveB

  `Vec<T>::reserve`'s second contract, **stated, not yet proved** (track T1 owes it, over `do_reserve_and_handle`,
  `grow_amortized` and `finish_grow` under `Fits`): `ReserveSpecT` with no abort, where the new capacity's bytes fit
  an `isize` with room (no capacity overflow, so no `handle_error`) and the heap holds a block of them
  (`reserveBudget`). Its postcondition adds a bound on the capacity, `max(2 cap, len + additional, 8)` as
  `grow_amortized` chooses it, which a caller's heap accounting through a loop needs.

  ## Main definitions

  * `reserveBudget`, `ReservePreB`, `ReservePostB`, `ReserveSpecB`
-/

import Rv64mc.Proof.Runtime.ReserveT
import Rv64mc.Core.HoldsB

namespace Rv64mc.Proof.Runtime.ReserveB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.VecReprT (VecT)

/-- At most one block of a capacity above `max(2 cap, len + additional, 8)`, and `alloc`'s rounding. -/
def reserveBudget (size : Nat) (regs : Reg → Word) (m : MachineState) : Nat :=
  (2 * (vecCap m (regs .x10)).toNat + (vecLen m (regs .x10)).toNat + (regs .x11).toNat + 8) * size + 7

/-- `reserve`'s precondition with no abort: `ReserveSpecT`'s, the capacity's bytes below `2^63` with room, `Fits`. -/
def ReservePreB (env : Env) (align size : Nat) (regs : Reg → Word) (m : MachineState) : Prop :=
  ReservePre env align size regs m ∧ VecT env m (regs .x10) size ∧
    (2 * (vecCap m (regs .x10)).toNat + (vecLen m (regs .x10)).toNat + (regs .x11).toNat + 8) * size < 2 ^ 63 ∧
    Fits env (reserveBudget size) regs m

/-- `reserve`'s postcondition with the capacity bounded. -/
def ReservePostB (env : Env) (size : Nat) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word)
    (m' : MachineState) : Prop :=
  ReservePost env size regs m r' m' ∧ VecT env m' (regs .x10) size ∧
    ((vecCap m' (regs .x10)).toNat ≤ 2 * (vecCap m (regs .x10)).toNat ∨
      (vecCap m' (regs .x10)).toNat ≤ (vecLen m (regs .x10)).toNat + (regs .x11).toNat ∨
      (vecCap m' (regs .x10)).toNat ≤ 8)

/-- **`Vec<T>::reserve` with no abort**, stated. -/
def ReserveSpecB (env : Env) (align size : Nat) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (ReservePreB env align size) (ReservePostB env size) GrowOut

/-- `ReserveSpecB` with its heap use (`HoldsT.within`'s postcondition), as a caller takes it. -/
def ReserveSpecBW (env : Env) (align size : Nat) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (ReservePreB env align size)
    (fun regs m r' m' => ReservePostB env size regs m r' m' ∧
      (env.next m').toNat ≤ (env.next m).toNat + reserveBudget size regs m) GrowOut

end Rv64mc.Proof.Runtime.ReserveB
