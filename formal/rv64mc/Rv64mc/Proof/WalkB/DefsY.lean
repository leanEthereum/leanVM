/-
  Rv64mc.Proof.WalkB.DefsY

  `walk`'s no-abort cuts from `build_layout` (45) to `verify_bus_balance` (48) carrying the bus columns' placement
  (`BusColsOk`) of the Model layout, and the three parts between them.

  **Why.** `verify_bus_balance`'s claims contract (`BusBalBC.PostCl`) gives each claim `ClaimOk` only where the
  `Layout` places columns `0` to `3` as their points (`PlFit`), which follows from `BusColsOk l` of the layout `l`
  at the call (`plFitM_of_built`). `BusColsOk l` holds of every layout `build_layout` returns
  (`buildLayoutRust_busCols`), which `P45`'s return has; `I85B` and `I129B` keep only `LayoutOkI` and `RowsOk` of
  it. `I85Y` and `I129Y` add `BusColsOk` inside `LayM`'s predicate, the same `l`.

  ## Main definitions

  * `I85Y`, `I129Y`, `P45Y`, `S2Y`, `P48Y`
-/

import Rv64mc.Proof.WalkB.DefsX
import Rv64mc.Proof.Layout.BusCols

namespace Rv64mc.Proof.WalkB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV
open Rv64mc.Proof.WalkT (Inv I85 I129 X201 X236)
open Rv64mc.Proof.Layout.LayoutOkB (BusColsOk)

/-- **Step 85 with the bus columns**: `I85B` with the slot's Model layout `BusColsOk`. -/
def I85Y : Inv := fun env ret top regs m R M =>
  I85 env ret top regs m R M ∧ TB env top m k45 M ∧ BcB env top regs M ∧ LayM env M (slot top) BusColsOk

/-- **Step 129 with the bus columns**: `I129X` with the Model layout at `sp + 0x200` also `BusColsOk`. -/
def I129Y : Inv := fun env ret top regs m R M =>
  I129 env ret top regs m R M ∧ TB env top m k2 M ∧ BcB env top regs M ∧
    LayM env M (lay top) (fun l => (R .x20).toNat = l.stackLog ∧ BusColsOk l) ∧ R .x19 = 18446744073709551615#64

/-- `P45` to `I85Y`. -/
def P45Y (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  PartB env p i need 146 I73B [(170, I85Y), (402, X201)]

/-- `S2` from `I85Y` to `I129Y`. -/
def S2Y (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  PartB env p i need 170 I85Y [(258, I129Y), (472, X236)]

/-- `P48` from `I129Y` to `I138X`. -/
def P48Y (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  PartB env p i need 258 I129Y [(276, I138X), (472, X236)]

end Rv64mc.Proof.WalkB
