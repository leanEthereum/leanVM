/-
  Rv64mc.Proof.Layout.BuildLayoutT.Base

  The total contract of `verify::layout::build_layout` (function 45) and what its parts share. Passed the result's
  slot (`a0`, a `Result<Layout, VerifierError>` of 192 bytes, `Err` the niche `2^64 - 1` in its first word), the
  borrowed `Bytecode` (`a1`), `log_memory` (`a2`) and the announced rows (`a3`, `a4`), it returns, unless `Err`, the
  `Layout` at `sret` (`LayT`): the six tables `tables` (175) built (`TablesBaseT.TabT`), the `push`, `pull` and `count`
  vectors of `BusBlock`s whose coordinates are `Vec<Form>`s (`BlkV`), the placements and the tables' log heights
  vectors, the bytecode's pointer and `log_memory` as passed. These are what `walk` (42) reads of the `Layout` and
  what `verify_bus_balance` (48)'s `LayoutT` asks of it but the bytecode, which is `walk`'s.

  The frame is `0x220` bytes (`sp = top - 544`), thirteen saved words at `top - 8` to `top - 104` (`offs`).

  ## Main definitions

  * `PreT`, `BlkV`, `LayT`, `PostT`, `OutT`, `SpecT`, `offs`, `Mem`
-/

import Rv64mc.Proof.Layout.TablesBaseT
import Rv64mc.Proof.Layout.ExtendTrustedT

namespace Rv64mc.Proof.Layout.BuildLayoutT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT)
open Rv64mc.Proof.Layout.PlacementNextT (StackObj)
open Rv64mc.Proof.Layout.FromElemVecFormT (VecFormT)
open Rv64mc.Proof.Layout.TablesBaseT (TabT)

/-- The total precondition: `sret` (`a0`) a caller's 192-byte frame object, 8-byte aligned; the bytecode (`a1`), whose
    length the function reads, 32 bytes in a window, 8-byte aligned; the rows (`a3`, `a4` words) none, or in a window
    and 8-byte aligned. -/
def PreT (env : Env) (regs : Reg → Word) (_m : MachineState) : Prop :=
  StackObj (regs .x2) (regs .x10) 192 ∧ (regs .x10).toNat % 8 = 0 ∧ InWin env (regs .x11) 32 ∧
    (regs .x11).toNat % 8 = 0 ∧
    ((regs .x14).toNat = 0 ∨ (InWin env (regs .x13) (8 * (regs .x14).toNat) ∧ (regs .x13).toNat % 8 = 0))

/-- **A vector of `BusBlock`s at `v`** (48 bytes each), each one's coordinates (its first 24 bytes) a `Vec<Form>`. -/
def BlkV (env : Env) (m : MachineState) (v : Word) : Prop :=
  VecT env m v 48 ∧ ∀ j, j < (vecLen m v).toNat → VecFormT env m (vecPtr m v + BitVec.ofNat 64 (48 * j))

/-- **The `Layout` at `a`** (192 bytes): its tables a vector of six 80-byte `Table`s, capacity six, each `TabT`; its
    `push`, `pull` and `count` (`+ 24`, `+ 48`, `+ 72`) `BlkV`; its placements (`+ 96`) a vector of 24-byte
    `Option<Placement>`s; its log heights (`+ 120`) a vector of `nh` words; its bytecode pointer (`+ 144`) `bc` and
    `log_memory` (`+ 152`) `lm`. -/
def LayT (env : Env) (m : MachineState) (a bc lm : Word) (nh : Nat) : Prop :=
  (VecT env m a 80 ∧ vecCap m a = 6#64 ∧ vecLen m a = 6#64 ∧ ∀ i, i < 6 → TabT env m (vecPtr m a) i) ∧
    BlkV env m (a + 24#64) ∧ BlkV env m (a + 48#64) ∧ BlkV env m (a + 72#64) ∧ VecT env m (a + 96#64) 24 ∧
    (VecT env m (a + 120#64) 8 ∧ (vecLen m (a + 120#64)).toNat = nh) ∧ m.getMem (a + 144#64) = bc ∧
    m.getMem (a + 152#64) = lm

/-- The total postcondition: unless `Err` (the first word `2^64 - 1`), the `Layout` at `sret`, its bytecode and
    `log_memory` the arguments, its log heights one per announced row up to six. -/
def PostT (env : Env) (regs : Reg → Word) (_m : MachineState) (_r' : Reg → Word) (m' : MachineState) : Prop :=
  m'.getMem (regs .x10) ≠ 18446744073709551615#64 →
    LayT env m' (regs .x10) (regs .x11) (regs .x12) (min (regs .x14).toNat 6)

/-- What `build_layout` writes besides its stack and what it allocates: the result's 192 bytes. -/
def OutT (regs : Reg → Word) (_m : MachineState) (b : Word) : Prop := InRange (regs .x10) 192 b

/-- **The total contract of `build_layout`**: `PreT` to `PostT`, writing at most `OutT`, or ending the run with
    `a0 = 2`. -/
def SpecT (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreT env) (PostT env) OutT AbortStop

/-- The saved slots' offsets from `top`: `ra`, `s0` to `s11` at `top - 8` to `top - 104`. -/
abbrev offs : List Word :=
  [18446744073709551608#64, 18446744073709551600#64, 18446744073709551592#64, 18446744073709551584#64,
    18446744073709551576#64, 18446744073709551568#64, 18446744073709551560#64, 18446744073709551552#64,
    18446744073709551544#64, 18446744073709551536#64, 18446744073709551528#64, 18446744073709551520#64,
    18446744073709551512#64]

/-- What every part keeps of memory: `SavedT.MemOk` writing at most `OutT`, with the thirteen saved slots. -/
abbrev Mem (env : Env) (ret top : Word) (regs : Reg → Word) (m M : MachineState) : Prop :=
  Runtime.SavedT.MemOk env top (OutT regs m) offs
    [ret, regs .x8, regs .x9, regs .x18, regs .x19, regs .x20, regs .x21, regs .x22, regs .x23, regs .x24,
      regs .x25, regs .x26, regs .x27] m M

end Rv64mc.Proof.Layout.BuildLayoutT
