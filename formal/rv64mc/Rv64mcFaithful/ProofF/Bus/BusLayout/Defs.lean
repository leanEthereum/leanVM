/-
  Rv64mcFaithful.ProofF.Bus.BusLayout.Defs

  **The contract of `bus_layout(framework_log_rows, blocks)`** (wave B2), the Model's `busLayoutRust`. Its arguments:
  the result's `BusLayout` (`a0`, 56 bytes: `framework` at 0, `tables` at 24, `depth` at 48), the framework's log
  sizes as a `&[usize]` (`a1`, `a2`) and the blocks as a `&[BusBlock]` (`a3`, `a4`), of which it reads each
  `log_rows`. It allocates the sizes (`8 (a2 + a4)` bytes, none when empty), copies them in, calls `stack_offsets`
  (F's `StackOffsetsC`), allocates the placements (`16` bytes each), frees the offsets, splits the placements after
  the framework's (`split_off`: a new buffer for the tables', none when there is none; the framework's keeps the whole
  capacity), and frees the sizes. `split_off`'s assertion holds (the placements are as many as the sizes), and
  `capacity_overflow` is unreachable under `Pre`; it halts only where an allocation fails, so only without `Room`.

  **`Pre`.** Nothing owned. The result's slot 8-aligned on the caller's stack (it is written last, after every
  allocation; `verify_bus_balance` passes `sp + 0x218`, `sp + 0x250`, `sp + 0x288`). The framework's sizes `fl` as a
  slice (`UsizeSliceH`, F's) kept by the call (`KeptH`: read after the first allocation; the caller's stack, or an
  empty slice with the dangling pointer `8` for the count side). The blocks `bl`: `a4` of them, `48` bytes apart,
  each `log_rows` word `bl[k].logRows` (nothing else of a block is read), kept by the call (`KeptH`: inside
  `layout`'s `push`, `pull` or `count` buffer, a block in use), 8-aligned and readable (`ReadOk`, review R1-2: `KeptH`
alone places no byte in a window) when there is one. `16 (a2 + a4)` at most
  `isize::MAX` (the sizes' and placements' byte counts are computed without a check).

  **`Post`.** The Model's `busLayoutRust fl bl` at `a0`: `framework` and `tables` as `Vec<Placement>` (`PlacementAtH`,
  F's) owning `bf` and `bt`, new, the live set `bf ++ bt ++ live`; `depth` as a word.

  ## Main definitions

  * `busLayoutP`, `BlocksLogRowsAt`, `BusLayoutPre`, `BusLayoutPost`, `BusLayoutOut`, `BusLayoutC`
-/

import Rv64mcFaithful.ProofF.Bus.Pending
import Rv64mc.Model.Bus

namespace Rv64mc.ProofF.Bus.BusLayout

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Shared Rv64mc.ProofF.Bus.Pending
open LeanVM.Protocol.Verifier

/-- **The peak and drift** for `n` sizes of which `k` are the framework's: the sizes, the offsets
(`stackOffsetsP`), the placements and the tables' placements, each `alignSize`-charged (an upper bound: the offsets
are freed before the tables' buffer is allocated). -/
def busLayoutP (n k : Nat) : Nat :=
  allocP (usizeBytes * n) + stackOffsetsP n + allocP (GenF.Layouts.Placement.byteSize * n) +
    allocP (GenF.Layouts.Placement.byteSize * (n - k))

/-- **The blocks `bl` from `a`**: `bl[k].logRows` in the `log_rows` word of the `k`-th 48-byte `BusBlock`. -/
def BlocksLogRowsAt (m : MachineState) (a : Word) (bl : List BusBlock) : Prop :=
  a.toNat + GenF.Layouts.BusBlock.byteSize * bl.length < 2 ^ 64 ∧ (bl = [] ∨ a.toNat % 8 = 0) ∧
    ∀ k (h : k < bl.length), bl[k].logRows < 2 ^ 64 ∧
      m.getMem (a + BitVec.ofNat 64 (GenF.Layouts.BusBlock.byteSize * k + GenF.Layouts.BusBlock.log_rows)) =
        BitVec.ofNat 64 bl[k].logRows

/-- **The precondition**: nothing owned; the slot 8-aligned on the caller's stack; the framework's sizes `fl`
(`UsizeSliceH`) and the blocks `bl` (`BlocksLogRowsAt`, `a4` of them), both kept (`KeptH`), the blocks readable
(`ReadOk`: in a window, outside the callee's stack); the byte counts below `isize::MAX`. -/
def BusLayoutPre (env : EnvH) (fl : List Nat) (bl : List BusBlock) (live own : List Hole) (_τ : Nat)
    (regs : Reg → Word) (m : MachineState) : Prop :=
  own = [] ∧ (regs .x2).toNat ≤ (regs .x10).toNat ∧
    (regs .x10).toNat + GenF.Layouts.BusLayout.byteSize ≤ 0xc0000000 ∧ (regs .x10).toNat % 8 = 0 ∧
    UsizeSliceH env (regs .x2) (regs .x11) (regs .x12) fl m ∧
    KeptH env live own (regs .x2) (regs .x11) (usizeBytes * fl.length) ∧
    regs .x14 = BitVec.ofNat 64 bl.length ∧ BlocksLogRowsAt m (regs .x13) bl ∧
    KeptH env live own (regs .x2) (regs .x13) (GenF.Layouts.BusBlock.byteSize * bl.length) ∧
    (bl = [] ∨ ReadOk env (regs .x2) (regs .x13) (GenF.Layouts.BusBlock.byteSize * bl.length)) ∧
    GenF.Layouts.Placement.byteSize * (fl.length + bl.length) ≤ 2 ^ 63 - 1

/-- **The postcondition**: `busLayoutRust fl bl` at `a0`, its placements' buffers `bf` and `bt` new, the live set
`bf ++ bt ++ live`. -/
def BusLayoutPost (fl : List Nat) (bl : List BusBlock) (live _own : List Hole) (_τ : Nat) (regs : Reg → Word)
    (_m : MachineState) (_r' : Reg → Word) (m' : MachineState) (live' : List Hole) : Prop :=
  ∃ bf bt, live' = bf ++ bt ++ live ∧ (∀ b ∈ bf ++ bt, b ∉ live) ∧
    PVecAtH GenF.Layouts.Placement.byteSize PlacementAtH m'
      (regs .x10 + BitVec.ofNat 64 GenF.Layouts.BusLayout.framework)
        (Model.busLayoutRust fl bl).framework bf ∧
    PVecAtH GenF.Layouts.Placement.byteSize PlacementAtH m'
      (regs .x10 + BitVec.ofNat 64 GenF.Layouts.BusLayout.tables)
        (Model.busLayoutRust fl bl).tables bt ∧
    (Model.busLayoutRust fl bl).depth < 2 ^ 64 ∧
    m'.getMem (regs .x10 + BitVec.ofNat 64 GenF.Layouts.BusLayout.depth) =
      BitVec.ofNat 64 (Model.busLayoutRust fl bl).depth ∧
    -- the capacities: `framework` keeps the placements' `n`, `tables` gets `n - k` (at `k = 0`, `split_off` hands the
    -- whole vector over and gives `framework` a new one of capacity `n`: the same numbers)
    m'.getMem (regs .x10 + BitVec.ofNat 64 GenF.Layouts.BusLayout.framework + BitVec.ofNat 64 GenF.Layouts.Vec.cap) =
      BitVec.ofNat 64 (fl.length + bl.length) ∧
    m'.getMem (regs .x10 + BitVec.ofNat 64 GenF.Layouts.BusLayout.tables + BitVec.ofNat 64 GenF.Layouts.Vec.cap) =
      BitVec.ofNat 64 bl.length

/-- **What it writes besides its stack and the heap's free bytes**: the result. -/
def BusLayoutOut (regs : Reg → Word) (_m : MachineState) (a : Word) : Prop :=
  (regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + GenF.Layouts.BusLayout.byteSize

/-- **The total contract of `bus_layout`** (owner B2). -/
def BusLayoutC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ fl bl, ContractTH env p i need (BusLayoutPre env fl bl) (BusLayoutPost fl bl) BusLayoutOut
    (fun _ _ => busLayoutP (fl.length + bl.length) fl.length)
    (fun _ _ => busLayoutP (fl.length + bl.length) fl.length)

end Rv64mc.ProofF.Bus.BusLayout
