/-
  Rv64mcFaithful.ProofF.Shared.Contracts.StackPoint

  **Track F's contract of `Placement::stack_point(&self, point, stack_log) -> Vec<E>`** (wave F3, draft until the
  review of F3's statements), in the total `alloc` shape (`ContractTH`, `WFcommon.md` sections 2 to 4), over the
  representations of `Shared/Repr/Multilinear.lean` and the slice predicate `ESliceH`.

  The code (`GenF.Verifier.Multilinear.Placement.StackPoint`, 95 instructions): `d = stack_log - variables`
  (wrapping), `Vec::with_capacity(d)` (`capacity_overflow` where `16 d` exceeds `isize::MAX`, an inlined allocation
  for `d > 0`), the selector point's `d` bits of `index >> variables` as `E`s, then `[point, selector].concat()` into
  the `sret` slot (`ConcatSliceEC`), then the selector's buffer freed. The Rust panics where `variables` exceeds
  `stack_log` (the wrapped length overflows), where `Model.PlacementRust.stackPoint` truncates the subtraction: the
  caller excludes it (`variableCount ≤ stackLog`). `16 d ≤ 2^63 - 1` and `16 (n + d) ≤ 2^63 - 1`, which keep both
  `capacity_overflow`s off the returning path, hold only at the image's allocator: a larger request has no `Room`
  there, so the stop it takes is the contract's stop without `Room`.

  ## Main definitions

  * `stackPointP`, `StackPointPre`, `StackPointPost`, `StackPointC`
-/

import Rv64mcFaithful.ProofF.Shared.Contracts.Multilinear
import Rv64mcFaithful.ProofF.Shared.Contracts.Runtime

namespace Rv64mc.ProofF.Shared.Contracts

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.ProofF.Shared Rv64mc.Heap Rv64mc.Heap.Llff

/-- **`stack_point`'s peak and drift** for a point of `n` coordinates and `d = stack_log - variables` selector bits:
the selector's buffer (none when `d = 0`) and, while it is live, the concatenation's (none when `n + d = 0`). -/
def stackPointP (n d : Nat) : Nat :=
  allocP (GenF.Layouts.E.byteSize * d) + allocP (GenF.Layouts.E.byteSize * (n + d))

/-- **`stack_point`'s arguments**: it owns nothing; the result's `24` bytes at `a0` (`SlotH`); `&self` at `a1`
(`PlacementAtH`, 8-aligned, readable, kept so that the post restates it); the point's slice at `(a2, a3)`
(`ESliceH`), kept by the call (`KeptH`: `concat` reads it after the selector's allocation) and, when nonempty, in
one block in use or off the heap and the allocator's static (`OffFree`, which `ConcatSliceEC` asks of each slice and
`KeptH`, pointwise, does not give); `stack_log` in `a4`, at
least `variables`; the slot apart from the placement and from a nonempty point (`concat` writes the slot). -/
def StackPointPre (env : EnvH) (pl : Model.PlacementRust) (pt : List E) (stackLog : Nat) (live own : List Hole)
    (_τ : Nat) (regs : Reg → Word) (m : MachineState) : Prop :=
  own = [] ∧ SlotH live own (regs .x2) (regs .x10) GenF.Layouts.Vec.byteSize ∧
    PlacementAtH m (regs .x11) pl ∧ (regs .x11).toNat % 8 = 0 ∧
    ReadOk env (regs .x2) (regs .x11) GenF.Layouts.Placement.byteSize ∧
    KeptH env live own (regs .x2) (regs .x11) GenF.Layouts.Placement.byteSize ∧
    ESliceH env (regs .x2) (regs .x12) (regs .x13) pt m ∧
    KeptH env live own (regs .x2) (regs .x12) (GenF.Layouts.E.byteSize * pt.length) ∧
    (pt = [] ∨ OffFree env live (regs .x12) (GenF.Layouts.E.byteSize * pt.length)) ∧
    stackLog < 2 ^ 64 ∧ regs .x14 = BitVec.ofNat 64 stackLog ∧ pl.variableCount ≤ stackLog ∧
    ((regs .x10).toNat + GenF.Layouts.Vec.byteSize ≤ (regs .x11).toNat ∨
      (regs .x11).toNat + GenF.Layouts.Placement.byteSize ≤ (regs .x10).toNat) ∧
    (pt = [] ∨ (regs .x10).toNat + GenF.Layouts.Vec.byteSize ≤ (regs .x12).toNat ∨
      (regs .x12).toNat + GenF.Layouts.E.byteSize * pt.length ≤ (regs .x10).toNat)

/-- **`stack_point`'s result**: `Model.PlacementRust.stackPoint`'s `Vec<E>` at `a0` (`EVecAtH`), owning the returned
blocks `bufs` (`FreshBufs`); the placement and the point's slice unchanged, for the caller's next call. -/
def StackPointPost (env : EnvH) (pl : Model.PlacementRust) (pt : List E) (stackLog : Nat) (live own : List Hole)
    (_τ : Nat) (regs : Reg → Word) (_m : MachineState) (_r' : Reg → Word) (m' : MachineState) (live' : List Hole) :
    Prop :=
  (∃ bufs, FreshBufs live own bufs live' ∧
    EVecAtH m' (regs .x10) ((pl.stackPoint pt stackLog).map Model.limbs) bufs) ∧
    PlacementAtH m' (regs .x11) pl ∧ ESliceH env (regs .x2) (regs .x12) (regs .x13) pt m'

/-- **`Placement::stack_point(&self, point, stack_log)`**, total, for every placement, point and `stack_log`:
`Model.PlacementRust.stackPoint`, `ContractTH` in the `alloc` shape at peak and drift
`stackPointP point.len() (stack_log - variables)`; it writes its stack, the slot, the allocator's static and the heap
outside the blocks in use, and stops only without `Room`. The owner's theorem: `Multilinear.StackPoint.total_image`. -/
def StackPointC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ pl pt stackLog, ContractTH env p i need (StackPointPre env pl pt stackLog) (StackPointPost env pl pt stackLog)
    (SlotOut GenF.Layouts.Vec.byteSize) (fun _ _ => stackPointP pt.length (stackLog - pl.variableCount))
    (fun _ _ => stackPointP pt.length (stackLog - pl.variableCount))

end Rv64mc.ProofF.Shared.Contracts
