/-
  Rv64mcFaithful.ProofF.Shared.Repr.Multilinear

  **Track F's shared representations** (`waves.md` section 2.2): the multilinear module's types in the faithful
  image's memory, over `GenF.Layouts`' offsets, and what an allocating callee asks of its pointer arguments.

  * `PlacementAtH`: a `Placement` (`variables`, `index`) as `Model.PlacementRust`.
  * `RingWeightVecsH`: a `RingWeight`'s two `Vec<E>` (`point`, `coefficients`), owning their buffers. Track T owns
    `RingWeightAtH` (`Repr/Whir.lean`, not written yet); this is the shape it must agree with, so that
    `StackWeightAtH` can be stated now.
  * `StackWeightAtH`: a `StackWeight` as `Model.StackWeightRust`, niche-encoded: `Eq(point)` and `Ring(w)` carry the
    tag words `StackWeight.Eq.tag`, `StackWeight.Ring.tag`; `PlacedRing(pl, w)` is untagged, its `RingWeight` at
    `PlacedRing.f1` (the tag word is the point's capacity, outside the niche) and its `Placement` at `PlacedRing.f0`.
  * `StackClaimsAtH`: a `Vec<(StackWeight, E)>`, each element owning its weight's buffers.
  * `UsizeSliceH`: a slice `&[usize]` at `(ptr, len)`, as `ESliceH` for `&[E]`.
  * `KeptH`: bytes an allocating callee keeps (outside `MayWriteH` with no `Out`): where a pointer argument it reads
    after an allocation must lie.
  * `SlotH`, `SlotOut`: an `sret` slot of an allocating callee (in the caller's stack or inside a block in use the
    call does not own), and the slot as the frame's `Out`.
  * `FreshBufs`: the `alloc` shape's live set on return, `live' ~ bufs ++ live.diff own`, each returned block new at
    the call or owned by it (`WFcommon.md` section 4's provenance clause).
-/

import Rv64mc.Model.Whir
import Rv64mc.Heap.Frame
import Rv64mc.EndStatement
import Rv64mcFaithful.ProofF.Shared.Repr.Vec

namespace Rv64mc.ProofF.Shared

open RiscvZkvm.Rv64 Rv64mc.Heap Rv64mc.Heap.Llff LeanVM.Parameters

/-- **A `Placement` at `a` is `pl`**: `variables` (below `2^64`) and `index` at `GenF.Layouts.Placement`'s offsets. -/
def PlacementAtH (M : MachineState) (a : Word) (pl : Model.PlacementRust) : Prop :=
  pl.variableCount < 2 ^ 64 ∧
    M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Placement.variables) = BitVec.ofNat 64 pl.variableCount ∧
    M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Placement.index) = pl.index

/-- **A `RingWeight` at `a` is `w`, owning `bs`**: its `point` and `coefficients` as `Vec<E>` (`EVecAtH`), the
point's blocks first. -/
def RingWeightVecsH (M : MachineState) (a : Word) (w : Model.RingWeightRust) (bs : List Hole) : Prop :=
  ∃ bp bc, bs = bp ++ bc ∧
    EVecAtH M (a + BitVec.ofNat 64 GenF.Layouts.RingWeight.point) (w.point.map Model.limbs) bp ∧
    EVecAtH M (a + BitVec.ofNat 64 GenF.Layouts.RingWeight.coefficients) (w.coefficients.map Model.limbs) bc

/-- **A `StackWeight` at `a` is `sw`, owning `bs`** (`GenF.Layouts.StackWeight`, niche-encoded). -/
def StackWeightAtH (M : MachineState) (a : Word) : Model.StackWeightRust → List Hole → Prop
  | .eq point, bs =>
      M.getMem (a + BitVec.ofNat 64 GenF.Layouts.StackWeight.tagOffset) =
          BitVec.ofNat 64 GenF.Layouts.StackWeight.Eq.tag ∧
        EVecAtH M (a + BitVec.ofNat 64 GenF.Layouts.StackWeight.Eq.f0) (point.map Model.limbs) bs
  | .ring w, bs =>
      M.getMem (a + BitVec.ofNat 64 GenF.Layouts.StackWeight.tagOffset) =
          BitVec.ofNat 64 GenF.Layouts.StackWeight.Ring.tag ∧
        RingWeightVecsH M (a + BitVec.ofNat 64 GenF.Layouts.StackWeight.Ring.f0) w bs
  | .placedRing pl w, bs =>
      GenF.Layouts.StackWeight.nicheVariants ≤
          (M.getMem (a + BitVec.ofNat 64 GenF.Layouts.StackWeight.tagOffset) -
            BitVec.ofNat 64 GenF.Layouts.StackWeight.nicheStart).toNat ∧
        PlacementAtH M (a + BitVec.ofNat 64 GenF.Layouts.StackWeight.PlacedRing.f0) pl ∧
        RingWeightVecsH M (a + BitVec.ofNat 64 GenF.Layouts.StackWeight.PlacedRing.f1) w bs

/-- **A `Vec<(StackWeight, E)>` at `a` holding `cs`, owning `bs`**: its buffer, then each claim's weight's blocks. -/
def StackClaimsAtH (M : MachineState) (a : Word) (cs : List (Model.StackWeightRust × E)) (bs : List Hole) : Prop :=
  VecAtH GenF.Layouts.StackClaim.byteSize
    (fun M a c eb => StackWeightAtH M (a + BitVec.ofNat 64 GenF.Layouts.StackClaim.f0) c.1 eb ∧
      EAtH M (a + BitVec.ofNat 64 GenF.Layouts.StackClaim.f1) (Model.limbs c.2)) M a cs bs

/-- **A slice `&[usize]` at `(ptr, len)`** for a callee whose stack pointer is `sp`: `len` the length of `ns`, each
below `2^64` at `ptr + usizeBytes k`, the end below `2^64`, and a nonempty slice's pointer 8-aligned and its bytes in
a window and outside the callee's stack (`ESliceH`'s shape). -/
def UsizeSliceH (env : EnvH) (sp ptr len : Word) (ns : List Nat) (m : MachineState) : Prop :=
  len = BitVec.ofNat 64 ns.length ∧ ptr.toNat + usizeBytes * ns.length < 2 ^ 64 ∧
    (∀ k (h : k < ns.length), ns[k] < 2 ^ 64 ∧
      m.getMem (ptr + BitVec.ofNat 64 (usizeBytes * k)) = BitVec.ofNat 64 ns[k]) ∧
    (ns = [] ∨ (ptr.toNat % 8 = 0 ∧ inWindow ptr (usizeBytes * ns.length) = true ∧
      (ptr.toNat + usizeBytes * ns.length ≤ env.stackLimit.toNat ∨ sp.toNat ≤ ptr.toNat)))

/-- **The `n` bytes from `a` are kept by an allocating callee** entered at `sp` with the blocks in use `live`, owning
`own`: none is in its write set without `Out` (`MayWriteH`: its stack, the allocator's static, the heap outside the
blocks in use it does not own). A slice the callee reads after an allocation lies there: in the caller's stack, the
static data or the input, or inside a block in use the call does not own. -/
def KeptH (env : EnvH) (live own : List Hole) (sp a : Word) (n : Nat) : Prop :=
  ∀ x : Word, a.toNat ≤ x.toNat → x.toNat < a.toNat + n →
    ¬ MayWriteH env.stackLimit env.alloc live own sp (fun _ => False) x

/-- **An allocating callee's `sret` slot** of `n` bytes at `a`: 8-aligned, in a window, in the caller's stack (at or
above `sp`) or inside a block in use the call does not own, so that no allocation of the call overlaps it. -/
def SlotH (live own : List Hole) (sp a : Word) (n : Nat) : Prop :=
  a.toNat % 8 = 0 ∧ inWindow a n = true ∧
    ((sp.toNat ≤ a.toNat ∧ a.toNat + n ≤ 0xc0000000) ∨
      ∃ b ∈ live, b ∉ own ∧ b.addr ≤ a.toNat ∧ a.toNat + n ≤ b.stop)

/-- **The `n` bytes of the slot at `a0`**, a contract's `Out`. -/
def SlotOut (n : Nat) (regs : Reg → Word) (_m : MachineState) (a : Word) : Prop :=
  (regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + n

/-- **The `alloc` shape's live set on return**: the blocks `bufs` the call returns, then the entry's blocks it did not
own (`live' ~ bufs ++ live.diff own`), each returned block new at the call or owned by it. -/
def FreshBufs (live own bufs live' : List Hole) : Prop :=
  live'.Perm (bufs ++ live.diff own) ∧ ∀ b ∈ bufs, b ∉ live ∨ b ∈ own

end Rv64mc.ProofF.Shared
