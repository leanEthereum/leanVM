/-
  Rv64mcFaithful.ProofF.Bus.Selectors.Defs

  **The contract of `from_iter` with `verify_bus_balance`'s closure 3** (wave B2),
  `side_layout.framework.iter().map(|p| p.eq_above(&point)).collect::<Vec<E>>()` (and the same over `tables`): the
  Model's `placements.mapM (·.eqAbove point)` (`sideRust`'s selectors). Its arguments: the result's `Vec` header (`a0`,
  24 bytes) and the iterator (`a1`): the placements' start and end, then `&point` (the address of a `Vec<E>` header).
  It allocates the result's buffer (`16` bytes per placement, none when empty; `capacity_overflow` is unreachable
  under `Pre`), then calls `Placement::eq_above` (F's `EqAboveC`, scoped) on each placement and `point`'s slice, in a
  loop that runs its body before its exit test only behind a nonempty guard. `eq_above` panics where a placement has
  more variables than `point` has coordinates, where the Model returns `some 1`: `Pre` excludes it, so the Model never
  fails and the call halts only without `Room`.

  **`Pre`.** Nothing owned. The slot and the iterator 8-aligned on the caller's stack, apart (`verify_bus_balance`
  passes `sp + 0x4d8` or `sp + 0x4f0`, and `sp + 0x520`). The placements `pls` from the start, `16 |pls|` bytes to the
  end, each `PlacementAtH` (F's), 8-aligned and kept by the call when nonempty (inside a `BusLayout`'s buffer, a block
  in use). `&point` 8-aligned and readable on the caller's stack or in a block in use (`ReadAtH`); `point`'s pointer
  and length a slice `pt` (`ESliceH`) kept by the call (`KeptH`), as `EqAboveC` asks. No placement has more
  variables than `pt` has coordinates.

  ## Main definitions

  * `iterBytes`, `selectorsP`, `selectorsD`, `PointRefAt`, `SelectorsPre`, `SelectorsPost`, `SelectorsOut`,
    `SelectorsC`
-/

import Rv64mcFaithful.ProofF.Bus.Pending
import Rv64mcFaithful.ProofF.Shared.Repr.Bus
import Rv64mc.Model.Bus

namespace Rv64mc.ProofF.Bus.Selectors

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Shared Rv64mc.ProofF.Bus.Pending
open Rv64mc.ProofF.Shared.Contracts (ESliceH)
open LeanVM.Parameters LeanVM.Protocol.Verifier

/-- The iterator's byte length, `end - start`. -/
def iterBytes (regs : Reg → Word) (m : MachineState) : Nat :=
  (m.getMem (regs .x11 + 8#64)).toNat - (m.getMem (regs .x11)).toNat

/-- **The drift**: the result's buffer, none when there is no placement. -/
def selectorsD (regs : Reg → Word) (m : MachineState) : Nat := allocP (iterBytes regs m)

/-- **The peak** for a point of `n` coordinates: the result's buffer and, above it, one `eq_above`'s selector
point at a time (`eqAboveP`, at most `n` coordinates); nothing when there is no placement. -/
def selectorsP (n : Nat) (regs : Reg → Word) (m : MachineState) : Nat :=
  if iterBytes regs m = 0 then 0 else allocP (iterBytes regs m) + eqAboveP n

/-- **`point` through `&point` at `pr`**: the reference readable by a callee at `sp`; its header's pointer and
length a slice `pt` (`ESliceH`) kept by the call (`KeptH`). -/
def PointRefAt (env : EnvH) (live : List Hole) (sp pr : Word) (pt : List E) (m : MachineState) : Prop :=
  ReadAtH live sp pr GenF.Layouts.Vec.byteSize ∧
    ESliceH env sp (m.getMem (pr + BitVec.ofNat 64 GenF.Layouts.Vec.ptr))
      (m.getMem (pr + BitVec.ofNat 64 GenF.Layouts.Vec.len)) pt m ∧
    KeptH env live [] sp (m.getMem (pr + BitVec.ofNat 64 GenF.Layouts.Vec.ptr)) (GenF.Layouts.E.byteSize * pt.length)

/-- **The precondition**: nothing owned; the slot and the iterator 8-aligned on the caller's stack, apart; the
placements `pls` from the start to the end (`PlacementAtH`, 8-aligned, readable and kept when nonempty); `point`
(`PointRefAt`); no placement with more variables than `pt`'s coordinates. -/
def SelectorsPre (env : EnvH) (pls : List Model.PlacementRust) (pt : List E) (live own : List Hole) (_τ : Nat)
    (regs : Reg → Word) (m : MachineState) : Prop :=
  own = [] ∧ (regs .x2).toNat ≤ (regs .x10).toNat ∧ (regs .x10).toNat + 24 ≤ 0xc0000000 ∧
    (regs .x10).toNat % 8 = 0 ∧ (regs .x2).toNat ≤ (regs .x11).toNat ∧ (regs .x11).toNat + 24 ≤ 0xc0000000 ∧
    (regs .x11).toNat % 8 = 0 ∧
    ((regs .x10).toNat + 24 ≤ (regs .x11).toNat ∨ (regs .x11).toNat + 24 ≤ (regs .x10).toNat) ∧
    (m.getMem (regs .x11)).toNat + GenF.Layouts.Placement.byteSize * pls.length = (m.getMem (regs .x11 + 8#64)).toNat ∧
    (pls = [] ∨ (m.getMem (regs .x11)).toNat % 8 = 0 ∧
      ReadOk env (regs .x2) (m.getMem (regs .x11)) (GenF.Layouts.Placement.byteSize * pls.length) ∧
      KeptH env live [] (regs .x2) (m.getMem (regs .x11)) (GenF.Layouts.Placement.byteSize * pls.length)) ∧
    (∀ k (h : k < pls.length),
      PlacementAtH m (m.getMem (regs .x11) + BitVec.ofNat 64 (GenF.Layouts.Placement.byteSize * k)) pls[k]) ∧
    PointRefAt env live (regs .x2) (m.getMem (regs .x11 + 16#64)) pt m ∧ ∀ pl ∈ pls, pl.variableCount ≤ pt.length

/-- **The postcondition**: the Model's selectors `vs` (`mapM` succeeds) as a `Vec<E>` at `a0`, owning `bs`, new,
the live set `bs ++ live`. -/
def SelectorsPost (pls : List Model.PlacementRust) (pt : List E) (live _own : List Hole) (_τ : Nat)
    (regs : Reg → Word) (_m : MachineState) (_r' : Reg → Word) (m' : MachineState) (live' : List Hole) : Prop :=
  ∃ vs, pls.mapM (·.eqAbove pt) = some vs ∧ ∃ bs, live' = bs ++ live ∧ (∀ b ∈ bs, b ∉ live) ∧
    EVecAtH m' (regs .x10) (vs.map Model.limbs) bs ∧
    m'.getMem (regs .x10 + BitVec.ofNat 64 GenF.Layouts.Vec.cap) = BitVec.ofNat 64 pls.length

/-- **What it writes besides its stack and the heap's free bytes**: the header. -/
def SelectorsOut (regs : Reg → Word) (_m : MachineState) (a : Word) : Prop :=
  (regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + 24

/-- **The total contract of `from_iter` with closure 3** (owner B2). -/
def SelectorsC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ pls pt, ContractTH env p i need (SelectorsPre env pls pt) (SelectorsPost pls pt) SelectorsOut
    (selectorsP pt.length) selectorsD

end Rv64mc.ProofF.Bus.Selectors
