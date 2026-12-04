/-
  Rv64mcFaithful.ProofF.Drop.DropGlueBusDefs

  **The contracts of three drops `verify_bus_balance` and `walk` call** (wave B2), in the finished drop's shape
  (`DropGlueVecVecFormDefs`' `DropSpecT`): from the value at `a0` and the ghost allocator in memory, the call returns
  with the allocator in memory and exactly the value's blocks freed (`HeapPost` at drift `0`, `DropPost`), writing its
  stack, the allocator's static and the heap outside the blocks in use it does not own, never stopping (every block it
  frees is in use: `deallocate` cannot panic). Each value's blocks are a function of memory, in the order the drop
  frees them (`hcap`, `hptr`, `hlen`, `seqB`, `vecB`, `oldBlocks`: a buffer of `cap` elements is the block
  `⟨ptr, alignSize (size cap)⟩` where `cap ≠ 0`, none where `cap = 0`). Each reads its header after a first free, so
  the header lies on the caller's stack or inside a block in use the value does not own (`HdrAtN`).

  * **`drop_glue::<Vec<ColumnClaim>>`** (`DropVecColumnClaimC`; `verify_bus_balance` once, `walk` three times): each
    claim's point buffer (`16` bytes an `E`, the claim's `Vec` at offset `0`), then the claims' buffer (`48` bytes a
    claim). It reads the length, frees the points in a loop that runs its body before its exit test only behind a
    nonzero guard, then reads the capacity.
  * **`drop_glue::<BusLayout>`** (`DropBusLayoutC`; `verify_bus_balance` three times): the `framework` buffer, then
    the `tables` buffer (`16` bytes a `Placement`); it reads neither length.
  * **`drop_glue::<Enumerate<array::IntoIter<Side, 3>>>`** (`DropSidesC`; `verify_bus_balance` once, after its loop
    over the sides): the iterator's `alive` range (`start` at `0`, `end` at `8`) and its three 80-byte `Side` tuples
    from `16`, each holding its framework fingerprints' `Vec<E>` at offset `0`; it frees the remaining tuples'
    buffers, in order (none when `start = end`, as after the loop). `Pre` gives `start ≤ end ≤ 3`.

  ## Main definitions

  * `HdrAtN`, `claimsB`, `DropVecColumnClaimPre`, `DropVecColumnClaimC`
  * `busLayoutB`, `DropBusLayoutPre`, `DropBusLayoutC`
  * `sideStart`, `sideEnd`, `sidesB`, `DropSidesPre`, `DropSidesC`
-/

import Rv64mcFaithful.ProofF.Drop.DropGlueVecVecFormDefs
import Rv64mc.GenF.Layouts

namespace Rv64mc.ProofF.Drop.Bus

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Alloc.Hyps (oldBlocks)
open Rv64mc.ProofF.Drop.VecVecForm (hcap hptr hlen seqB vecB DropPost)

/-- **Where `n` bytes the drop reads from `a` lie**: 8-aligned, on the caller's stack (at or above `sp`) or inside a
block in use that is not one of the blocks `B` the value owns. -/
def HdrAtN (live B : List Hole) (sp : Word) (a n : Nat) : Prop :=
  a % 8 = 0 ∧ ((sp.toNat ≤ a ∧ a + n ≤ 0xc0000000) ∨ ∃ b ∈ live, b ∉ B ∧ b.addr ≤ a ∧ a + n ≤ b.stop)

/-! ## `Vec<ColumnClaim>` -/

/-- **A `Vec<ColumnClaim>`'s blocks** at `a`: each claim's point buffer, then the claims' buffer. -/
def claimsB (m : MachineState) (a : Nat) : List Hole :=
  vecB GenF.Layouts.ColumnClaim.byteSize
    (fun c => oldBlocks (hcap m (c + GenF.Layouts.ColumnClaim.point)) (hptr m (c + GenF.Layouts.ColumnClaim.point))
      GenF.Layouts.E.byteSize) m a

/-- **The precondition**: the header (`HdrAtN`, 24 bytes), the length at most the capacity, the blocks distinct and
owned. -/
def DropVecColumnClaimPre (live own : List Hole) (regs : Reg → Word) (m : MachineState) : Prop :=
  HdrAtN live (claimsB m (regs .x10).toNat) (regs .x2) (regs .x10).toNat GenF.Layouts.Vec.byteSize ∧
    hlen m (regs .x10).toNat ≤ hcap m (regs .x10).toNat ∧ (claimsB m (regs .x10).toNat).Nodup ∧
    ∀ b ∈ claimsB m (regs .x10).toNat, b ∈ own

/-- **The total contract of `drop_glue::<Vec<ColumnClaim>>`** (owner B2), never stopping. -/
def DropVecColumnClaimC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ live own τ, HoldsTH env p i need
    (fun regs m => DropVecColumnClaimPre live own regs m ∧ HeapPre env.alloc live own τ m)
    (fun regs m _ m' => HeapPost env.alloc live own τ 0 (DropPost live (claimsB m (regs .x10).toNat)) m')
    (HeapW env live own fun _ _ _ => False)

/-! ## `BusLayout` -/

/-- **A `BusLayout`'s blocks** at `a`: `framework`'s buffer, then `tables`'. -/
def busLayoutB (m : MachineState) (a : Nat) : List Hole :=
  oldBlocks (hcap m (a + GenF.Layouts.BusLayout.framework)) (hptr m (a + GenF.Layouts.BusLayout.framework))
      GenF.Layouts.Placement.byteSize ++
    oldBlocks (hcap m (a + GenF.Layouts.BusLayout.tables)) (hptr m (a + GenF.Layouts.BusLayout.tables))
      GenF.Layouts.Placement.byteSize

/-- **The precondition**: the value (`HdrAtN`, 56 bytes), its blocks distinct and owned. -/
def DropBusLayoutPre (live own : List Hole) (regs : Reg → Word) (m : MachineState) : Prop :=
  HdrAtN live (busLayoutB m (regs .x10).toNat) (regs .x2) (regs .x10).toNat GenF.Layouts.BusLayout.byteSize ∧
    (busLayoutB m (regs .x10).toNat).Nodup ∧ ∀ b ∈ busLayoutB m (regs .x10).toNat, b ∈ own

/-- **The total contract of `drop_glue::<BusLayout>`** (owner B2), never stopping. -/
def DropBusLayoutC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ live own τ, HoldsTH env p i need
    (fun regs m => DropBusLayoutPre live own regs m ∧ HeapPre env.alloc live own τ m)
    (fun regs m _ m' => HeapPost env.alloc live own τ 0 (DropPost live (busLayoutB m (regs .x10).toNat)) m')
    (HeapW env live own fun _ _ _ => False)

/-! ## `Enumerate<array::IntoIter<Side, 3>>` -/

/-- A `Side` tuple's size, and where the tuples start (after the `alive` range). -/
abbrev sideBytes : Nat := 80
abbrev sidesAt : Nat := 16

/-- The iterator's `alive.start`. -/
def sideStart (m : MachineState) (a : Nat) : Nat := memNat m a

/-- The iterator's `alive.end`. -/
def sideEnd (m : MachineState) (a : Nat) : Nat := memNat m (a + 8)

/-- **The iterator's remaining blocks** at `a`: tuple `k`'s `Vec<E>` buffer for `k` from `start` to `end`. -/
def sidesB (m : MachineState) (a : Nat) : List Hole :=
  seqB (fun c => oldBlocks (hcap m c) (hptr m c) GenF.Layouts.E.byteSize) (a + sidesAt + sideBytes * sideStart m a)
    sideBytes (sideEnd m a - sideStart m a)

/-- **The precondition**: the iterator (`HdrAtN`, its range and three tuples), `start ≤ end ≤ 3`, the remaining
blocks distinct and owned. -/
def DropSidesPre (live own : List Hole) (regs : Reg → Word) (m : MachineState) : Prop :=
  HdrAtN live (sidesB m (regs .x10).toNat) (regs .x2) (regs .x10).toNat (sidesAt + 3 * sideBytes) ∧
    sideStart m (regs .x10).toNat ≤ sideEnd m (regs .x10).toNat ∧ sideEnd m (regs .x10).toNat ≤ 3 ∧
    (sidesB m (regs .x10).toNat).Nodup ∧ ∀ b ∈ sidesB m (regs .x10).toNat, b ∈ own

/-- **The total contract of `drop_glue::<Enumerate<IntoIter<Side, 3>>>`** (owner B2), never stopping. -/
def DropSidesC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ live own τ, HoldsTH env p i need
    (fun regs m => DropSidesPre live own regs m ∧ HeapPre env.alloc live own τ m)
    (fun regs m _ m' => HeapPost env.alloc live own τ 0 (DropPost live (sidesB m (regs .x10).toNat)) m')
    (HeapW env live own fun _ _ _ => False)

end Rv64mc.ProofF.Drop.Bus
