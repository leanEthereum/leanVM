/-
  Rv64mcFaithful.ProofF.Alloc.AllocateFirstFitDefs

  The contract of `linked_list_allocator`'s `HoleList::allocate_first_fit` on the faithful image
  (`Rv64mc.GenF.LinkedListAllocator.Hole.HoleList.AllocateFirstFit`, 79 instructions, a leaf), against the model's
  `firstFit` (`Heap/Llff.lean`) and the headers in memory (`HolesAt`, with `Hole`'s `size` at 0 and `next` at 8, the
  offsets the code uses).

  **The arguments** (`allocate_first_fit(&mut self, layout) -> Result<(NonNull<u8>, Layout), ()>`): `a0` the
  result's address (24 bytes: the pointer, the layout's `align`, its `size`; `Err` is `align = 0`, the niche), `a1`
  `self` (the `HoleList`, whose `first` node's `next` word is at `self + 8`), `a2` the alignment, `a3` the size.

  **The precondition** (`AffPre`): the hole list `hs` (a ghost, quantified outside the contract) is in memory
  (`HolesAt`), its holes 8-aligned, at least 16 bytes, multiples of 8, inside the heap and pairwise disjoint
  (`HolesOk`, what `Canon` gives); `self`'s two words inside the allocator's static; the result's three words on the
  caller's stack; the alignment divides 8 and the layout is valid (`size + align ≤ 2^63`).

  **The postcondition** (`AffPost`): where `firstFit` finds a block, the result is `Ok` with its address, the
  alignment and the aligned size, and the new hole list is in memory; where it does not, the result is `Err` and the
  hole list is unchanged.

  **The write set** (`AffW`): the result's three words, `self`'s `next` word, and the bytes of the holes.

  ## Main definitions

  * `HolesOk`, `AffPre`, `AffPost`, `AffW`, `AffSpecT`
-/

import Rv64mc.CoreH.Contract
import Rv64mc.GenF.Tmpl.LinkedListAllocator.Hole.HoleList.AllocateFirstFit

namespace Rv64mc.ProofF.Alloc.AllocateFirstFit

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff

/-- **The hole list's shape**, as `Canon` gives it: every hole 8-aligned, at least a header, a multiple of 8, inside
`[lo, hi)`, and the holes pairwise disjoint. -/
def HolesOk (lo hi : Nat) (hs : List Hole) : Prop :=
  (∀ h ∈ hs, h.addr % 8 = 0 ∧ 16 ≤ h.size ∧ h.size % 8 = 0 ∧ lo ≤ h.addr ∧ h.stop ≤ hi) ∧ hs.Pairwise Disj

/-- **`allocate_first_fit`'s precondition** over the ghost hole list `hs`. -/
def AffPre (env : EnvH) (hs : List Hole) (regs : Reg → Word) (m : MachineState) : Prop :=
  HolesAt (memNat m) 0 8 ((regs .x11).toNat + 8) hs ∧ HolesOk env.alloc.bottom env.alloc.top hs ∧
    env.alloc.heap ≤ (regs .x11).toNat ∧ (regs .x11).toNat + 16 ≤ env.alloc.heap + env.alloc.statSize ∧
    (regs .x11).toNat % 8 = 0 ∧
    env.stackLimit.toNat ≤ (regs .x10).toNat ∧ (regs .x10).toNat + 24 ≤ 0xc0000000 ∧ (regs .x10).toNat % 8 = 0 ∧
    (regs .x12).toNat ∣ 8 ∧ (regs .x13).toNat + (regs .x12).toNat ≤ 2 ^ 63

/-- **`allocate_first_fit`'s postcondition**: `firstFit`'s result in the result's words and the headers. -/
def AffPost (hs : List Hole) (regs : Reg → Word) (_m : MachineState) (_r' : Reg → Word) (m' : MachineState) :
    Prop :=
  match firstFit hs (alignSize (regs .x13).toNat) (regs .x12).toNat with
  | some (p, hs') =>
    memNat m' (regs .x10).toNat = p ∧ memNat m' ((regs .x10).toNat + 8) = (regs .x12).toNat ∧
      memNat m' ((regs .x10).toNat + 16) = alignSize (regs .x13).toNat ∧
      HolesAt (memNat m') 0 8 ((regs .x11).toNat + 8) hs'
  | none => memNat m' ((regs .x10).toNat + 8) = 0 ∧ HolesAt (memNat m') 0 8 ((regs .x11).toNat + 8) hs

/-- **`allocate_first_fit`'s write set**: the result's words, `self`'s `next` word, the holes' bytes. -/
def AffW (hs : List Hole) (regs : Reg → Word) (_m : MachineState) (a : Word) : Prop :=
  a = regs .x10 ∨ a = regs .x10 + 8 ∨ a = regs .x10 + 16 ∨ a = regs .x11 + 8 ∨ ∃ h ∈ hs, h.Mem a.toNat

/-- **The total contract of `allocate_first_fit`**, with no stack and no stop. -/
def AffSpecT (env : EnvH) (p : Lprog (Op Reg) Reg) (i : Nat) : Prop :=
  ∀ hs, HoldsTH env p i 0 (AffPre env hs) (AffPost hs) (AffW hs)

end Rv64mc.ProofF.Alloc.AllocateFirstFit
