/-
  Rv64mcFaithful.ProofF.Drop.DropGlueVecVecFormDefs

  The contract of `drop_glue::<Vec<Vec<Form>>>` on the faithful image (`Rv64mc.GenF.Core.Ptr.DropGlueVecVecForm`,
  122 instructions, its only callee `HoleList::deallocate`), over the heap framework (`CoreH/Contract.lean`,
  `Heap/Frame.lean`).

  **The value.** A `Vec<T>` is 24 bytes: `cap` at 0, `ptr` at 8, `len` at 16 (the offsets the code reads). Its
  buffer is the block `⟨ptr, alignSize (size_of T * cap)⟩` where `cap ≠ 0`, none where `cap = 0` (a dangling
  pointer: `oldBlocks`). Four levels own buffers, each freed by the drop with its layout's size and alignment 8:
  the outer `Vec<Vec<Form>>` (24-byte elements), each `Vec<Form>` (24-byte elements), each `Form`, which is its
  `terms: Vec<(Vec<usize>, E)>` (40-byte elements), and each term's monomial `Vec<usize>` (8-byte elements, whose
  `len` the drop does not read). `vvB m a` lists every block the vector at `a` owns, in the order the drop frees
  them (`seqB`: element by element, each element's blocks before the next; a vector's elements before its buffer).

  **The precondition** (`DropPre`): the header 8-aligned, on the caller's stack or inside a block in use that the
  vector does not own (`HdrAt`); every `len` at most its `cap` where the drop reads the elements (`vvOk`); the blocks
  distinct and owned by the call; with `HeapPre`, the ghost allocator in memory and the owned blocks in use.

  **The postcondition** (`DropPost`, review R2-5): `HeapPost` at drift `0`, whose live set is the entry's without
  exactly the vector's blocks, none of which is still in use. With `PostRel` it says the blocks the call does not
  own survive. There is no stop: `deallocate`'s panics are ruled out because every block freed is in use
  (`dealloc_allocAt`).

  ## Main definitions

  * `HdrAt`, `DropPre`, `DropSpecT` (the block lists `vvB` and the rest, `vvOk` and `DropPost`:
    `Shared/Repr/DropBlocks.lean`)
-/

import Rv64mcFaithful.ProofF.Alloc.DeallocateDefs
import Rv64mcFaithful.ProofF.Shared.Repr.DropBlocks

namespace Rv64mc.ProofF.Drop.VecVecForm

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff

/-- **Where the header lies**: 8-aligned, on the caller's stack (at or above `sp`) or inside a block in use that is
not one of the blocks `B` the vector owns. The drop reads the capacity last, after freeing `B`. -/
def HdrAt (live B : List Hole) (sp : Word) (a : Nat) : Prop :=
  a % 8 = 0 ∧ ((sp.toNat ≤ a ∧ a + 24 ≤ 0xc0000000) ∨ ∃ b ∈ live, b ∉ B ∧ b.addr ≤ a ∧ a + 24 ≤ b.stop)

/-- **The drop's precondition** over the ghost live set and owned blocks: the header where `HdrAt` says, the lengths
within the capacities, the vector's blocks distinct and owned. -/
def DropPre (live own : List Hole) (regs : Reg → Word) (m : MachineState) : Prop :=
  HdrAt live (vvB m (regs .x10).toNat) (regs .x2) (regs .x10).toNat ∧ vvOk m (regs .x10).toNat ∧
    (vvB m (regs .x10).toNat).Nodup ∧ ∀ b ∈ vvB m (regs .x10).toNat, b ∈ own

/-- **The total contract of `drop_glue::<Vec<Vec<Form>>>`**, with `need` bytes of stack, never stopping: from the
vector at `a0` (`DropPre`) and the ghost allocator in memory (`HeapPre`), it returns with the allocator in memory
and the vector's blocks freed (`HeapPost` at drift `0`, `DropPost`), writing its stack, the allocator's static and
the heap outside the blocks in use it does not own. -/
def DropSpecT (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ live own τ, HoldsTH env p i need
    (fun regs m => DropPre live own regs m ∧ HeapPre env.alloc live own τ m)
    (fun regs m _ m' => HeapPost env.alloc live own τ 0 (DropPost live (vvB m (regs .x10).toNat)) m')
    (HeapW env live own fun _ _ _ => False)

end Rv64mc.ProofF.Drop.VecVecForm
