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

  * `hcap`, `hptr`, `hlen`, `seqB`, `vecB`, `usizeB`, `formB`, `formsB`, `vvB`
  * `formOk`, `formsOk`, `vvOk`, `HdrAt`, `DropPre`, `DropPost`, `DropSpecT`
-/

import Rv64mcFaithful.ProofF.Alloc.DeallocateDefs

namespace Rv64mc.ProofF.Drop.VecVecForm

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Alloc.Hyps (oldBlocks)

/-- A `Vec`'s capacity, its header at `a`. -/
def hcap (m : MachineState) (a : Nat) : Nat := memNat m a

/-- A `Vec`'s pointer. -/
def hptr (m : MachineState) (a : Nat) : Nat := memNat m (a + 8)

/-- A `Vec`'s length. -/
def hlen (m : MachineState) (a : Nat) : Nat := memNat m (a + 16)

/-- The blocks of `n` elements of `sz` bytes from `c`, each element's (`f`) in order. -/
def seqB (f : Nat → List Hole) (c sz : Nat) : Nat → List Hole
  | 0 => []
  | n + 1 => f c ++ seqB f (c + sz) sz n

/-- The blocks a `Vec` of `sz`-byte elements at `a` owns: its elements', then its buffer. -/
def vecB (sz : Nat) (f : Nat → List Hole) (m : MachineState) (a : Nat) : List Hole :=
  seqB f (hptr m a) sz (hlen m a) ++ oldBlocks (hcap m a) (hptr m a) sz

/-- A monomial `Vec<usize>`'s buffer. -/
def usizeB (m : MachineState) (a : Nat) : List Hole := oldBlocks (hcap m a) (hptr m a) 8

/-- A `Form`'s blocks: its terms' monomials, then the terms' buffer. -/
def formB (m : MachineState) (a : Nat) : List Hole := vecB 40 (usizeB m) m a

/-- A `Vec<Form>`'s blocks. -/
def formsB (m : MachineState) (a : Nat) : List Hole := vecB 24 (formB m) m a

/-- **A `Vec<Vec<Form>>`'s blocks**, in the order the drop frees them. -/
def vvB (m : MachineState) (a : Nat) : List Hole := vecB 24 (formsB m) m a

/-- A `Form`'s terms: the length at most the capacity. -/
def formOk (m : MachineState) (a : Nat) : Prop := hlen m a ≤ hcap m a

/-- A `Vec<Form>`: the length at most the capacity, every element a `Form`. -/
def formsOk (m : MachineState) (a : Nat) : Prop :=
  hlen m a ≤ hcap m a ∧ ∀ j < hlen m a, formOk m (hptr m a + 24 * j)

/-- A `Vec<Vec<Form>>`: the length at most the capacity, every element a `Vec<Form>`. -/
def vvOk (m : MachineState) (a : Nat) : Prop :=
  hlen m a ≤ hcap m a ∧ ∀ k < hlen m a, formsOk m (hptr m a + 24 * k)

/-- **Where the header lies**: 8-aligned, on the caller's stack (at or above `sp`) or inside a block in use that is
not one of the blocks `B` the vector owns. The drop reads the capacity last, after freeing `B`. -/
def HdrAt (live B : List Hole) (sp : Word) (a : Nat) : Prop :=
  a % 8 = 0 ∧ ((sp.toNat ≤ a ∧ a + 24 ≤ 0xc0000000) ∨ ∃ b ∈ live, b ∉ B ∧ b.addr ≤ a ∧ a + 24 ≤ b.stop)

/-- **The drop's precondition** over the ghost live set and owned blocks: the header where `HdrAt` says, the lengths
within the capacities, the vector's blocks distinct and owned. -/
def DropPre (live own : List Hole) (regs : Reg → Word) (m : MachineState) : Prop :=
  HdrAt live (vvB m (regs .x10).toNat) (regs .x2) (regs .x10).toNat ∧ vvOk m (regs .x10).toNat ∧
    (vvB m (regs .x10).toNat).Nodup ∧ ∀ b ∈ vvB m (regs .x10).toNat, b ∈ own

/-- **The drop's relation to the live set** (R2-5): exactly the vector's blocks `B` removed, none left in use. -/
def DropPost (live B live' : List Hole) : Prop := live' = live.diff B ∧ ∀ b ∈ B, b ∉ live'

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
