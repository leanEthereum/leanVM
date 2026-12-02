/-
  Rv64mcFaithful.ProofF.Drop.DropGlueLayoutDefs

  The contract of `drop_glue::<Layout>` on the faithful image (`Rv64mc.GenF.Core.Ptr.DropGlueLayout`, 96
  instructions; callees `deallocate`, `drop_glue::<Vec<Vec<Form>>>`, `drop_glue::<Vec<BusBlock>>`), in `DropSpecT`'s
  shape (`DropGlueVecVecFormDefs.lean`): every block the `Layout` owns is owned by the call and freed, drift `0`, no
  stop. The bytecode it borrows is not dropped.

  **The blocks, in the order the drop frees them** (`layoutB`, offsets `GenF.Layouts.Layout`, `Table`): per `Table`
  (80 bytes) its `padding: Vec<E>`'s buffer (`alignSize (16 cap)`), then its `flushes.push` and `flushes.pull`
  (`vvB`, at offsets 24 and 48); then the tables' buffer (`alignSize (80 cap)`); then `push`, `pull`, `count`
  (`bbB`, at 24, 48, 72); then the buffers of `placements` (24-byte elements, at 96) and `table_log_heights` (8-byte,
  at 120). The drop reads a plain vector's capacity and pointer only.

  ## Main definitions

  * `tableB`, `layoutB`, `tableOk`, `layoutOk`, `LHdrAt`, `DropLayoutPre`, `DropLayoutSpecT`
-/

import Rv64mcFaithful.ProofF.Drop.DropGlueVecBusBlockDefs

namespace Rv64mc.ProofF.Drop.VecVecForm

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Alloc.Hyps (oldBlocks)

/-- **A `Table`'s blocks**: its padding row's buffer, then its push and pull `Vec<Vec<Form>>`s'. -/
def tableB (m : MachineState) (t : Nat) : List Hole :=
  oldBlocks (hcap m t) (hptr m t) 16 ++ vvB m (t + 24) ++ vvB m (t + 48)

/-- **A `Layout`'s blocks**, in the order the drop frees them. -/
def layoutB (m : MachineState) (a : Nat) : List Hole :=
  vecB 80 (tableB m) m a ++ bbB m (a + 24) ++ bbB m (a + 48) ++ bbB m (a + 72) ++
    oldBlocks (hcap m (a + 96)) (hptr m (a + 96)) 24 ++ oldBlocks (hcap m (a + 120)) (hptr m (a + 120)) 8

/-- A `Table`'s flushes: each a `Vec<Vec<Form>>`. -/
def tableOk (m : MachineState) (t : Nat) : Prop := vvOk m (t + 24) ∧ vvOk m (t + 48)

/-- A `Layout`: its tables' length at most their capacity, each table's flushes, and the three bus sides. -/
def layoutOk (m : MachineState) (a : Nat) : Prop :=
  hlen m a ≤ hcap m a ∧ (∀ k < hlen m a, tableOk m (hptr m a + 80 * k)) ∧ bbOk m (a + 24) ∧ bbOk m (a + 48) ∧
    bbOk m (a + 72)

/-- **Where the `Layout`'s 192 bytes lie**: 8-aligned, on the caller's stack or inside a block in use that is not
one of the blocks `B` the `Layout` owns. -/
def LHdrAt (live B : List Hole) (sp : Word) (a : Nat) : Prop :=
  a % 8 = 0 ∧ ((sp.toNat ≤ a ∧ a + 192 ≤ 0xc0000000) ∨ ∃ b ∈ live, b ∉ B ∧ b.addr ≤ a ∧ a + 192 ≤ b.stop)

/-- **The drop's precondition**: the header where `LHdrAt` says, the lengths within the capacities, the blocks
distinct and owned. -/
def DropLayoutPre (live own : List Hole) (regs : Reg → Word) (m : MachineState) : Prop :=
  LHdrAt live (layoutB m (regs .x10).toNat) (regs .x2) (regs .x10).toNat ∧ layoutOk m (regs .x10).toNat ∧
    (layoutB m (regs .x10).toNat).Nodup ∧ ∀ b ∈ layoutB m (regs .x10).toNat, b ∈ own

/-- **The total contract of `drop_glue::<Layout>`**, with `need` bytes of stack, never stopping: from the `Layout` at
`a0` (`DropLayoutPre`) and the ghost allocator in memory, it returns with the allocator in memory and the `Layout`'s
blocks freed (`HeapPost` at drift `0`, `DropPost`), writing its stack, the allocator's static and the heap outside
the blocks in use it does not own. Owner's theorem: `Drop.VecVecForm.layout_total_image`. -/
def DropLayoutSpecT (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ live own τ, HoldsTH env p i need
    (fun regs m => DropLayoutPre live own regs m ∧ HeapPre env.alloc live own τ m)
    (fun regs m _ m' => HeapPost env.alloc live own τ 0 (DropPost live (layoutB m (regs .x10).toNat)) m')
    (HeapW env live own fun _ _ _ => False)

end Rv64mc.ProofF.Drop.VecVecForm
