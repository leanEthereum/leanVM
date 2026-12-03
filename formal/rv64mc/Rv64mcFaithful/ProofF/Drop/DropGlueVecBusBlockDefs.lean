/-
  Rv64mcFaithful.ProofF.Drop.DropGlueVecBusBlockDefs

  The contract of `drop_glue::<Vec<BusBlock>>` on the faithful image (`Rv64mc.GenF.Core.Ptr.DropGlueVecBusBlock`,
  122 instructions, its only callee `HoleList::deallocate`), in `DropSpecT`'s shape (`DropGlueVecVecFormDefs.lean`).

  A `BusBlock` is 48 bytes with its `coordinates: Vec<Form>` at offset 0 (`GenF.Layouts.BusBlock`), so the drop is
  `drop_glue::<Vec<Vec<Form>>>`'s with the outer stride 48 for 24: the two templates differ only in the two shifts
  computing that stride and the outer buffer's size. `bbB m a` lists the blocks it frees in order: per `BusBlock`
  its coordinates' blocks (`formsB`), then the outer buffer (`alignSize (48 cap)`).

  ## Main definitions

  * `DropBBPre`, `DropBBSpecT` (`bbB`, `bbOk`: `Shared/Repr/DropBlocks.lean`)
-/

import Rv64mcFaithful.ProofF.Drop.DropGlueVecVecFormDefs

namespace Rv64mc.ProofF.Drop.VecVecForm

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff

/-- **The drop's precondition**: `DropPre`'s, for `bbB` and `bbOk`. -/
def DropBBPre (live own : List Hole) (regs : Reg → Word) (m : MachineState) : Prop :=
  HdrAt live (bbB m (regs .x10).toNat) (regs .x2) (regs .x10).toNat ∧ bbOk m (regs .x10).toNat ∧
    (bbB m (regs .x10).toNat).Nodup ∧ ∀ b ∈ bbB m (regs .x10).toNat, b ∈ own

/-- **The total contract of `drop_glue::<Vec<BusBlock>>`**, with `need` bytes of stack, never stopping: `DropSpecT`
for `bbB`. Owner's theorem: `Drop.VecVecForm.bb_total_image`. -/
def DropBBSpecT (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ live own τ, HoldsTH env p i need
    (fun regs m => DropBBPre live own regs m ∧ HeapPre env.alloc live own τ m)
    (fun regs m _ m' => HeapPost env.alloc live own τ 0 (DropPost live (bbB m (regs .x10).toNat)) m')
    (HeapW env live own fun _ _ _ => False)

end Rv64mc.ProofF.Drop.VecVecForm
