/-
  Rv64mcFaithful.ProofF.Alloc.DeallocateDefs

  The contract of `linked_list_allocator`'s `HoleList::deallocate` on the faithful image, corrected:
  `Hyps.DeallocSpecT` with one more conjunct in the precondition, the freed block at `bottom` or at least a header
  above it (`DeallocPreC`). Without it the contract is false (`DeallocateCex.deallocSpecT_false`): a block at
  `bottom + 8` in front of the first hole makes `try_insert_back` merge it down to `bottom` but leave its cursor at the
  block, so the code merges from a node the model does not have. Under `Canon` no block starts at `bottom + 8`
  (`Canon.addr_ne`), so the drop sites' precondition still follows from `AllocAt` (`deallocPreC_of_allocAt`).

  ## Main definitions

  * `DeallocPreC`, `DeallocSpecTC`

  ## Main results

  * `deallocPreC_of_allocAt`: the corrected precondition at a drop site's free of an owned block
-/

import Rv64mcFaithful.ProofF.Alloc.Hyps

namespace Rv64mc.ProofF.Alloc.Deallocate

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Alloc.Hyps

/-- **`deallocate`'s corrected precondition**: `DeallocPre`, and the freed block at `bottom` or at least a header
above it, where `check_merge_bottom` keeps the node's address. -/
def DeallocPreC (env : EnvH) (l : HoleList) (regs : Reg → Word) (m : MachineState) : Prop :=
  DeallocPre env l regs m ∧ ((regs .x11).toNat = l.bottom ∨ l.bottom + 16 ≤ (regs .x11).toNat)

/-- **The corrected total contract of `HoleList::deallocate`**: `DeallocSpecT` from `DeallocPreC`. -/
def DeallocSpecTC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ l, HoldsTH env p i need (DeallocPreC env l) (DeallocPost l) (DeallocW env l) (DeallocStop l)

/-- **The corrected precondition at a drop site's free** of a block in use: no block in use starts 8 bytes above
`bottom`. -/
theorem deallocPreC_of_allocAt {env : EnvH} {m : MachineState} {h : LHeap} {live : List Hole} {b : Hole}
    {regs : Reg → Word} (hae : env.alloc = AllocEnv.image) (hat : AllocAt env.alloc m h live) (hb : b ∈ live)
    (hself : (regs .x10).toNat = env.alloc.heap + 8) (hptr : (regs .x11).toNat = b.addr)
    (hs : alignSize (regs .x13).toNat = b.size) (hal : (regs .x12).toNat ∣ 8) : DeallocPreC env h.list regs m := by
  refine ⟨deallocPre_of_allocAt hae hat hb hself hptr hs hal, ?_⟩
  obtain ⟨⟨-, -, hc, -⟩, -⟩ := hat
  have hk := hc.block b hb
  have hne := hc.addr_ne (List.mem_append_right _ hb)
  have := hc.align.1
  rw [hptr]
  omega

end Rv64mc.ProofF.Alloc.Deallocate
