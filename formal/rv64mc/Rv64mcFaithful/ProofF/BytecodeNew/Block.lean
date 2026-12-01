/-
  Rv64mcFaithful.ProofF.BytecodeNew.Block

  **One block of `Bytecode::new`** (labels 327 to 758): `Front.BlockStmt` holds, composed from `group_by_word`'s
  region (`Grp.group_ok`, label 327 to `GrpOut` at 577 or `ZeroOut` at 594) and `block_members`' second half
  (`Members.members_ok`, `Members.members_zero_ok`, to `BlkOut` at 759). The grouping's stop, where the block's
  trace up to the drop of the pairs fails, is a stop of the whole block's trace `blockMembersT` (`bm_none`: that
  prefix is a prefix of `blockMembersT`'s ops by `membersOps_split`, and `run_append_none` carries the failure).

  ## Main results

  * `blockStmt`
-/

import Rv64mcFaithful.ProofF.BytecodeNew.Group.Block
import Rv64mcFaithful.ProofF.BytecodeNew.Members.Block
import Rv64mcFaithful.ProofF.BytecodeNew.Front.Whole

namespace Rv64mc.ProofF.BytecodeNew.Blk

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.Heap.BlockMembers Rv64mc.ProofF.Heap
open Rv64mc.ProofF.BytecodeNew.Members (P0 bm_none)
open Rv64mc.ProofF.Alloc.Hyps (GrowOneSpecT RustAllocSpecT DoReserveSpecT)
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT)
open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC)
open Rv64mc.GenF.Verifier.Bytecode.Bytecode.New (Link tmpl)

/-- The stack one block's callees need: `memset`, `memcpy`, `deallocate`, `__rust_alloc`, `do_reserve_and_handle`
and the two `grow_one`s. -/
def needBlk (needS needC needD needA needR needM needP : Nat) : Nat :=
  max needS (max needC (max needD (max needA (max needR (max needM needP)))))

/-- **One block of `Bytecode::new` meets `BlockStmt`**: from `BlkIn` (label 327) to `BlkOut` (label 759), or a stop
only where the block's trace `blockMembersT` fails, from the allocator's and `memset`'s, `memcpy`'s (`MemcpyH`) and
`halt`'s contracts. -/
theorem blockStmt {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) (hae : env.alloc = AllocEnv.image) (haff : AffSpecT env p L.allocateFirstFit.idx)
    {needS needC needD needA needR needM needP : Nat} (hset : MemsetH env p L.memset.idx needS)
    (hcpy : MemcpyH env p L.memcpy.idx needC) (hdea : DeallocSpecTC env p L.deallocate.idx needD)
    (hhalt : HaltH env p L.halt.idx) (hra : RustAllocSpecT env p L.rustAlloc.idx needA)
    (hres : DoReserveSpecT env p L.doReserveAndHandleGlobal.idx needR)
    (hgM : GrowOneSpecT env 8 32 p L.rawVecFoldRound_GrowOne.idx needM)
    (hgP : GrowOneSpecT env 2 2 p L.rawVecU16_GrowOne.idx needP) :
    Front.BlockStmt env p i (needBlk needS needC needD needA needR needM needP) := by
  intro sp res base bp ws bi E h₀ Q ret top rest R M _ hsl hsp hal hw hstop hx hI
  unfold needBlk at hsl
  have F : Fx env p i L needS needC needD sp :=
    ⟨hp, hL, hae, haff, hset, hcpy, hdea, hhalt, by omega, hal, by omega⟩
  have hstp : Members.Stp p Q (blk ws bi) h₀ := hstop
  refine Grp.group_ok F hra hres hgM hgP (by omega) (by omega) (by omega) (by omega) hw
    (fun fr st r' m' h2 hn ha => hstop fr st r' m' h2 ?_ ha)
    (Members.members_ok F hra (by omega) hw hstp hx) (Members.members_zero_ok F hra (by omega) hw hstp hx) R hI
  exact bm_none (a := []) (List.nil_append _) (by rw [List.append_nil]; exact hn)

end Rv64mc.ProofF.BytecodeNew.Blk

/-- info: 'Rv64mc.ProofF.BytecodeNew.Blk.blockStmt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.BytecodeNew.Blk.blockStmt
