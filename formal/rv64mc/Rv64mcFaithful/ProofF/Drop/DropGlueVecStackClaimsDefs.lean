/-
  Rv64mcFaithful.ProofF.Drop.DropGlueVecStackClaimsDefs

  The contract of `drop_glue::<Vec<(StackWeight, E)>>` on the faithful image
  (`Rv64mc.GenF.Core.Ptr.DropGlueVecTStackWeightEE`, 102 instructions, its only callee `HoleList::deallocate`), shape
  `consume` (`WFcommon.md` section 2): it frees every block the vector owns and nothing else. `walk` calls it.

  **The value** is `Shared/Repr/Multilinear.lean`'s `StackClaimsAtH m a cs bs`: the vector of claims `cs` at `a`,
  owning exactly `bs` (its buffer's block, then each claim's weight's blocks: an `Eq` point's buffer, or a
  `RingWeight`'s point and coefficient buffers for `Ring` and `PlacedRing`). The drop reads each weight's tag word
  (the niche: `Eq` and `Ring` tagged, `PlacedRing` untagged, its word a capacity below `2^60`), frees the weight's
  buffers claim by claim, then the outer buffer; the order of `bs` does not matter to the post.

  **The precondition** (`StackClaimsDropPre`): the vector at `a0`; its 24-byte header 8-aligned, on the caller's stack
  or inside a block in use that is not one of `bs` (`Claim.HdrAtN`); `bs` distinct and owned by the call. With
  `HeapPre` (in `ContractTH`), the ghost allocator in memory and the owned blocks in use.

  **The postcondition**: `HeapPost` at drift `0` whose live set is the entry's without exactly `bs`, none of which is
  still in use (`DropPost`). `StackClaimsDropT` never stops; `StackClaimsDropC` is its `ContractTH` form, `P = D = 0`.

  ## Main definitions

  * `StackClaimsDropPre`, `StackClaimsDropT`, `StackClaimsDropC`

  ## Main results

  * `StackClaimsDropT.toC`
-/

import Rv64mcFaithful.ProofF.Drop.DropGlueClaimDefs
import Rv64mcFaithful.ProofF.Shared.Repr.Multilinear

namespace Rv64mc.ProofF.Drop.StackClaims

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff LeanVM.Parameters
open Rv64mc.ProofF.Shared (StackClaimsAtH)
open Rv64mc.ProofF.Drop.VecVecForm (DropPost)
open Rv64mc.ProofF.Drop.Claim (HdrAtN)

/-- **The drop's precondition**: the vector of claims `cs` at `a0` owning `bs`, where `HdrAtN` says, `bs` distinct
and owned. -/
def StackClaimsDropPre (cs : List (Model.StackWeightRust × E)) (bs : List Hole) (live own : List Hole) (_τ : Nat)
    (regs : Reg → Word) (m : MachineState) : Prop :=
  StackClaimsAtH m (regs .x10) cs bs ∧ HdrAtN live bs (regs .x2) (regs .x10).toNat GenF.Layouts.Vec.byteSize ∧
    bs.Nodup ∧ ∀ b ∈ bs, b ∈ own

/-- **`drop_glue::<Vec<(StackWeight, E)>>`, never stopping**: from the vector at `a0` (`StackClaimsDropPre`) and
`HeapPre`, it returns with `bs` freed (`HeapPost` at drift `0`, `DropPost`), writing its stack, the allocator's
static and the heap outside the blocks in use it does not own. -/
def StackClaimsDropT (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ cs bs live own τ, HoldsTH env p i need
    (fun regs m => StackClaimsDropPre cs bs live own τ regs m ∧ HeapPre env.alloc live own τ m)
    (fun _ _ _ m' => HeapPost env.alloc live own τ 0 (DropPost live bs) m')
    (HeapW env live own fun _ _ _ => False)

/-- **`drop_glue::<Vec<(StackWeight, E)>>`'s total contract** (`ContractTH`, consume, `P = D = 0`), for every vector
of claims and the blocks it owns. -/
def StackClaimsDropC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ cs bs, ContractTH env p i need (StackClaimsDropPre cs bs) (fun live _ _ _ _ _ _ => DropPost live bs)
    (fun _ _ _ => False) (fun _ _ => 0) (fun _ _ => 0)

theorem StackClaimsDropT.toC {env : EnvH} {p : Lprog (Op Reg) Reg} {i need : Nat}
    (h : StackClaimsDropT env p i need) : StackClaimsDropC env p i need := fun cs bs live own τ =>
  (h cs bs live own τ).mono_stop fun _ _ _ _ _ hs => hs.elim

end Rv64mc.ProofF.Drop.StackClaims
