/-
  Rv64mcFaithful.ProofF.Drop.DropGlueVecPairsDefs

  The contract of `drop_glue::<Vec<(Vec<E>, Vec<E>)>>` on the faithful image
  (`Rv64mc.GenF.Core.Ptr.DropGlueVecTVecEVecEE`, 68 instructions, its only callee `HoleList::deallocate`), shape
  `consume` (`WFcommon.md` section 2): it frees every block the vector owns and nothing else. `walk` calls it.

  **The value** is `Shared/Repr/Keccak.lean`'s `EVecPairsAtH m a ps bs`: the vector of pairs `ps` at `a`, owning
  exactly `bs` (its buffer's block, then each pair's two buffers' blocks). The drop frees each pair's first buffer,
  then its second, pair by pair, then the outer buffer; the order of `bs` does not matter to the post.

  **The precondition** (`VecPairsDropPre`): the vector at `a0`; its 24-byte header 8-aligned, on the caller's stack or
  inside a block in use that is not one of `bs` (`Claim.HdrAtN`); `bs` distinct and owned by the call. With `HeapPre`
  (in `ContractTH`), the ghost allocator in memory and the owned blocks in use.

  **The postcondition**: `HeapPost` at drift `0` whose live set is the entry's without exactly `bs`, none of which is
  still in use (`DropPost`). `VecPairsDropT` never stops; `VecPairsDropC` is its `ContractTH` form, `P = D = 0`.

  ## Main definitions

  * `VecPairsDropPre`, `VecPairsDropT`, `VecPairsDropC`

  ## Main results

  * `VecPairsDropT.toC`
-/

import Rv64mcFaithful.ProofF.Drop.DropGlueClaimDefs

namespace Rv64mc.ProofF.Drop.VecPairs

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff LeanVM.Parameters
open Rv64mc.ProofF.Shared (EVecPairsAtH)
open Rv64mc.ProofF.Drop.VecVecForm (DropPost)
open Rv64mc.ProofF.Drop.Claim (HdrAtN)

/-- **The drop's precondition**: the vector of pairs `ps` at `a0` owning `bs`, where `HdrAtN` says, `bs` distinct and
owned. -/
def VecPairsDropPre (ps : List (List E × List E)) (bs : List Hole) (live own : List Hole) (_τ : Nat)
    (regs : Reg → Word) (m : MachineState) : Prop :=
  EVecPairsAtH m (regs .x10) ps bs ∧ HdrAtN live bs (regs .x2) (regs .x10).toNat GenF.Layouts.Vec.byteSize ∧
    bs.Nodup ∧ ∀ b ∈ bs, b ∈ own

/-- **`drop_glue::<Vec<(Vec<E>, Vec<E>)>>`, never stopping**: from the vector at `a0` (`VecPairsDropPre`) and
`HeapPre`, it returns with `bs` freed (`HeapPost` at drift `0`, `DropPost`), writing its stack, the allocator's
static and the heap outside the blocks in use it does not own. -/
def VecPairsDropT (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ ps bs live own τ, HoldsTH env p i need
    (fun regs m => VecPairsDropPre ps bs live own τ regs m ∧ HeapPre env.alloc live own τ m)
    (fun _ _ _ m' => HeapPost env.alloc live own τ 0 (DropPost live bs) m')
    (HeapW env live own fun _ _ _ => False)

/-- **`drop_glue::<Vec<(Vec<E>, Vec<E>)>>`'s total contract** (`ContractTH`, consume, `P = D = 0`), for every vector
of pairs and the blocks it owns. -/
def VecPairsDropC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ ps bs, ContractTH env p i need (VecPairsDropPre ps bs) (fun live _ _ _ _ _ _ => DropPost live bs)
    (fun _ _ _ => False) (fun _ _ => 0) (fun _ _ => 0)

theorem VecPairsDropT.toC {env : EnvH} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : VecPairsDropT env p i need) :
    VecPairsDropC env p i need := fun ps bs live own τ =>
  (h ps bs live own τ).mono_stop fun _ _ _ _ _ hs => hs.elim

end Rv64mc.ProofF.Drop.VecPairs
