/-
  Rv64mcFaithful.ProofF.Drop.DropGlueClaimDefs

  The contract of `drop_glue::<keccak::Claim>` on the faithful image (`Rv64mc.GenF.Core.Ptr.DropGlueClaim`, 45
  instructions, its only callee `HoleList::deallocate`), over the heap framework, shape `consume` (`WFcommon.md`
  section 2): it frees the three buffers a `keccak::Claim` owns and nothing else.

  **The value** is `Shared/Repr/Keccak.lean`'s `KeccakClaimAtH m a c bs`: the claim `c` at `a`, owning exactly the
  blocks `bs` (each nonempty `Vec<E>`'s buffer, in the order of the fields `mu`, `point`, `weights`, the order the
  drop frees them).

  **The precondition** (`ClaimDropPre`): the claim at `a0`; its 88 bytes 8-aligned, on the caller's stack or inside a
  block in use that is not one of `bs` (`HdrAtN`); `bs` distinct and owned by the call. With `HeapPre` (in
  `ContractTH`), the ghost allocator in memory and the owned blocks in use.

  **The postcondition**: `HeapPost` at drift `0` whose live set is the entry's without exactly `bs`, none of which is
  still in use (`DropPost`, `Drop/DropGlueVecVecFormDefs.lean`). The peak is `0`: the drop allocates nothing.
  `ClaimDropT` is the same with no stop at all (`deallocate`'s panics are ruled out because every block freed is in
  use); `ClaimDropC` (`ContractTH`'s shape, for `ContractTH.call`) follows from it (`ClaimDropT.toC`).

  ## Main definitions

  * `HdrAtN`, `ClaimDropPre`, `ClaimDropT`, `ClaimDropC`

  ## Main results

  * `ClaimDropT.toC`
-/

import Rv64mcFaithful.ProofF.Shared.Repr.Keccak
import Rv64mcFaithful.ProofF.Drop.DropGlueVecVecFormDefs

namespace Rv64mc.ProofF.Drop.Claim

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff LeanVM.Protocol.Verifier
open Rv64mc.ProofF.Shared (KeccakClaimAtH)
open Rv64mc.ProofF.Drop.VecVecForm (DropPost)

/-- **Where an `n`-byte value lies**: 8-aligned, on the caller's stack (at or above `sp`) or inside a block in use
that is not one of the blocks `B` it owns. -/
def HdrAtN (live B : List Hole) (sp : Word) (a n : Nat) : Prop :=
  a % 8 = 0 ∧ ((sp.toNat ≤ a ∧ a + n ≤ 0xc0000000) ∨ ∃ b ∈ live, b ∉ B ∧ b.addr ≤ a ∧ a + n ≤ b.stop)

/-- **The drop's precondition**: the claim `c` at `a0` owning `bs`, where `HdrAtN` says, `bs` distinct and owned. -/
def ClaimDropPre (c : KeccakClaim) (bs : List Hole) (live own : List Hole) (_τ : Nat) (regs : Reg → Word)
    (m : MachineState) : Prop :=
  KeccakClaimAtH m (regs .x10) c bs ∧
    HdrAtN live bs (regs .x2) (regs .x10).toNat GenF.Layouts.KeccakClaim.byteSize ∧ bs.Nodup ∧ ∀ b ∈ bs, b ∈ own

/-- **`drop_glue::<keccak::Claim>`, never stopping**: from the claim at `a0` (`ClaimDropPre`) and `HeapPre`, it returns
with `bs` freed (`HeapPost` at drift `0`, `DropPost`), writing its stack, the allocator's static and the heap outside
the blocks in use it does not own. -/
def ClaimDropT (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ c bs live own τ, HoldsTH env p i need
    (fun regs m => ClaimDropPre c bs live own τ regs m ∧ HeapPre env.alloc live own τ m)
    (fun _ _ _ m' => HeapPost env.alloc live own τ 0 (DropPost live bs) m')
    (HeapW env live own fun _ _ _ => False)

/-- **`drop_glue::<keccak::Claim>`'s total contract** (`ContractTH`, consume, `P = D = 0`), for every claim and the
blocks it owns. -/
def ClaimDropC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ c bs, ContractTH env p i need (ClaimDropPre c bs) (fun live _ _ _ _ _ _ => DropPost live bs)
    (fun _ _ _ => False) (fun _ _ => 0) (fun _ _ => 0)

theorem ClaimDropT.toC {env : EnvH} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : ClaimDropT env p i need) :
    ClaimDropC env p i need := fun c bs live own τ =>
  (h c bs live own τ).mono_stop fun _ _ _ _ _ hs => hs.elim

end Rv64mc.ProofF.Drop.Claim

