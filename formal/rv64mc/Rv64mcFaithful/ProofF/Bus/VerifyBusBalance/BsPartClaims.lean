/-
  Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.BsPartClaims

  **The claims' blocks in the drop's order** (wave B2): the four claims at `sp + 0x308` that the cuts from `Cl` on
  state (`ClaimsAt`, through `VecAtH`) own the blocks `Drop.Bus.claimsB` lists, up to order, and their header is the
  drop's precondition's (`hlen ≤ hcap`, the capacity four). The `Err` exits use it to reach `E57`, `E60` and `E62`.

  ## Main results

  * `claims_claimsB`: `claimsB` a permutation of a `ColumnClaimsAtH`'s blocks, and its header
  * `claimsB_of`: the same from `ClaimsAt`
-/

import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.Cut
import Rv64mcFaithful.ProofF.Drop.DropGlueBusDefs
import Rv64mcFaithful.ProofF.Shared.Lemmas.DropBridge

namespace Rv64mc.ProofF.Bus.VerifyBusBalance

open RiscvZkvm.Rv64 Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Shared
open LeanVM.Protocol.Verifier
open Rv64mc.ProofF.Alloc.Hyps (oldBlocks)
open Rv64mc.ProofF.Drop.VecVecForm (hcap hptr hlen)
open Rv64mc.ProofF.Layout.DropBridge (vecB_perm oldBlocks_eq vec_header hcap_eq ofNat_add ofNat_toNat)

/-- **A `Vec<ColumnClaim>`'s blocks in the drop's order**: `claimsB` at its header's address is a permutation of
the blocks `ColumnClaimsAtH` names, and its length is within its capacity. -/
theorem claims_claimsB {M : MachineState} {a : Word} {cs : List ColumnClaim} {bk : List Hole}
    (h : ColumnClaimsAtH M a cs bk) :
    (Drop.Bus.claimsB M a.toNat).Perm bk ∧ hlen M a.toNat ≤ hcap M a.toNat := by
  refine ⟨vecB_perm (by decide) (fun c' p x eb hc he => ?_) (ofNat_toNat a) h, ?_⟩
  · exact .of_eq (oldBlocks_eq (by decide) (ofNat_add hc _) he.1)
  · obtain ⟨-, -, hL, hle, -⟩ := vec_header (ofNat_toNat a) h
    omega

/-- **The cuts' claims in the drop's order**: `ClaimsAt`'s blocks `bk` are `claimsB`'s at `sp + 0x308`, up to
order; its length is within its capacity, which is four. -/
theorem claimsB_of {R0 : Reg → Word} {live : List Hole} {m : MachineState} {cs : List ColumnClaim}
    {bk : List Hole} (h : ClaimsAt R0 live m cs bk) :
    (Drop.Bus.claimsB m (spOf R0 + 0x308#64).toNat).Perm bk ∧
      hlen m (spOf R0 + 0x308#64).toNat ≤ hcap m (spOf R0 + 0x308#64).toNat ∧
      hcap m (spOf R0 + 0x308#64).toNat = 4 := by
  obtain ⟨h1, h2⟩ := claims_claimsB h.1
  refine ⟨h1, h2, ?_⟩
  rw [hcap_eq (ofNat_toNat _)]
  simp only [GenF.Layouts.Vec.cap, BitVec.add_zero, h.2.1]
  rfl

end Rv64mc.ProofF.Bus.VerifyBusBalance

/-- info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.claimsB_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Bus.VerifyBusBalance.claimsB_of
