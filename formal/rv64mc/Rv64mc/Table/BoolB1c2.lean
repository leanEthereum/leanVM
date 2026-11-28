/-
  Rv64mc.Table.BoolB1c2

  `MainSpecB`'s second contracts of wave 8's track B1c for the Merkle functions at the image (`liftProg Gen.fns`),
  next to `BoolB1c.lean`, each over every `env` with environment facts that do not read the heap's end (`keccak_f`'s
  tables, `HashT.KeccakTables`, and `NEXT`'s data reference `hnext`), and each with its `within` corollary (heap use,
  `HoldsT.within`, from the preconditions with the digest's slot `Placed`):

  * `hashLeafB`, `hashLeafW`: `hash_leaf` with no abort under `Fits` of `32 n + 32`; heap use that budget.
  * `rootB`, `rootW`: `MerklePath::root` with no abort under `Fits` of `hash_leaf`'s budget over the leaf's length;
    heap use that budget.

  ## Main results

  * the theorems above
-/

import Rv64mc.Table.MerkleT
import Rv64mc.Table.BoolB1a
import Rv64mc.Proof.Merkle.RootB

namespace Rv64mc.Table.BoolB1c2

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Merkle

variable (env : Env) (hd : HashT.KeccakTables env)
  (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
include hd hnext

theorem hashLeafB : HashLeafB.specB env (liftProg fns) Idx.Verifier.Merkle.HashLeaf Needs.Verifier.Merkle.HashLeaf :=
  HashLeafB.total env _ _ _ Verifier.Merkle.HashLeaf.tmpl_eq Verifier.Merkle.HashLeaf.wf (by decide) (by decide)
    (by decide) (by decide) (by decide) (BoolB1a.allocW env hnext) (RuntimeT.handleError env)
    (BoolB1a.reserveU8B env hnext) (CopyUseT.memcpy env) (HashT.keccakHashT env hd)

theorem hashLeafW :
    HoldsT env (liftProg fns) Idx.Verifier.Merkle.HashLeaf Needs.Verifier.Merkle.HashLeaf (HashLeafB.PreBP env)
      (fun r m _ m' => True ∧ (env.next m').toNat ≤ (env.next m).toNat + HashLeafB.hlBudget r m)
      (fun regs _ => Spec.Hash.DigestOut (regs .x10)) :=
  HoldsT.within (Pre := HashLeafB.PreBP) (HashLeafB.totalP (hashLeafB env hd hnext))
    (fun hE => HashLeafB.totalP (hashLeafB (env.lowerHeap hE) hd hnext))
    fun _ _ _ _ _ h hE => HashLeafB.preBP_lower h hE

theorem rootB :
    RootB.specB env (liftProg fns) Idx.Verifier.Merkle.MerklePath.Root Needs.Verifier.Merkle.MerklePath.Root :=
  RootB.total env _ _ _ Verifier.Merkle.MerklePath.Root.tmpl_eq Verifier.Merkle.MerklePath.Root.wf (by decide)
    (by decide) (by decide) (hashLeafB env hd hnext) (MerkleT.hashPair env hd) (CopyUseT.memcpy env)

theorem rootW :
    HoldsT env (liftProg fns) Idx.Verifier.Merkle.MerklePath.Root Needs.Verifier.Merkle.MerklePath.Root
      (RootB.PreBP env) (fun r m _ m' => True ∧ (env.next m').toNat ≤ (env.next m).toNat + RootB.rootBudget r m)
      (fun regs _ => Spec.Hash.DigestOut (regs .x10)) :=
  HoldsT.within (Pre := RootB.PreBP) (RootB.totalP (rootB env hd hnext))
    (fun hE => RootB.totalP (rootB (env.lowerHeap hE) hd hnext)) fun _ _ _ _ _ h hE => RootB.preBP_lower h hE

end Rv64mc.Table.BoolB1c2

/-- info: 'Rv64mc.Table.BoolB1c2.hashLeafB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1c2.hashLeafB

/-- info: 'Rv64mc.Table.BoolB1c2.hashLeafW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1c2.hashLeafW

/-- info: 'Rv64mc.Table.BoolB1c2.rootB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1c2.rootB

/-- info: 'Rv64mc.Table.BoolB1c2.rootW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1c2.rootW
