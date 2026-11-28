/-
  Rv64mc.Table.MerkleP8P2e

  Track P2e's partial contracts at the image: `MerklePath::root` (function 119) against its contract with the leaf
  aligned (`Spec.Merkle.Root.specAl`, `Proof.Merkle.RootP.ok`), over `hash_leaf`'s and `hash_pair`'s corrected
  contracts (`Table.MerkleP8P2d.hashLeafAl`, `hashPairS`) and `memcpy`'s partial one (`Table.RuntimeP8P1.memcpy`),
  whose hypotheses it takes: `keccak_f`'s tables (`HashT.KeccakTables`), `NEXT`'s data reference (`hnext`) and the
  heap's end (`hend`), environment facts.

  ## Main results

  * `rootAl`
-/

import Rv64mc.Proof.Merkle.RootP
import Rv64mc.Table.MerkleP8P2d

namespace Rv64mc.Table.MerkleP8P2e

open MachineChecked.RiscV.Lift Rv64mc.Gen

variable (env : Env)

/-- **`MerklePath::root` at the image** (function 119), against its contract with the leaf aligned. -/
theorem rootAl (hd : HashT.KeccakTables env)
    (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
    (hend : env.heapEnd = 0x78000000#64) :
    Spec.Merkle.Root.specAl env (liftProg fns) Idx.Verifier.Merkle.MerklePath.Root
      Needs.Verifier.Merkle.MerklePath.Root :=
  Proof.Merkle.RootP.ok Verifier.Merkle.MerklePath.Root.tmpl_eq Verifier.Merkle.MerklePath.Root.wf (by decide)
    (by decide) (by decide) (MerkleP8P2d.hashLeafAl env hd hnext hend) (MerkleP8P2d.hashPairS env hd hnext)
    (RuntimeP8P1.memcpy env)

end Rv64mc.Table.MerkleP8P2e

/-- info: 'Rv64mc.Table.MerkleP8P2e.rootAl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.MerkleP8P2e.rootAl
