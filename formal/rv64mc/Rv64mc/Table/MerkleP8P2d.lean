/-
  Rv64mc.Table.MerkleP8P2d

  Track P2d's partial contracts at the image: `hash_pair` (function 121) against its corrected contract
  `Spec.Merkle.HashPair.specS` (`Proof.Merkle.HashPairP.ok`), over `memcpy`'s partial contract and `keccak_hash`'s
  corrected one (`Table.HashP8P2c.keccakHashS`), whose hypotheses it takes: `keccak_f`'s tables
  (`HashT.KeccakTables`) and `NEXT`'s data reference (`hnext`), environment facts.

  ## Main results

  * `hashPairS`
-/

import Rv64mc.Proof.Merkle.HashPairP
import Rv64mc.Table.HashP8P2c
import Rv64mc.Gen.Link.Verifier

namespace Rv64mc.Table.MerkleP8P2d

open MachineChecked.RiscV.Lift Rv64mc.Gen

variable (env : Env)

/-- **`hash_pair` at the image** (function 121), against its corrected contract `HashPair.specS`. -/
theorem hashPairS (hd : HashT.KeccakTables env)
    (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr) :
    Spec.Merkle.HashPair.specS env (liftProg fns) Idx.Verifier.Merkle.HashPair Needs.Verifier.Merkle.HashPair :=
  Proof.Merkle.HashPairP.ok Verifier.Merkle.HashPair.tmpl_eq Verifier.Merkle.HashPair.wf (by decide) (by decide)
    (RuntimeP8P1.memcpy env) (HashP8P2c.keccakHashS env hd hnext)

end Rv64mc.Table.MerkleP8P2d

/-- info: 'Rv64mc.Table.MerkleP8P2d.hashPairS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.MerkleP8P2d.hashPairS
