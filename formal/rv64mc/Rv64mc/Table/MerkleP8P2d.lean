/-
  Rv64mc.Table.MerkleP8P2d

  Track P2d's partial contracts at the image: `hash_pair` (function 121) against its corrected contract
  `Spec.Merkle.HashPair.specS` (`Proof.Merkle.HashPairP.ok`), over `memcpy`'s partial contract and `keccak_hash`'s
  corrected one (`Table.HashP8P2c.keccakHashS`), whose hypotheses it takes: `keccak_f`'s tables
  (`HashT.KeccakTables`) and `NEXT`'s data reference (`hnext`), environment facts. `keccak_hash` against its
  contract with empty data anywhere (`Spec.Hash.KeccakHash.specE`, `Proof.Hash.KeccakHashP.okE`), `Vec<u8>::reserve`
  (function 124) against its memory-keeping one (`Spec.Runtime.ReserveSpecK`, `Proof.Runtime.ReserveK.u8_ok`), and
  over them `hash_leaf` (function 120) against its corrected contract `Spec.Merkle.HashLeaf.specAl`
  (`Proof.Merkle.HashLeafP.ok`), which also takes the heap's end (`hend`).

  ## Main results

  * `hashPairS`, `keccakHashE`, `reserveU8K`, `hashLeafAl`
-/

import Rv64mc.Proof.Merkle.HashPairP
import Rv64mc.Proof.Merkle.HashLeafP
import Rv64mc.Proof.Runtime.ReserveK
import Rv64mc.Table.Runtime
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

/-- **`keccak_hash` at the image** (function 122), against its contract with empty data anywhere. -/
theorem keccakHashE (hd : HashT.KeccakTables env)
    (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr) :
    Spec.Hash.KeccakHash.specE env (liftProg fns) Idx.Verifier.Hash.KeccakHash Needs.Verifier.Hash.KeccakHash :=
  Proof.Hash.KeccakHashP.okE (needC := 672) (HashP8P2c.next_aligned env hnext) Verifier.Hash.KeccakHash.tmpl_eq
    Verifier.Hash.KeccakHash.wf (Holds.mono_need (RuntimeP8P1.memcpy env) (by decide))
    (Holds.mono_need (RuntimeP8P1.memset env) (by decide)) (fun ws bs => Holds.mono_need
    (HashP8P2c.xorBlockN env ws bs) (by decide)) (HashP8P2c.keccakFN env hd hnext)

/-- **`Vec<u8>::reserve` at the image** (function 124), keeping the memory when it does not grow. -/
theorem reserveU8K (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
    (hend : env.heapEnd = 0x78000000#64) :
    Spec.Runtime.ReserveSpecK env 1 1 (liftProg fns) Idx.Alloc.Vec.VecU8.Reserve Needs.Alloc.Vec.VecU8.Reserve :=
  Proof.Runtime.ReserveK.u8_ok Alloc.Vec.VecU8.Reserve.link Alloc.Vec.VecU8.Reserve.tmpl_eq
    Alloc.Vec.VecU8.Reserve.wf (RuntimeP8P1.doReserve env hnext hend)

/-- **`hash_leaf` at the image** (function 120), against its corrected contract `HashLeaf.specAl`. -/
theorem hashLeafAl (hd : HashT.KeccakTables env)
    (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
    (hend : env.heapEnd = 0x78000000#64) :
    Spec.Merkle.HashLeaf.specAl env (liftProg fns) Idx.Verifier.Merkle.HashLeaf Needs.Verifier.Merkle.HashLeaf :=
  Proof.Merkle.HashLeafP.ok Verifier.Merkle.HashLeaf.tmpl_eq Verifier.Merkle.HashLeaf.wf (by rw [hend]; decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (Runtime.alloc env hnext hend)
    (Runtime.handleError env) (reserveU8K env hnext hend) (RuntimeP8P1.memcpy env) (keccakHashE env hd hnext)

end Rv64mc.Table.MerkleP8P2d

/-- info: 'Rv64mc.Table.MerkleP8P2d.hashPairS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.MerkleP8P2d.hashPairS

/-- info: 'Rv64mc.Table.MerkleP8P2d.keccakHashE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.MerkleP8P2d.keccakHashE

/-- info: 'Rv64mc.Table.MerkleP8P2d.reserveU8K' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.MerkleP8P2d.reserveU8K

/-- info: 'Rv64mc.Table.MerkleP8P2d.hashLeafAl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.MerkleP8P2d.hashLeafAl
