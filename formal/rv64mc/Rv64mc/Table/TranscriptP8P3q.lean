/-
  Rv64mc.Table.TranscriptP8P3q

  `Transcript::merkle` (function 78) against its partial contract with the error's payload at the image
  (`Proof/Transcript/MerklePE.specAlNE`), over the same callees as `Table/TranscriptP8P2f.merkleAlN`. Left as
  hypotheses, environment facts as there: `log2_strict`'s two constant tables in the static data
  (`DataRef.InData`), `keccak_f`'s (`HashT.KeccakTables`, through `root`), `NEXT`'s data reference and the heap's
  end.

  ## Main results

  * `merkleAlNE`
-/

import Rv64mc.Table.TranscriptP8P2f
import Rv64mc.Proof.Transcript.MerklePE

namespace Rv64mc.Table.TranscriptP8P3q

open MachineChecked.RiscV.Lift Rv64mc.Gen

variable (env : Env)

/-- **`Transcript::merkle` at the image with the error's payload** (function 78), the leaves aligned and the block
    length not zero. -/
theorem merkleAlNE (hd : HashT.KeccakTables env)
    (hdat : DataRef.InData env (Proof.Transcript.MerkleT.tables Verifier.Transcript.Transcript.Merkle.link))
    (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
    (hend : env.heapEnd = 0x78000000#64) :
    Proof.Transcript.MerklePE.specAlNE env (liftProg fns) Idx.Verifier.Transcript.Transcript.Merkle
      Needs.Verifier.Transcript.Transcript.Merkle :=
  Proof.Transcript.MerklePE.okE Verifier.Transcript.Transcript.Merkle.tmpl_eq
    Verifier.Transcript.Transcript.Merkle.wf
    (hdat.words (List.mem_cons_self ..)) (hdat.words (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    (by decide) (by decide)
    (needR := Needs.Verifier.Merkle.MerklePath.Root) (needC := Needs.Memcmp)
    (needA := Needs.VerifierRv64.Bump.AsGlobalAlloc.Alloc) (needH := Needs.Alloc.RawVec.HandleError)
    (by decide) (by decide) (by decide) (by decide)
    (MerkleP8P2e.rootAl env hd hnext hend) (Runtime.memcmp env) (Runtime.alloc env hnext hend)
    (Runtime.handleError env)

end Rv64mc.Table.TranscriptP8P3q

/-- info: 'Rv64mc.Table.TranscriptP8P3q.merkleAlNE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.TranscriptP8P3q.merkleAlNE
