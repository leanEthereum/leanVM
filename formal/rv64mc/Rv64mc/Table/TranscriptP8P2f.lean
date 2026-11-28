/-
  Rv64mc.Table.TranscriptP8P2f

  Track P2f's partial contract at the image: `Transcript::merkle` (function 78) against its contract with the
  leaves aligned and a nonzero block length (`Spec.Transcript.Merkle.specAlN`, `Proof.Transcript.MerkleP.ok`), over
  `MerklePath::root`'s contract with the leaf aligned (`Table.MerkleP8P2e.rootAl`) and the partial contracts of
  `memcmp`, `alloc` and `handle_error` (`Table.Runtime`). Left as hypotheses, environment facts as for the total
  contract (`Table.TranscriptT5b.merkle`): `log2_strict`'s two constant tables in the static data
  (`DataRef.InData`), `keccak_f`'s (`HashT.KeccakTables`, through `root`), `NEXT`'s data reference and the heap's
  end. The table's address, aligned and not wrapping, is decided at the image's link.

  ## Main results

  * `merkleAlN`
-/

import Rv64mc.Proof.Transcript.MerkleP
import Rv64mc.Table.MerkleP8P2e
import Rv64mc.Table.Runtime
import Rv64mc.Gen.Link.Verifier.Transcript

namespace Rv64mc.Table.TranscriptP8P2f

open MachineChecked.RiscV.Lift Rv64mc.Gen

variable (env : Env)

/-- **`Transcript::merkle` at the image** (function 78), against its contract with the leaves aligned and a nonzero
    block length. -/
theorem merkleAlN (hd : HashT.KeccakTables env)
    (hdat : DataRef.InData env (Proof.Transcript.MerkleT.tables Verifier.Transcript.Transcript.Merkle.link))
    (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
    (hend : env.heapEnd = 0x78000000#64) :
    Spec.Transcript.Merkle.specAlN env (liftProg fns) Idx.Verifier.Transcript.Transcript.Merkle
      Needs.Verifier.Transcript.Transcript.Merkle :=
  Proof.Transcript.MerkleP.ok Verifier.Transcript.Transcript.Merkle.tmpl_eq Verifier.Transcript.Transcript.Merkle.wf
    (hdat.words (List.mem_cons_self ..)) (hdat.words (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    (by decide) (by decide)
    (needR := Needs.Verifier.Merkle.MerklePath.Root) (needC := Needs.Memcmp)
    (needA := Needs.VerifierRv64.Bump.AsGlobalAlloc.Alloc) (needH := Needs.Alloc.RawVec.HandleError)
    (by decide) (by decide) (by decide) (by decide)
    (MerkleP8P2e.rootAl env hd hnext hend) (Runtime.memcmp env) (Runtime.alloc env hnext hend)
    (Runtime.handleError env)

end Rv64mc.Table.TranscriptP8P2f

/-- info: 'Rv64mc.Table.TranscriptP8P2f.merkleAlN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.TranscriptP8P2f.merkleAlN
