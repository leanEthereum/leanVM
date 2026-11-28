/-
  Rv64mc.Table.WhirP8P2g

  The partial contracts of the WHIR family's transcript readers at the image (`liftProg Gen.fns`), over the sponge
  chain with `keccak_f` proved (`Table/TranscriptP8P2b`): `read_ood` (`Spec.Whir.Transcript.readOodSpec`, from
  `Proof/Whir/ReadOodP`), windows-free. Left as hypotheses: `keccak_f`'s constant tables (`HashT.KeccakTables`) and
  the allocator's two facts (`hnext`, `hend`), environment facts.

  ## Main results

  * `readOod`
-/

import Rv64mc.Table.TranscriptP8P2b
import Rv64mc.Proof.Whir.ReadOodP
import Rv64mc.Gen.Link.Verifier

namespace Rv64mc.Table.WhirP8P2g

open MachineChecked.RiscV.Lift Rv64mc.Gen

variable (env : Env) (hd : HashT.KeccakTables env)
include hd

/-- **`read_ood` at the image** (function 47). -/
theorem readOod (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
    (hend : env.heapEnd = 0x78000000#64) :
    Spec.Whir.Transcript.readOodSpec env (liftProg fns) Idx.Verifier.ReadOod Needs.Verifier.ReadOod :=
  Proof.Whir.ReadOodP.ok Verifier.ReadOod.tmpl_eq Verifier.ReadOod.wf (by decide) (by decide) (by decide)
    (TranscriptP8P2b.grindCheck env hd) (TranscriptP8P2b.samples env hd hnext hend) (TranscriptP8P2b.nextScalar env hd)

end Rv64mc.Table.WhirP8P2g

/-- info: 'Rv64mc.Table.WhirP8P2g.readOod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.WhirP8P2g.readOod
