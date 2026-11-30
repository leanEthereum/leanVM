/-
  Rv64mc.Table.WhirP8P3q2

  `read_ood` (function 47) against its partial contract with the error's payload at the image
  (`Proof/Whir/ReadOodPE.specE`), over the same callees as `Table/WhirP8P2g.readOod`. Left as hypotheses:
  `keccak_f`'s constant tables (`HashT.KeccakTables`) and the allocator's two facts (`hnext`, `hend`), environment
  facts.

  ## Main results

  * `readOodE`
-/

import Rv64mc.Table.WhirP8P2g
import Rv64mc.Proof.Whir.ReadOodPE

namespace Rv64mc.Table.WhirP8P3q2

open MachineChecked.RiscV.Lift Rv64mc.Gen

variable (env : Env) (hd : HashT.KeccakTables env)
  (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
  (hend : env.heapEnd = 0x78000000#64)
include hd hnext hend

/-- **`read_ood` at the image with the error's payload** (function 47). -/
theorem readOodE :
    Proof.Whir.ReadOodPE.specE env (liftProg fns) Idx.Verifier.ReadOod Needs.Verifier.ReadOod :=
  Proof.Whir.ReadOodPE.okE Verifier.ReadOod.tmpl_eq Verifier.ReadOod.wf (by decide) (by decide) (by decide)
    (TranscriptP8P2b.grindCheck env hd) (TranscriptP8P2b.samples env hd hnext hend) (TranscriptP8P2b.nextScalar env hd)

end Rv64mc.Table.WhirP8P3q2

/-- info: 'Rv64mc.Table.WhirP8P3q2.readOodE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.WhirP8P3q2.readOodE
