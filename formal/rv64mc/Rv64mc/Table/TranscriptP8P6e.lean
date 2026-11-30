/-
  Rv64mc.Table.TranscriptP8P6e

  `Transcript::next_scalars` (function 44) against its partial contract with the error's payload at the image
  (`Proof/Transcript/NextScalarsPE.specE`), over the same callees as `Table/TranscriptP8P2h.nextScalars`. Left as
  hypotheses: `keccak_f`'s constant tables (`HashT.KeccakTables`) and `alloc`'s two facts about the image (`hnext`,
  `hend`), environment facts.

  ## Main results

  * `nextScalarsE`
-/

import Rv64mc.Table.TranscriptP8P2h
import Rv64mc.Proof.Transcript.NextScalarsPE

namespace Rv64mc.Table.TranscriptP8P6e

open MachineChecked.RiscV.Lift Rv64mc.Gen

variable (env : Env) (hd : HashT.KeccakTables env)
  (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
  (hend : env.heapEnd = 0x78000000#64)
include hd hnext hend

/-- **`Transcript::next_scalars` at the image with the error's payload** (function 44). -/
theorem nextScalarsE :
    Proof.Transcript.NextScalarsPE.specE env (liftProg fns) Idx.Verifier.Transcript.Transcript.NextScalars
      Needs.Verifier.Transcript.Transcript.NextScalars :=
  Proof.Transcript.NextScalarsPE.okE Verifier.Transcript.Transcript.NextScalars.tmpl_eq
    Verifier.Transcript.Transcript.NextScalars.wf (by decide) (by decide) (by decide) (by decide)
    (by rw [hend]; decide) (TranscriptP8P2g.scalarsIter env hd) (Table.Runtime.alloc env hnext hend)
    (AllocP8P2h.reserveEA env hnext hend) (Table.Runtime.handleError env)

end Rv64mc.Table.TranscriptP8P6e

/-- info: 'Rv64mc.Table.TranscriptP8P6e.nextScalarsE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.TranscriptP8P6e.nextScalarsE
