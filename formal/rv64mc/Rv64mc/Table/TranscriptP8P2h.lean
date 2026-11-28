/-
  Rv64mc.Table.TranscriptP8P2h

  `Transcript::next_scalars` (function 44) against its partial contract at the image
  (`Spec.Transcript.NextScalars.spec`, from `Proof/Transcript/NextScalarsP`), windows-free, over the iterator's
  (`Table/TranscriptP8P2g.scalarsIter`), `alloc`'s, `Vec<E>::reserve`'s corrected contract
  (`Table/AllocP8P2h.reserveEA`: the grown block 8-aligned) and `handle_error`'s. Left as hypotheses: `keccak_f`'s
  constant tables (`HashT.KeccakTables`) and `alloc`'s two facts about the image (`hnext`, `hend`), environment
  facts.

  ## Main results

  * `nextScalars`
-/

import Rv64mc.Table.TranscriptP8P2g
import Rv64mc.Table.AllocP8P2h
import Rv64mc.Proof.Transcript.NextScalarsP
import Rv64mc.Gen.Link.Verifier.Transcript

namespace Rv64mc.Table.TranscriptP8P2h

open MachineChecked.RiscV.Lift Rv64mc.Gen

variable (env : Env) (hd : HashT.KeccakTables env)
  (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
  (hend : env.heapEnd = 0x78000000#64)
include hd hnext hend

/-- **`Transcript::next_scalars` at the image** (function 44). -/
theorem nextScalars :
    Spec.Transcript.NextScalars.spec env (liftProg fns) Idx.Verifier.Transcript.Transcript.NextScalars
      Needs.Verifier.Transcript.Transcript.NextScalars :=
  Proof.Transcript.NextScalarsP.ok Verifier.Transcript.Transcript.NextScalars.tmpl_eq
    Verifier.Transcript.Transcript.NextScalars.wf (by decide) (by decide) (by decide) (by decide)
    (by rw [hend]; decide) (TranscriptP8P2g.scalarsIter env hd) (Table.Runtime.alloc env hnext hend)
    (AllocP8P2h.reserveEA env hnext hend) (Table.Runtime.handleError env)

end Rv64mc.Table.TranscriptP8P2h

/-- info: 'Rv64mc.Table.TranscriptP8P2h.nextScalars' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.TranscriptP8P2h.nextScalars
