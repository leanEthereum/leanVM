/-
  Rv64mc.Table.TranscriptP8P2g

  `next_scalars`' iterator (`GenericShunt<Map<Range<usize>, _>, _>::next`, function 212) against its partial
  contract at the image (`Spec.Transcript.ScalarsIter.spec`, from `Proof/Transcript/ScalarsIterP`), windows-free,
  over `next_scalar`'s with `keccak_f` proved (`Table/TranscriptP8P2b.nextScalar`). Left as a hypothesis:
  `keccak_f`'s constant tables (`HashT.KeccakTables`), an environment fact.

  ## Main results

  * `scalarsIter`
-/

import Rv64mc.Table.TranscriptP8P2b
import Rv64mc.Proof.Transcript.ScalarsIterP
import Rv64mc.Gen.Link.Core

namespace Rv64mc.Table.TranscriptP8P2g

open MachineChecked.RiscV.Lift Rv64mc.Gen

variable (env : Env) (hd : HashT.KeccakTables env)
include hd

/-- **`next_scalars`' iterator at the image** (function 212). -/
theorem scalarsIter :
    Spec.Transcript.ScalarsIter.spec env (liftProg fns)
      Idx.Core.Iter.Adapters.GenericShuntMapRangeUsizHcc804615.AsIterator.Next
      Needs.Core.Iter.Adapters.GenericShuntMapRangeUsizHcc804615.AsIterator.Next :=
  Proof.Transcript.ScalarsIterP.ok Core.Iter.Adapters.GenericShuntMapRangeUsizHcc804615.AsIterator.Next.tmpl_eq
    Core.Iter.Adapters.GenericShuntMapRangeUsizHcc804615.AsIterator.Next.wf (by decide)
    (TranscriptP8P2b.nextScalar env hd)

end Rv64mc.Table.TranscriptP8P2g

/-- info: 'Rv64mc.Table.TranscriptP8P2g.scalarsIter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.TranscriptP8P2g.scalarsIter
