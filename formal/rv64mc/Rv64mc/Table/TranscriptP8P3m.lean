/-
  Rv64mc.Table.TranscriptP8P3m

  `verifier::transcript::sumcheck` (function 85) computes the mirror's sumcheck at the image: its functional total
  contract (`SumcheckW.FnT`, over `Sumcheck.PreS`) and its windowed partial contract, from `sumcheck_round_poly`'s
  functional total contract (`TranscriptP8P3l.sumcheckRoundPolyF`), `Sponge::sample`'s total and partial `Table`
  theorems combined, `poly_eval`'s second total contract and `alloc`'s. Left as hypotheses: `keccak_f`'s constant
  tables (`HashT.KeccakTables`), the carry-less multiplication table (`FieldT.ClmulTable`), the allocator's two
  facts, environment facts.

  ## Main results

  * `sumcheckF`, `sumcheckW`
-/

import Rv64mc.Table.TranscriptP8P3l
import Rv64mc.Table.TranscriptP8P2b
import Rv64mc.Proof.Transcript.SumcheckW

namespace Rv64mc.Table.TranscriptP8P3m

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof Rv64mc.Proof.Transcript

variable (env : Env) (hd : HashT.KeccakTables env) (hc : FieldT.ClmulTable env)
  (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
  (hend : env.heapEnd = 0x78000000#64)
include hd hc hnext hend

/-- **`verifier::transcript::sumcheck` at the image** (function 85): the mirror's sumcheck. -/
theorem sumcheckF :
    SumcheckW.FnT env (liftProg fns) Idx.Verifier.Transcript.Sumcheck Needs.Verifier.Transcript.Sumcheck :=
  SumcheckW.total env _ _ _ Verifier.Transcript.Sumcheck.tmpl_eq Verifier.Transcript.Sumcheck.wf (by decide)
    (by decide) (by decide) (by decide) (RuntimeT.alloc env hnext hend)
    (TranscriptP8P3l.sumcheckRoundPolyF env hd hc hnext hend)
    (SumcheckW.smF_of (TranscriptT3.sample env hd) (TranscriptP8P2b.sample env hd))
    (MultilinearT6e.polyEvalOwn env hc)

/-- `sumcheck`'s windowed partial contract at the image. -/
theorem sumcheckW :
    SumcheckW.specW env (liftProg fns) Idx.Verifier.Transcript.Sumcheck Needs.Verifier.Transcript.Sumcheck :=
  SumcheckW.ofT (sumcheckF env hd hc hnext hend)

end Rv64mc.Table.TranscriptP8P3m

/-- info: 'Rv64mc.Table.TranscriptP8P3m.sumcheckF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.TranscriptP8P3m.sumcheckF

/-- info: 'Rv64mc.Table.TranscriptP8P3m.sumcheckW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.TranscriptP8P3m.sumcheckW
