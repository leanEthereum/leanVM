/-
  Rv64mc.Table.TranscriptP8P3q2

  `Transcript::sumcheck_round_poly` (function 107) and `verifier::transcript::sumcheck` (function 85) against their
  functional total contracts with the error's payload at the image (`SumcheckRoundPolyPE.FnE`, `SumcheckPE.FnE`) and
  their windowed partial forms, over the same callees as `Table/TranscriptP8P3l.sumcheckRoundPolyF` and
  `Table/TranscriptP8P3m.sumcheckF`, with `next_scalars`' contract with the error's payload
  (`TranscriptP8P6e.nextScalarsE`) in place of its partial contract. Left as hypotheses: `keccak_f`'s constant tables
  (`HashT.KeccakTables`), the carry-less multiplication table (`FieldT.ClmulTable`), the allocator's two facts,
  environment facts.

  ## Main results

  * `sumcheckRoundPolyFE`, `sumcheckRoundPolyWE`, `sumcheckFE`, `sumcheckWE`
-/

import Rv64mc.Table.TranscriptP8P3m
import Rv64mc.Table.TranscriptP8P6e
import Rv64mc.Proof.Transcript.SumcheckPE

namespace Rv64mc.Table.TranscriptP8P3q2

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof Rv64mc.Proof.Transcript

variable (env : Env) (hd : HashT.KeccakTables env) (hc : FieldT.ClmulTable env)
  (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
  (hend : env.heapEnd = 0x78000000#64)
include hd hc hnext hend

/-- **`Transcript::sumcheck_round_poly` at the image with the error's payload** (function 107). -/
theorem sumcheckRoundPolyFE :
    SumcheckRoundPolyPE.FnE env (liftProg fns) Idx.Verifier.Transcript.Transcript.SumcheckRoundPoly
      Needs.Verifier.Transcript.Transcript.SumcheckRoundPoly :=
  SumcheckRoundPolyPE.totalE env _ _ _ Verifier.Transcript.Transcript.SumcheckRoundPoly.tmpl_eq
    Verifier.Transcript.Transcript.SumcheckRoundPoly.wf (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (SumcheckRoundPolyPE.nsFE_of (TranscriptT4.nextScalars env hd hnext hend)
      (TranscriptP8P6e.nextScalarsE env hd hnext hend))
    (SumcheckRoundPolyW.n1F_of (TranscriptT3.nextScalar env hd) (TranscriptP8P2b.nextScalar env hd))
    (RuntimeT.alloc env hnext hend)
    (SumcheckRoundPolyW.sumF_of env _ _ _ Verifier.Field.E.SumCopiedIterE.tmpl_eq _ (FieldT.eSumCopied env))
    (FieldT.eMul env hc) (RuntimeP8P3j.concatVecF env hnext hend) (TranscriptT.grindingBits env)
    (SumcheckRoundPolyW.gcF_of (TranscriptT3.grindCheck env hd) (TranscriptP8P2b.grindCheck env hd))

/-- `sumcheck_round_poly`'s windowed partial contract with the error's payload at the image. -/
theorem sumcheckRoundPolyWE :
    SumcheckRoundPolyPE.specWE env (liftProg fns) Idx.Verifier.Transcript.Transcript.SumcheckRoundPoly
      Needs.Verifier.Transcript.Transcript.SumcheckRoundPoly :=
  SumcheckRoundPolyPE.ofTE (sumcheckRoundPolyFE env hd hc hnext hend)

/-- **`verifier::transcript::sumcheck` at the image with the error's payload** (function 85). -/
theorem sumcheckFE :
    SumcheckPE.FnE env (liftProg fns) Idx.Verifier.Transcript.Sumcheck Needs.Verifier.Transcript.Sumcheck :=
  SumcheckPE.totalE env _ _ _ Verifier.Transcript.Sumcheck.tmpl_eq Verifier.Transcript.Sumcheck.wf (by decide)
    (by decide) (by decide) (by decide) (RuntimeT.alloc env hnext hend)
    (sumcheckRoundPolyFE env hd hc hnext hend)
    (SumcheckW.smF_of (TranscriptT3.sample env hd) (TranscriptP8P2b.sample env hd))
    (MultilinearT6e.polyEvalOwn env hc)

/-- `sumcheck`'s windowed partial contract with the error's payload at the image. -/
theorem sumcheckWE :
    SumcheckPE.specWE env (liftProg fns) Idx.Verifier.Transcript.Sumcheck Needs.Verifier.Transcript.Sumcheck :=
  SumcheckPE.ofTE (sumcheckFE env hd hc hnext hend)

end Rv64mc.Table.TranscriptP8P3q2

/-- info: 'Rv64mc.Table.TranscriptP8P3q2.sumcheckRoundPolyFE' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Rv64mc.Table.TranscriptP8P3q2.sumcheckRoundPolyFE

/-- info: 'Rv64mc.Table.TranscriptP8P3q2.sumcheckRoundPolyWE' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Rv64mc.Table.TranscriptP8P3q2.sumcheckRoundPolyWE

/-- info: 'Rv64mc.Table.TranscriptP8P3q2.sumcheckFE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.TranscriptP8P3q2.sumcheckFE

/-- info: 'Rv64mc.Table.TranscriptP8P3q2.sumcheckWE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.TranscriptP8P3q2.sumcheckWE
