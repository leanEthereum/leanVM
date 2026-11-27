/-
  Rv64mc.Table.TranscriptT7b

  Wave 7's transcript and sumcheck total contracts at the image (`liftProg Gen.fns`), next to `TranscriptT4.lean`:
  each function's total theorem at its index, with the generated link, the stack `Gen.Needs` gives (a caller's bound
  over its callee's by `decide`), and its callees' total theorems. Left as hypotheses: `keccak_f`'s constant tables
  (`HashT.KeccakTables`), the carry-less multiplication table (`FieldT.ClmulTable`), the allocator's two facts
  (`NEXT`'s data reference and the heap's end), environment facts.

  ## Main results

  * `sumcheckRoundPoly`
-/

import Rv64mc.Table.TranscriptT4
import Rv64mc.Table.FieldT
import Rv64mc.Table.VecT6c
import Rv64mc.Table.TranscriptT
import Rv64mc.Proof.Transcript.SumcheckRoundPolyT

namespace Rv64mc.Table.TranscriptT7b

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof Rv64mc.Proof.Transcript

variable (env : Env) (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
  (hend : env.heapEnd = 0x78000000#64)
include hnext hend

/-- **`Transcript::sumcheck_round_poly` at the image.** -/
theorem sumcheckRoundPoly (hd : HashT.KeccakTables env) (hc : FieldT.ClmulTable env) :
    SumcheckRoundPolyT.specT env (liftProg fns) Idx.Verifier.Transcript.Transcript.SumcheckRoundPoly
      Needs.Verifier.Transcript.Transcript.SumcheckRoundPoly :=
  SumcheckRoundPolyT.total env _ _ _ Verifier.Transcript.Transcript.SumcheckRoundPoly.tmpl_eq
    Verifier.Transcript.Transcript.SumcheckRoundPoly.wf (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (TranscriptT4.nextScalars env hd hnext hend) (TranscriptT3.nextScalar env hd)
    (RuntimeT.alloc env hnext hend)
    (Field.ESumCopiedSafeT.safe env _ _ _ Verifier.Field.E.SumCopiedIterE.tmpl_eq _ (FieldT.eSumCopied env))
    (FieldT.eMul env hc) (VecT6c.concatVecE env hnext hend) (TranscriptT.grindingBits env)
    (TranscriptT3.grindCheck env hd)

end Rv64mc.Table.TranscriptT7b

/-- info: 'Rv64mc.Table.TranscriptT7b.sumcheckRoundPoly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.TranscriptT7b.sumcheckRoundPoly
