/-
  Rv64mc.Table.TranscriptP8P3l

  `Transcript::sumcheck_round_poly` (function 107) computes the mirror's round polynomial at the image: its functional
  total contract (`SumcheckRoundPolyW.FnT`, over `SumcheckRoundPoly.PreS`) and its windowed partial contract, from
  `next_scalar`'s, `next_scalars`' and `grind_check`'s total and partial `Table` theorems combined, `E::sum`'s value
  contract (from `ESumCopiedT`), `E::mul`'s, `concat`'s functional total contracts, `alloc`'s and
  `grinding_bits`'. Left as hypotheses: `keccak_f`'s constant tables (`HashT.KeccakTables`), the carry-less
  multiplication table (`FieldT.ClmulTable`), the allocator's two facts, environment facts.

  ## Main results

  * `sumcheckRoundPolyF`, `sumcheckRoundPolyW`
-/

import Rv64mc.Table.TranscriptT7b
import Rv64mc.Table.TranscriptP8P2h
import Rv64mc.Table.RuntimeP8P3j
import Rv64mc.Proof.Transcript.SumcheckRoundPolyW

namespace Rv64mc.Table.TranscriptP8P3l

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof Rv64mc.Proof.Transcript

variable (env : Env) (hd : HashT.KeccakTables env) (hc : FieldT.ClmulTable env)
  (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
  (hend : env.heapEnd = 0x78000000#64)
include hd hc hnext hend

/-- **`Transcript::sumcheck_round_poly` at the image** (function 107): the mirror's round polynomial. -/
theorem sumcheckRoundPolyF :
    SumcheckRoundPolyW.FnT env (liftProg fns) Idx.Verifier.Transcript.Transcript.SumcheckRoundPoly
      Needs.Verifier.Transcript.Transcript.SumcheckRoundPoly :=
  SumcheckRoundPolyW.total env _ _ _ Verifier.Transcript.Transcript.SumcheckRoundPoly.tmpl_eq
    Verifier.Transcript.Transcript.SumcheckRoundPoly.wf (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (SumcheckRoundPolyW.nsF_of (TranscriptT4.nextScalars env hd hnext hend)
      (TranscriptP8P2h.nextScalars env hd hnext hend))
    (SumcheckRoundPolyW.n1F_of (TranscriptT3.nextScalar env hd) (TranscriptP8P2b.nextScalar env hd))
    (RuntimeT.alloc env hnext hend)
    (SumcheckRoundPolyW.sumF_of env _ _ _ Verifier.Field.E.SumCopiedIterE.tmpl_eq _ (FieldT.eSumCopied env))
    (FieldT.eMul env hc) (RuntimeP8P3j.concatVecF env hnext hend) (TranscriptT.grindingBits env)
    (SumcheckRoundPolyW.gcF_of (TranscriptT3.grindCheck env hd) (TranscriptP8P2b.grindCheck env hd))

/-- `sumcheck_round_poly`'s windowed partial contract at the image. -/
theorem sumcheckRoundPolyW :
    SumcheckRoundPolyW.specW env (liftProg fns) Idx.Verifier.Transcript.Transcript.SumcheckRoundPoly
      Needs.Verifier.Transcript.Transcript.SumcheckRoundPoly :=
  SumcheckRoundPolyW.ofT (sumcheckRoundPolyF env hd hc hnext hend)

end Rv64mc.Table.TranscriptP8P3l

/-- info: 'Rv64mc.Table.TranscriptP8P3l.sumcheckRoundPolyF' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Rv64mc.Table.TranscriptP8P3l.sumcheckRoundPolyF

/-- info: 'Rv64mc.Table.TranscriptP8P3l.sumcheckRoundPolyW' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Rv64mc.Table.TranscriptP8P3l.sumcheckRoundPolyW
