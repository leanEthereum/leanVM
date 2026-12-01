/-
  Rv64mc.Table.BusP8P6eG

  Wave 8, track P6e's functional total contract of `verify_gkr_grand_products` (152) at the image
  (`liftProg Gen.fns`): `GkrW.total` at its index, with the generated link, the stack `Gen.Needs` gives (the bounds
  over the callees' by `decide`), its callees' functional theorems (`shuntScalarsF`, `shuntEvalF`, `pointSomeE`,
  `sumcheckF`, `concatVecF`), the transcript calls' partial contracts and the total ones `BusT7c3` uses; and its
  windowed partial contract (`verifyGkrW`). Open: `env`, `keccak_f`'s tables, `clmul_low`'s table, `Scaled::new`'s
  divisor and `spec_from_iter_nested`'s data word in the static data, environment facts.

  ## Main results

  * `verifyGkrF`, `verifyGkrW`
-/

import Rv64mc.Table.BusT7c3
import Rv64mc.Table.BusP8P6e
import Rv64mc.Table.MultilinearP8P6e
import Rv64mc.Table.RuntimeP8P6e
import Rv64mc.Table.TranscriptP8P3m
import Rv64mc.Table.RuntimeP8P3j
import Rv64mc.Table.TranscriptP8P2b
import Rv64mc.Table.Transcript
import Rv64mc.Proof.Bus.GkrW

namespace Rv64mc.Table.BusP8P6eG

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Bus

variable (env : Env) (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
  (hend : env.heapEnd = 0x78000000#64)
include hnext hend

/-- `verify_gkr_grand_products` (152) against the mirror, total. -/
theorem verifyGkrF (hd : HashT.KeccakTables env) (hc : FieldT.ClmulTable env)
    (hdiv : DataRef.InData env [(Verifier.Field.Scaled.New.link.d_c8_a4f5b9af,
      Verifier.Field.Scaled.New.d_c8_a4f5b9af_words)])
    (hfd : DataRef.InData env
      [(Alloc.Vec.SpecFromIterNested.VecOptionE.AsSpecFromIterNestedOptiH0c7a0891.FromIter.link.d_c8_131d94e1,
        Alloc.Vec.SpecFromIterNested.VecOptionE.AsSpecFromIterNestedOptiH0c7a0891.FromIter.d_c8_131d94e1_words)]) :
    GkrW.FnT env (liftProg fns) Idx.Verifier.Bus.VerifyGkrGrandProducts Needs.Verifier.Bus.VerifyGkrGrandProducts :=
  GkrW.total env _ _ _ Verifier.Bus.VerifyGkrGrandProducts.tmpl_eq Verifier.Bus.VerifyGkrGrandProducts.wf
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (TranscriptT3.grindCheck env hd) (TranscriptP8P2b.grindCheck env hd)
    (TranscriptT3.sample env hd) (TranscriptP8P2b.sample env hd) (MultilinearT6e.polyEvalOwn env hc)
    (RuntimeP8P6e.pointSomeE env hnext hend hfd) (TranscriptP8P3m.sumcheckF env hd hc hnext hend)
    (BusP8P6e.shuntScalarsF env hd hnext hend) (RuntimeT.alloc env hnext hend) (RuntimeT.handleError env)
    (AllocT.reserveE env hnext hend) (FieldT.eMul env hc) (TranscriptT.grindingBits env)
    (Transcript.grindingBits env) (TranscriptT3.samples env hd hnext hend)
    (TranscriptP8P2b.samples env hd hnext hend) (MultilinearP8P6e.shuntEvalF env hdiv hnext hend hc)
    (RuntimeP8P3j.concatVecF env hnext hend) (TranscriptT3.nextScalar env hd) (TranscriptP8P2b.nextScalar env hd)
    (RuntimeT.panicNounwindFmt env)

/-- `verify_gkr_grand_products` (152) against the mirror, its windowed partial contract. -/
theorem verifyGkrW (hd : HashT.KeccakTables env) (hc : FieldT.ClmulTable env)
    (hdiv : DataRef.InData env [(Verifier.Field.Scaled.New.link.d_c8_a4f5b9af,
      Verifier.Field.Scaled.New.d_c8_a4f5b9af_words)])
    (hfd : DataRef.InData env
      [(Alloc.Vec.SpecFromIterNested.VecOptionE.AsSpecFromIterNestedOptiH0c7a0891.FromIter.link.d_c8_131d94e1,
        Alloc.Vec.SpecFromIterNested.VecOptionE.AsSpecFromIterNestedOptiH0c7a0891.FromIter.d_c8_131d94e1_words)]) :
    GkrW.specW env (liftProg fns) Idx.Verifier.Bus.VerifyGkrGrandProducts Needs.Verifier.Bus.VerifyGkrGrandProducts :=
  GkrW.ofT (verifyGkrF env hnext hend hd hc hdiv hfd)

end Rv64mc.Table.BusP8P6eG

/-- info: 'Rv64mc.Table.BusP8P6eG.verifyGkrF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BusP8P6eG.verifyGkrF

/-- info: 'Rv64mc.Table.BusP8P6eG.verifyGkrW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BusP8P6eG.verifyGkrW
