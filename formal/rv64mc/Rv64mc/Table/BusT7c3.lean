/-
  Rv64mc.Table.BusT7c3

  Wave 7, track T3's total contract of `verify_gkr_grand_products` (152) at the image (`liftProg Gen.fns`): its total
  theorem at its index, with the generated link, the stack `Gen.Needs` gives (the bounds over the callees' by
  `decide`), and its callees' total theorems. Open: `env`, `keccak_f`'s tables (`HashT.KeccakTables`), `clmul_low`'s
  table (`FieldT.ClmulTable`), `Scaled::new`'s divisor and `spec_from_iter_nested`'s data word in the static data,
  environment facts.

  ## Main results

  * `verifyGkrGrandProducts`
-/

import Rv64mc.Table.TranscriptT3
import Rv64mc.Table.TranscriptT7b
import Rv64mc.Table.TranscriptT
import Rv64mc.Table.MultilinearT6e
import Rv64mc.Table.MultilinearT7d
import Rv64mc.Table.RuntimeT
import Rv64mc.Table.AllocT
import Rv64mc.Table.FieldT
import Rv64mc.Table.VecT2
import Rv64mc.Table.VecT6c
import Rv64mc.Table.BusT7d
import Rv64mc.Proof.Bus.GkrT.Total
import Rv64mc.Gen.Link.Verifier

namespace Rv64mc.Table.BusT7c3

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Bus

variable (env : Env) (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
  (hend : env.heapEnd = 0x78000000#64)
include hnext hend

/-- `verify_gkr_grand_products` (152). -/
theorem verifyGkrGrandProducts (hd : HashT.KeccakTables env) (hc : FieldT.ClmulTable env)
    (hdiv : DataRef.InData env [(Verifier.Field.Scaled.New.link.d_c8_a4f5b9af,
      Verifier.Field.Scaled.New.d_c8_a4f5b9af_words)])
    (hfd : DataRef.InData env
      [(Alloc.Vec.SpecFromIterNested.VecOptionE.AsSpecFromIterNestedOptiH0c7a0891.FromIter.link.d_c8_131d94e1,
        Alloc.Vec.SpecFromIterNested.VecOptionE.AsSpecFromIterNestedOptiH0c7a0891.FromIter.d_c8_131d94e1_words)]) :
    GkrT.specT env (liftProg fns) Idx.Verifier.Bus.VerifyGkrGrandProducts
      Needs.Verifier.Bus.VerifyGkrGrandProducts :=
  GkrT.total env _ _ _ Verifier.Bus.VerifyGkrGrandProducts.tmpl_eq Verifier.Bus.VerifyGkrGrandProducts.wf
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (TranscriptT3.grindCheck env hd) (TranscriptT3.sample env hd) (MultilinearT6e.polyEvalOwn env hc)
    (VecT2.fromIterOptionE env hnext hend hfd) (TranscriptT7b.sumcheck env hnext hend hd hc)
    (BusT7d.shuntScalars env hd hnext hend) (RuntimeT.alloc env hnext hend) (RuntimeT.handleError env)
    (AllocT.reserveE env hnext hend) (FieldT.eMul env hc) (TranscriptT.grindingBits env)
    (TranscriptT3.samples env hd hnext hend) (MultilinearT7d.shuntEval env hc hdiv hnext hend)
    (VecT6c.concatVecE env hnext hend) (TranscriptT3.nextScalar env hd) (RuntimeT.panicNounwindFmt env)

end Rv64mc.Table.BusT7c3

/-- info: 'Rv64mc.Table.BusT7c3.verifyGkrGrandProducts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BusT7c3.verifyGkrGrandProducts
