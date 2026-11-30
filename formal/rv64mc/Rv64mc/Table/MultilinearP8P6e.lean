/-
  Rv64mc.Table.MultilinearP8P6e

  The `GenericShunt` over `multilinear_eval::<E>` (172, the collect of `verify_gkr_grand_products`) at the image
  (`liftProg Gen.fns`): its functional total contract (`ShuntEvalW.total`, one step of `Model.multilinearEvalRust`)
  over `multilinear_eval::<E>`'s functional total one (`MultilinearP8P3k.multilinearEvalEF`), and its windowed
  partial contract by `ShuntEvalW.ofT`. Left as hypotheses: environment facts only (the allocator's two, `Scaled::new`'s
  divisor and `clmul_low`'s table in the static data).

  ## Main results

  * `shuntEvalF`, `shuntEvalW`
-/

import Rv64mc.Table.MultilinearP8P3k
import Rv64mc.Proof.Multilinear.ShuntEvalW

namespace Rv64mc.Table.MultilinearP8P6e

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Multilinear

variable (env : Env)
  (hdiv : DataRef.InData env [(Verifier.Field.Scaled.New.link.d_c8_a4f5b9af,
    Verifier.Field.Scaled.New.d_c8_a4f5b9af_words)])
  (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
  (hend : env.heapEnd = 0x78000000#64)
include hdiv hnext hend

/-- `GenericShunt::next` over `multilinear_eval::<E>` (172): one step of `Model.multilinearEvalRust`. -/
theorem shuntEvalF (hd : FieldT.ClmulTable env) :
    ShuntEvalW.FnT env (liftProg fns) Idx.Core.Iter.Adapters.GenericShuntMapIterVecEVH6bb279b2.AsIterator.Next
      Needs.Core.Iter.Adapters.GenericShuntMapIterVecEVH6bb279b2.AsIterator.Next :=
  ShuntEvalW.total env _ _ _ Core.Iter.Adapters.GenericShuntMapIterVecEVH6bb279b2.AsIterator.Next.tmpl_eq
    Core.Iter.Adapters.GenericShuntMapIterVecEVH6bb279b2.AsIterator.Next.wf (by decide)
    (MultilinearP8P3k.multilinearEvalEF env hdiv hnext hend hd)

/-- Its windowed partial contract. -/
theorem shuntEvalW (hd : FieldT.ClmulTable env) :
    ShuntEvalW.specW env (liftProg fns) Idx.Core.Iter.Adapters.GenericShuntMapIterVecEVH6bb279b2.AsIterator.Next
      Needs.Core.Iter.Adapters.GenericShuntMapIterVecEVH6bb279b2.AsIterator.Next :=
  ShuntEvalW.ofT (shuntEvalF env hdiv hnext hend hd)

end Rv64mc.Table.MultilinearP8P6e

/-- info: 'Rv64mc.Table.MultilinearP8P6e.shuntEvalF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.MultilinearP8P6e.shuntEvalF

/-- info: 'Rv64mc.Table.MultilinearP8P6e.shuntEvalW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.MultilinearP8P6e.shuntEvalW
