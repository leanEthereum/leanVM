/-
  Rv64mc.Table.MultilinearP8P3k

  `Scaler::new` (93) and `multilinear_eval::<E>` (90) at the image (`liftProg Gen.fns`) with no partial contract of
  `Scaled::new` (96) as a hypothesis: `Scaler::new`'s total contract with the partial postcondition from
  `Scaled::new`'s functional total one (`FieldP8P3k.scaledNewF`) by `ScalerNewW.totalF`, its windowed partial
  contract by `holds_abort_code`; `multilinear_eval::<E>`'s functional total and windowed partial contracts as
  `MultilinearP8P3j`'s, over the new `Scaler::new`. Left as hypotheses: environment facts only (the allocator's two,
  `Scaled::new`'s divisor and, for `multilinear_eval::<E>`, `clmul_low`'s table in the static data).

  ## Main results

  * `scalerNewF`, `scalerNewW`, `multilinearEvalEF`, `multilinearEvalEW`
-/

import Rv64mc.Table.FieldP8P3k
import Rv64mc.Table.MultilinearP8P3j
import Rv64mc.Proof.Multilinear.ScalerNewW

namespace Rv64mc.Table.MultilinearP8P3k

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Multilinear

variable (env : Env)
  (hdiv : DataRef.InData env [(Verifier.Field.Scaled.New.link.d_c8_a4f5b9af,
    Verifier.Field.Scaled.New.d_c8_a4f5b9af_words)])
  (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
  (hend : env.heapEnd = 0x78000000#64)
include hdiv hnext hend

/-- `Scaler::new` (function 93): its total contract with the partial postcondition. -/
theorem scalerNewF :
    ScalerNewT.specT env (liftProg fns) Idx.Verifier.Multilinear.Scaler.New Needs.Verifier.Multilinear.Scaler.New :=
  ScalerNewW.totalF env _ _ _ Verifier.Multilinear.Scaler.New.tmpl_eq Verifier.Multilinear.Scaler.New.wf (by decide)
    (FieldP8P3k.scaledNewF env hnext hend hdiv)

/-- `Scaler::new`'s windowed partial contract. -/
theorem scalerNewW (r : LeanVM.Parameters.E) :
    HoldsW env (liftProg fns) Idx.Verifier.Multilinear.Scaler.New Needs.Verifier.Multilinear.Scaler.New
      (ScalerNewT.NewPreT env r)
      (fun regs m r' m' => ScalerNewT.PostS env regs m r' m' ∧ Spec.Multilinear.Scaler.NewPost env r regs m r' m')
      Spec.Multilinear.Scaler.NewOut :=
  (scalerNewF env hdiv hnext hend r).holds_abort_code

/-- `multilinear_eval::<E>` (function 90) computes `Model.multilinearEvalRust`. -/
theorem multilinearEvalEF (hd : FieldT.ClmulTable env) :
    MultilinearEvalEW.FnT env (liftProg fns) Idx.Verifier.Multilinear.MultilinearEvalE
      Needs.Verifier.Multilinear.MultilinearEvalE :=
  MultilinearEvalEW.total env _ _ _ Verifier.Multilinear.MultilinearEvalE.tmpl_eq
    Verifier.Multilinear.MultilinearEvalE.wf (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (RuntimeT.alloc env hnext hend) (AllocT.reserveE env hnext hend)
    (scalerNewF env hdiv hnext hend) (MultilinearT.scalerMul env hd)
    (RuntimeT.panicBoundsCheck env) (RuntimeT.handleError env)

/-- `multilinear_eval::<E>`'s windowed partial contract. -/
theorem multilinearEvalEW (hd : FieldT.ClmulTable env) :
    MultilinearEvalEW.specW env (liftProg fns) Idx.Verifier.Multilinear.MultilinearEvalE
      Needs.Verifier.Multilinear.MultilinearEvalE :=
  MultilinearEvalEW.ofT (multilinearEvalEF env hdiv hnext hend hd)

end Rv64mc.Table.MultilinearP8P3k

/-- info: 'Rv64mc.Table.MultilinearP8P3k.scalerNewF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.MultilinearP8P3k.scalerNewF

/-- info: 'Rv64mc.Table.MultilinearP8P3k.scalerNewW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.MultilinearP8P3k.scalerNewW

/--
info: 'Rv64mc.Table.MultilinearP8P3k.multilinearEvalEF' depends on axioms: [propext, Classical.choice,
  Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.Table.MultilinearP8P3k.multilinearEvalEF

/--
info: 'Rv64mc.Table.MultilinearP8P3k.multilinearEvalEW' depends on axioms: [propext, Classical.choice,
  Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.Table.MultilinearP8P3k.multilinearEvalEW
