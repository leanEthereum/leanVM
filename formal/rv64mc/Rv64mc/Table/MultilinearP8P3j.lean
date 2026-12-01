/-
  Rv64mc.Table.MultilinearP8P3j

  `multilinear_eval::<E>` (90), its functional total contract and windowed partial contract at the image
  (`liftProg Gen.fns`): the functional total theorem at its index with the generated link, the stack `Gen.Needs`
  gives and its callees' total theorems, `Scaler::new`'s functional one (`MultilinearT6f.scalerNew`) and
  `Scaler::mul`'s (`MultilinearT.scalerMul`); the windowed partial contract from it by `ofT`. Left as hypotheses: the
  environment facts of `MultilinearT7d.multilinearEvalE` (`clmul_low`'s table, `Scaled::new`'s divisor in the static
  data, the allocator's two facts) and `Scaled::new`'s partial contract (`Spec.Field.Scaled.newSpec`), which
  `scalerNew` rests on and no proof discharges yet.

  ## Main results

  * `multilinearEvalEF`, `multilinearEvalEW`
-/

import Rv64mc.Table.MultilinearT6f
import Rv64mc.Table.MultilinearT
import Rv64mc.Table.AllocT
import Rv64mc.Gen.Link.Core
import Rv64mc.Proof.Multilinear.MultilinearEvalEW

namespace Rv64mc.Table.MultilinearP8P3j

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Multilinear

variable (env : Env) (hd : FieldT.ClmulTable env)
  (hdiv : DataRef.InData env [(Verifier.Field.Scaled.New.link.d_c8_a4f5b9af,
    Verifier.Field.Scaled.New.d_c8_a4f5b9af_words)])
  (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
  (hend : env.heapEnd = 0x78000000#64)
  (hsn : Spec.Field.Scaled.newSpec env (liftProg fns) Idx.Verifier.Field.Scaled.New Needs.Verifier.Field.Scaled.New)
include hd hdiv hnext hend hsn

/-- `multilinear_eval::<E>` (function 90) computes `Model.multilinearEvalRust`. -/
theorem multilinearEvalEF :
    MultilinearEvalEW.FnT env (liftProg fns) Idx.Verifier.Multilinear.MultilinearEvalE
      Needs.Verifier.Multilinear.MultilinearEvalE :=
  MultilinearEvalEW.total env _ _ _ Verifier.Multilinear.MultilinearEvalE.tmpl_eq
    Verifier.Multilinear.MultilinearEvalE.wf (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (RuntimeT.alloc env hnext hend) (AllocT.reserveE env hnext hend)
    (MultilinearT6f.scalerNew env hdiv hnext hend hsn) (MultilinearT.scalerMul env hd)
    (RuntimeT.panicBoundsCheck env) (RuntimeT.handleError env)

/-- `multilinear_eval::<E>`'s windowed partial contract. -/
theorem multilinearEvalEW :
    MultilinearEvalEW.specW env (liftProg fns) Idx.Verifier.Multilinear.MultilinearEvalE
      Needs.Verifier.Multilinear.MultilinearEvalE :=
  MultilinearEvalEW.ofT (multilinearEvalEF env hd hdiv hnext hend hsn)

end Rv64mc.Table.MultilinearP8P3j

/--
info: 'Rv64mc.Table.MultilinearP8P3j.multilinearEvalEF' depends on axioms: [propext, Classical.choice,
  Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.Table.MultilinearP8P3j.multilinearEvalEF

/--
info: 'Rv64mc.Table.MultilinearP8P3j.multilinearEvalEW' depends on axioms: [propext, Classical.choice,
  Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.Table.MultilinearP8P3j.multilinearEvalEW
