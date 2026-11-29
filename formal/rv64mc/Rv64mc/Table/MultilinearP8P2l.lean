/-
  Rv64mc.Table.MultilinearP8P2l

  `eq_kernel` of wave 8 track P2l at the image (`liftProg Gen.fns`) with no partial contract as a hypothesis: its
  functional total contract (`EqKernelW.FnT`) by `EqKernelW.totalF`, over `from_elem::<E>`'s functional total
  contract (`FieldP8P3k.fromElemEF`), `Scaler::new`'s total contract with values over `Scaled::new`'s functional one
  (`MultilinearP8P3k.scalerNewF`), `Scaler::mul`'s (`MultilinearT.scalerMul`) and the panics; and the windowed
  partial contract from it. Left as hypotheses: environment facts only (`clmul_low`'s constant table, `Scaled::new`'s
  word in the static data and the allocator's two facts).

  ## Main results

  * `eqKernelF`, `eqKernelW`
-/

import Rv64mc.Table.MultilinearT
import Rv64mc.Table.MultilinearP8P3k
import Rv64mc.Table.FieldP8P3k
import Rv64mc.Table.RuntimeT
import Rv64mc.Proof.Multilinear.EqKernelWF

namespace Rv64mc.Table.MultilinearP8P2l

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Multilinear

variable (env : Env) (hd : FieldT.ClmulTable env)
  (hdiv : DataRef.InData env [(Verifier.Field.Scaled.New.link.d_c8_a4f5b9af,
    Verifier.Field.Scaled.New.d_c8_a4f5b9af_words)])
  (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
  (hend : env.heapEnd = 0x78000000#64)
include hd hdiv hnext hend

/-- `eq_kernel(point)` builds `Model.eqKernelRust point`. -/
theorem eqKernelF :
    EqKernelW.FnT env (liftProg fns) Idx.Verifier.Multilinear.EqKernel Needs.Verifier.Multilinear.EqKernel :=
  EqKernelW.totalF env _ _ _ Verifier.Multilinear.EqKernel.tmpl_eq Verifier.Multilinear.EqKernel.wf (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (FieldP8P3k.fromElemEF env hnext hend)
    (MultilinearP8P3k.scalerNewF env hdiv hnext hend) (MultilinearT.scalerMul env hd) (RuntimeT.sliceIndexFail env)
    (RuntimeT.panicFmt env) (RuntimeT.panicBoundsCheck env)

/-- **`Spec.Multilinear.EqKernel`'s contract with the slot in the caller's frame (`PreR`), windowed, under the safety
    precondition.** -/
theorem eqKernelW :
    EqKernelW.specW env (liftProg fns) Idx.Verifier.Multilinear.EqKernel Needs.Verifier.Multilinear.EqKernel :=
  EqKernelW.ofT (eqKernelF env hd hdiv hnext hend)

end Rv64mc.Table.MultilinearP8P2l

/-- info: 'Rv64mc.Table.MultilinearP8P2l.eqKernelF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.MultilinearP8P2l.eqKernelF

/-- info: 'Rv64mc.Table.MultilinearP8P2l.eqKernelW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.MultilinearP8P2l.eqKernelW
