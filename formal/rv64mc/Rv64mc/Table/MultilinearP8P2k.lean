/-
  Rv64mc.Table.MultilinearP8P2k

  `eq_kernel` of wave 8 track P2k at the image (`liftProg Gen.fns`): its functional total contract (`EqKernelW.FnT`,
  the result `Model.eqKernelRust point` with the slot in the caller's frame, `EqKernel.PreR`) at its index with the
  generated link and the stack `Gen.Needs` gives, over `from_elem`'s total contract (`VecT2.fromElemE`) and first
  contract, `Scaler::new`'s total contract with values (`MultilinearT6f.scalerNew`, over `Scaled::new`'s partial
  contract), `Scaler::mul`'s (`MultilinearT.scalerMul`) and the panics; and the windowed partial contract from it.
  Left as hypotheses: the two open partial contracts (`from_elem::<E>`'s `FromElemESpec`, `Scaled::new`'s
  `newSpec`), `clmul_low`'s constant table, `Scaled::new`'s word in the static data and the allocator's two facts.

  ## Main results

  * `eqKernelF`, `eqKernelW`
-/

import Rv64mc.Table.MultilinearT
import Rv64mc.Table.MultilinearT6f
import Rv64mc.Table.VecT2
import Rv64mc.Table.RuntimeT
import Rv64mc.Proof.Multilinear.EqKernelW

namespace Rv64mc.Table.MultilinearP8P2k

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Multilinear

variable (env : Env) (hd : FieldT.ClmulTable env)
  (hdiv : DataRef.InData env [(Verifier.Field.Scaled.New.link.d_c8_a4f5b9af,
    Verifier.Field.Scaled.New.d_c8_a4f5b9af_words)])
  (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
  (hend : env.heapEnd = 0x78000000#64)
  (hfe : Spec.Runtime.FromElemESpec env (liftProg fns) Idx.Alloc.Vec.SpecFromElem.E.AsSpecFromElem.FromElemGlobal
    Needs.Alloc.Vec.SpecFromElem.E.AsSpecFromElem.FromElemGlobal)
  (hsn : Spec.Field.Scaled.newSpec env (liftProg fns) Idx.Verifier.Field.Scaled.New Needs.Verifier.Field.Scaled.New)
include hd hdiv hnext hend hfe hsn

/-- `eq_kernel(point)` builds `Model.eqKernelRust point`. -/
theorem eqKernelF :
    EqKernelW.FnT env (liftProg fns) Idx.Verifier.Multilinear.EqKernel Needs.Verifier.Multilinear.EqKernel :=
  EqKernelW.total env _ _ _ Verifier.Multilinear.EqKernel.tmpl_eq Verifier.Multilinear.EqKernel.wf (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (EqKernelW.fromElemFn (Table.VecT2.fromElemE env hnext hend) hfe)
    (MultilinearT6f.scalerNew env hdiv hnext hend hsn) (MultilinearT.scalerMul env hd) (RuntimeT.sliceIndexFail env)
    (RuntimeT.panicFmt env) (RuntimeT.panicBoundsCheck env)

/-- **`Spec.Multilinear.EqKernel`'s contract with the slot in the caller's frame (`PreR`), windowed, under the safety
    precondition.** -/
theorem eqKernelW :
    EqKernelW.specW env (liftProg fns) Idx.Verifier.Multilinear.EqKernel Needs.Verifier.Multilinear.EqKernel :=
  EqKernelW.ofT (eqKernelF env hd hdiv hnext hend hfe hsn)

end Rv64mc.Table.MultilinearP8P2k

/-- info: 'Rv64mc.Table.MultilinearP8P2k.eqKernelF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.MultilinearP8P2k.eqKernelF

/-- info: 'Rv64mc.Table.MultilinearP8P2k.eqKernelW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.MultilinearP8P2k.eqKernelW
