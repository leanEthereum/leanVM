/-
  Rv64mc.Table.MultilinearT7c

  Wave 7, track T3's total contracts of the multilinear family at the image (`liftProg Gen.fns`): `Scaler::mul`'s
  safety contract (`ScalerMulSafeT.safeT`), from its first total contract (`MultilinearT.scalerMul`), over the clmul
  table in the static data; `eq_kernel`'s (`EqKernelT.specT`), over `from_elem` (`VecT2.fromElemE`), `Scaler::new`'s
  safety contract (`MultilinearT6f.scalerNewSafe`), `scalerMulSafe` and the panics, so over environment facts only.

  ## Main results

  * `scalerMulSafe`, `eqKernel`
-/

import Rv64mc.Table.MultilinearT
import Rv64mc.Proof.Multilinear.ScalerMulSafeT
import Rv64mc.Proof.Multilinear.EqKernelT
import Rv64mc.Table.MultilinearT6f
import Rv64mc.Table.VecT2
import Rv64mc.Table.RuntimeT

namespace Rv64mc.Table.MultilinearT7c

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Multilinear

variable (env : Env)

/-- `Scaler::mul`'s safety contract, from what `Scaler::new`'s safety contract leaves in the slot. -/
theorem scalerMulSafe (hd : FieldT.ClmulTable env) :
    ScalerMulSafeT.safeT env (liftProg fns) Idx.Verifier.Multilinear.Scaler.Mul
      Needs.Verifier.Multilinear.Scaler.Mul :=
  ScalerMulSafeT.safe (MultilinearT.scalerMul env hd)

/-- `eq_kernel`'s total contract. -/
theorem eqKernel (hd : FieldT.ClmulTable env)
    (hdiv : DataRef.InData env [(Verifier.Field.Scaled.New.link.d_c8_a4f5b9af,
      Verifier.Field.Scaled.New.d_c8_a4f5b9af_words)])
    (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
    (hend : env.heapEnd = 0x78000000#64) :
    EqKernelT.specT env (liftProg fns) Idx.Verifier.Multilinear.EqKernel Needs.Verifier.Multilinear.EqKernel :=
  EqKernelT.total env _ _ _ Verifier.Multilinear.EqKernel.tmpl_eq Verifier.Multilinear.EqKernel.wf (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (VecT2.fromElemE env hnext hend)
    (MultilinearT6f.scalerNewSafe env hdiv hnext hend) (scalerMulSafe env hd) (RuntimeT.sliceIndexFail env)
    (RuntimeT.panicFmt env) (RuntimeT.panicBoundsCheck env)

end Rv64mc.Table.MultilinearT7c

/-- info: 'Rv64mc.Table.MultilinearT7c.scalerMulSafe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.MultilinearT7c.scalerMulSafe

/-- info: 'Rv64mc.Table.MultilinearT7c.eqKernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.MultilinearT7c.eqKernel
