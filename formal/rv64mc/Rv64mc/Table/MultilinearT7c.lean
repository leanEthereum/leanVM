/-
  Rv64mc.Table.MultilinearT7c

  Wave 7, track T3's total contracts of the multilinear family at the image (`liftProg Gen.fns`): `Scaler::mul`'s
  safety contract (`ScalerMulSafeT.safeT`), from its first total contract (`MultilinearT.scalerMul`), over the clmul
  table in the static data.

  ## Main results

  * `scalerMulSafe`
-/

import Rv64mc.Table.MultilinearT
import Rv64mc.Proof.Multilinear.ScalerMulSafeT

namespace Rv64mc.Table.MultilinearT7c

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Multilinear

variable (env : Env)

/-- `Scaler::mul`'s safety contract, from what `Scaler::new`'s safety contract leaves in the slot. -/
theorem scalerMulSafe (hd : FieldT.ClmulTable env) :
    ScalerMulSafeT.safeT env (liftProg fns) Idx.Verifier.Multilinear.Scaler.Mul
      Needs.Verifier.Multilinear.Scaler.Mul :=
  ScalerMulSafeT.safe (MultilinearT.scalerMul env hd)

end Rv64mc.Table.MultilinearT7c

/-- info: 'Rv64mc.Table.MultilinearT7c.scalerMulSafe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.MultilinearT7c.scalerMulSafe
