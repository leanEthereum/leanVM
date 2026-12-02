/-
  Rv64mcFaithful.ProofF.Keccak.SumLocalImage

  **`E::sum` over `verify_layer`'s closure 3 of the faithful image meets `SumLocalC`**: its function in `liftProg fns`
  is the template at the image's link (`tmpl_eq`, `wf`), so `SumLocal.total` applies at every `need` from its
  `GenF.Needs` value (`448`: its 160 bytes of frame above `dot`'s 288), with `dot`'s and `clmul`'s frozen contracts
  (track F's `DotC`, `ClmulC`, copied in `Keccak/Callees.lean`) as hypotheses until their owner's image theorems land.

  ## Main results

  * `total_image`
-/

import Rv64mcFaithful.ProofF.Keccak.SumLocal
import Rv64mc.GenF.Needs

namespace Rv64mc.ProofF.Keccak.SumLocal

open MachineChecked.RiscV.Lift Rv64mc.ProofF.Keccak.Callees

/-- **`E::sum` over `verify_layer`'s closure 3 of the faithful image meets `SumLocalC`**, for every `need` at least
`GenF.Needs`' value, given `dot`'s and `clmul`'s contracts at the image. -/
theorem total_image (env : EnvH) {need : Nat}
    (hn : GenF.Needs.Verifier.Field.E.SumMapZipChunksEIterEVerifyLayerClosure3 ≤ need)
    (hD : DotC env (liftProg GenF.fns) GenF.Idx.Verifier.Multilinear.Dot GenF.Needs.Verifier.Multilinear.Dot)
    (hC : ClmulC env (liftProg GenF.fns) GenF.Idx.Verifier.Field.Clmul GenF.Needs.Verifier.Field.Clmul) :
    SumLocalC env (liftProg GenF.fns) GenF.Idx.Verifier.Field.E.SumMapZipChunksEIterEVerifyLayerClosure3 need :=
  total GenF.Verifier.Field.E.SumMapZipChunksEIterEVerifyLayerClosure3.tmpl_eq
    GenF.Verifier.Field.E.SumMapZipChunksEIterEVerifyLayerClosure3.wf (le_trans (by decide) hn)
    (le_trans (by decide) hn) hD hC

end Rv64mc.ProofF.Keccak.SumLocal

/-- info: 'Rv64mc.ProofF.Keccak.SumLocal.total_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Keccak.SumLocal.total_image
