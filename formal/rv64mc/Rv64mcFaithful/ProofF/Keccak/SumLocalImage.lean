/-
  Rv64mcFaithful.ProofF.Keccak.SumLocalImage

  **`E::sum` over `verify_layer`'s closure 3 of the faithful image meets `SumLocalC`**: its function in `liftProg fns`
  is the template at the image's link (`tmpl_eq`, `wf`), so `SumLocal.total` applies at every `need` from its
  `GenF.Needs` value (`448`: its 160 bytes of frame above `dot`'s 288), from environment facts only: `dot` and
  `clmul` are proved at the image on the faithful base (`Multilinear.Dot.total_image`, `Field.Clmul.total_image`, from
  `clmul`'s class mask, `ClassMaskData`), and `dot`'s `assert_eq!` stub by `Runtime.Panics`.

  ## Main results

  * `total_image`
-/

import Rv64mcFaithful.ProofF.Keccak.SumLocal
import Rv64mc.GenF.Needs
import Rv64mcFaithful.ProofF.Keccak.Data
import Rv64mcFaithful.ProofF.Multilinear.Dot
import Rv64mcFaithful.ProofF.Runtime.Panics

namespace Rv64mc.ProofF.Keccak.SumLocal

open MachineChecked.RiscV.Lift

/-- **`E::sum` over `verify_layer`'s closure 3 of the faithful image meets `SumLocalC`**, for every `need` at least
`GenF.Needs`' value, from `clmul`'s class mask in the static data. -/
theorem total_image (env : EnvH) (hcm : ClassMaskData env) {need : Nat}
    (hn : GenF.Needs.Verifier.Field.E.SumMapZipChunksEIterEVerifyLayerClosure3 ≤ need) :
    SumLocalC env (liftProg GenF.fns) GenF.Idx.Verifier.Field.E.SumMapZipChunksEIterEVerifyLayerClosure3 need :=
  total GenF.Verifier.Field.E.SumMapZipChunksEIterEVerifyLayerClosure3.tmpl_eq
    GenF.Verifier.Field.E.SumMapZipChunksEIterEVerifyLayerClosure3.wf (le_trans (by decide) hn)
    (le_trans (by decide) hn)
    (Multilinear.Dot.total_image env hcm (Runtime.Panics.assertFailedUsizeUsize_image env 0) le_rfl)
    (Field.Clmul.total_image env hcm le_rfl)

end Rv64mc.ProofF.Keccak.SumLocal

/-- info: 'Rv64mc.ProofF.Keccak.SumLocal.total_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Keccak.SumLocal.total_image
