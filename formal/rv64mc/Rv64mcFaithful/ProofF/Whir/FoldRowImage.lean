/-
  Rv64mcFaithful.ProofF.Whir.FoldRowImage

  **`fold_row` at the faithful image**: its function in `liftProg fns` is the template at the image's link
  (`tmpl_eq`, `wf`), whose `ALLOCATOR` reference is at `0xa0002008` and whose class mask is at `0xa0000348`, so
  `total` applies with `clmul`'s (`Field.Clmul.total_image`), `deallocate`'s (`Alloc.Deallocate.total_image`) and
  `assert_failed`'s (`Runtime.Panics.assertFailedUsizeUsize_image`) proved contracts. Its hypotheses: the image's
  allocator and the class mask in the static data.

  ## Main results

  * `total_image`
-/

import Rv64mcFaithful.ProofF.Whir.FoldRow
import Rv64mcFaithful.ProofF.Field.Clmul
import Rv64mcFaithful.ProofF.Alloc.DeallocateImage
import Rv64mcFaithful.ProofF.Runtime.Panics
import Rv64mc.GenF.Link.Verifier.Whir
import Rv64mc.GenF.Needs

namespace Rv64mc.ProofF.Whir.FoldRow

open MachineChecked.RiscV.Lift

/-- **`fold_row` of the faithful image meets `FoldRowC`**, on the image's allocator, with the class mask
`0x8888…` at `0xa0000348` in `env.data`, at every stack of at least its generated need. -/
theorem total_image {env : EnvH} (hae : env.alloc = AllocEnv.image)
    (hd : (0xa0000348#64, 0x8888888888888888#64) ∈ env.data) {need : Nat}
    (hneed : GenF.Needs.Verifier.Whir.FoldRow ≤ need) :
    FoldRowC env (liftProg GenF.fns) GenF.Idx.Verifier.Whir.FoldRow need :=
  total GenF.Verifier.Whir.FoldRow.tmpl_eq GenF.Verifier.Whir.FoldRow.wf hae rfl hd
    (Field.Clmul.total_image env hd le_rfl) (Alloc.Deallocate.total_image env le_rfl)
    (Runtime.Panics.assertFailedUsizeUsize_image env 0) hneed
    (by simp only [GenF.Needs.Verifier.Whir.FoldRow] at hneed; omega)
    (by simp only [GenF.Needs.Verifier.Whir.FoldRow] at hneed; omega)

end Rv64mc.ProofF.Whir.FoldRow

/-- info: 'Rv64mc.ProofF.Whir.FoldRow.total_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Whir.FoldRow.total_image
