/-
  Rv64mcFaithful.ProofF.Whir.GluedEval.Image

  **`GluedWeight::evaluate` at the faithful image**: its function in `liftProg fns` is the template at the image's
  link (`tmpl_eq`, `wf`), whose `ALLOCATOR` reference is at `0xa0002008` and whose class mask is at `0xa0000348`, so
  `total` applies with its parts' proofs and its callees' proved contracts at the need below its frame:
  `subspace_roots`, `allocate_first_fit`, `K::inv`, `eq_eval`, `Subspace::at`, `deallocate` and `halt`.

  ## Main results

  * `total_image`
-/

import Rv64mcFaithful.ProofF.Whir.GluedEval.GluedEval
import Rv64mcFaithful.ProofF.Whir.GluedEval.P1
import Rv64mcFaithful.ProofF.Whir.GluedEval.P2
import Rv64mcFaithful.ProofF.Whir.GluedEval.P3
import Rv64mcFaithful.ProofF.Whir.GluedEval.P4
import Rv64mcFaithful.ProofF.Whir.GluedEval.P5
import Rv64mcFaithful.ProofF.Whir.GluedEval.P6
import Rv64mcFaithful.ProofF.Whir.GluedEval.P7
import Rv64mcFaithful.ProofF.Whir.GluedEval.P8
import Rv64mcFaithful.ProofF.Whir.GluedEval.P9
import Rv64mcFaithful.ProofF.Whir.GluedEval.P10
import Rv64mcFaithful.ProofF.Whir.GluedEval.PB1
import Rv64mcFaithful.ProofF.Whir.GluedEval.PB3
import Rv64mcFaithful.ProofF.Whir.GluedEval.PB4
import Rv64mcFaithful.ProofF.Whir.GluedEval.PB5
import Rv64mcFaithful.ProofF.Whir.GluedEval.PB6
import Rv64mcFaithful.ProofF.Whir.GluedEval.PB7
import Rv64mcFaithful.ProofF.Whir.GluedEval.PB8
import Rv64mcFaithful.ProofF.Whir.SubspaceRootsImage
import Rv64mcFaithful.ProofF.Whir.SubspaceAtImage
import Rv64mcFaithful.ProofF.Field.KInv
import Rv64mcFaithful.ProofF.Multilinear.EqEval
import Rv64mcFaithful.ProofF.Alloc.AllocateFirstFitImage
import Rv64mcFaithful.ProofF.Alloc.DeallocateImage
import Rv64mcFaithful.ProofF.Alloc.Halt
import Rv64mcFaithful.ProofF.Mem.Closure
import Rv64mc.GenF.Link.Verifier.Whir
import Rv64mc.GenF.Needs

namespace Rv64mc.ProofF.Whir.GluedEval

open MachineChecked.RiscV.Lift

/-- **`GluedWeight::evaluate` of the faithful image meets `GluedEvalC`**, on the image's allocator, with the class
mask `0x8888…` at `0xa0000348` in `env.data`, at every stack of at least its generated need. -/
theorem total_image {env : EnvH} (hae : env.alloc = AllocEnv.image)
    (hd : (0xa0000348#64, 0x8888888888888888#64) ∈ env.data) {need : Nat}
    (hneed : GenF.Needs.Verifier.Whir.GluedWeight.Evaluate ≤ need) :
    GluedEvalC env (liftProg GenF.fns) GenF.Idx.Verifier.Whir.GluedWeight.Evaluate need :=
  total (n := 688) b1_proof b2_proof b3_proof b4_proof b5_proof b6_proof b7_proof b8_proof i1_proof i2_proof
    i3_proof i4_proof i5_proof i6_proof i7_proof i8_proof i9_proof i10_proof
    GenF.Verifier.Whir.GluedWeight.Evaluate.tmpl_eq GenF.Verifier.Whir.GluedWeight.Evaluate.wf hae rfl hd
    (SubspaceRoots.total_image hae hd (Mem.Closure.memmove_image env le_rfl) (Mem.Closure.memcpy_image env le_rfl)
      (by decide) (by decide))
    (Alloc.AllocateFirstFit.total_image env) (Field.KInv.total_image env hd (by decide))
    (Multilinear.EqEval.total_image env hd (by decide))
    (SubspaceAt.total_image hae (Field.Clmul.total_image env hd le_rfl) (by decide))
    (Alloc.Deallocate.total_image env (by decide)) (Alloc.Halt.halt_image env)
    (by simp only [GenF.Needs.Verifier.Whir.GluedWeight.Evaluate] at hneed; omega)

end Rv64mc.ProofF.Whir.GluedEval

/-- info: 'Rv64mc.ProofF.Whir.GluedEval.total_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Whir.GluedEval.total_image
