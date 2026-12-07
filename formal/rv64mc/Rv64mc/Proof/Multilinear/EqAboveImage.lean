/-
  Rv64mc.Proof.Multilinear.EqAboveImage

  **`verifier::multilinear::Placement::eq_above` of the faithful image meets `EqAboveC`** (`total_image`), on the
  image's allocator with the clmul mask in the data, from the proved contracts at the image of `allocate_first_fit`
  (`AllocateFirstFit.total_image`), `eq_eval` (`EqEval.total_image`), `deallocate` (`Deallocate.total_image`),
  `capacity_overflow`, `slice_index_fail` and `halt`.

  ## Main results

  * `Multilinear.EqAbove.total_image`
-/

import Rv64mc.Proof.Multilinear.EqAbove
import Rv64mc.Gen.Link.Verifier.Multilinear
import Rv64mc.Proof.Multilinear.EqEval
import Rv64mc.Proof.Alloc.DeallocateImage
import Rv64mc.Proof.Alloc.Halt
import Rv64mc.Proof.Runtime.Panics

namespace Rv64mc.Proof.Multilinear.EqAbove

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap
open Rv64mc.Proof.Shared.Contracts (EqAboveC)

open MachineChecked.RiscV.Lift in
/-- **`eq_above` of the faithful image meets `EqAboveC`**, on the image's allocator with `eq_eval`'s clmul mask in
the data, for every `need` at least its own (`Gen.Needs`' 368). -/
theorem total_image (env : EnvH) (hae : env.alloc = AllocEnv.image)
    (hd : (0xa0000348#64, 0x8888888888888888#64) ∈ env.data) {need : Nat} (hn : 368 ≤ need) :
    EqAboveC env (liftProg Gen.fns) Gen.Idx.Verifier.Multilinear.Placement.EqAbove need := by
  have h := total (needE := need - 96) Gen.Verifier.Multilinear.Placement.EqAbove.tmpl_eq
    Gen.Verifier.Multilinear.Placement.EqAbove.wf
    (Gen.Verifier.Multilinear.Placement.EqAbove.wf.d_ALLOCATOR.trans rfl) hae
    (Alloc.AllocateFirstFit.total_image env) (Multilinear.EqEval.total_image env hd (by omega))
    (Alloc.Deallocate.total_image env (by omega)) (Alloc.Halt.capacity_overflow_image env _)
    (Runtime.Panics.sliceIndexFail_image env _) (Alloc.Halt.halt_image env)
  rwa [show 96 + (need - 96) = need by omega] at h

end Rv64mc.Proof.Multilinear.EqAbove

/--
info: 'Rv64mc.Proof.Multilinear.EqAbove.total_image' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Rv64mc.Proof.Multilinear.EqAbove.total_image
