/-
  Rv64mc.Proof.Runtime.CloneE.CloneEImage

  **`<Vec<E> as Clone>::clone` of the faithful image meets `CloneEC`** (`total_image`), on the image's allocator;
  `allocate_first_fit`, `memcpy` and `halt` are the image's.

  ## Main results

  * `total_image`
-/

import Rv64mc.Proof.Runtime.CloneE.CloneE
import Rv64mc.Proof.Alloc.AllocateFirstFitImage
import Rv64mc.Proof.Alloc.Halt
import Rv64mc.Proof.Mem.Closure
import Rv64mc.Gen.Link.Alloc
import Rv64mc.Gen.Needs

namespace Rv64mc.Proof.Runtime.CloneE

open RiscvZkvm.Rv64 Lprog Lprog.RiscV MachineChecked.RiscV.Lift Rv64mc.Heap

/-- **`<Vec<E> as Clone>::clone` of the faithful image meets `CloneEC`**, on the image's allocator, for every `need`
at least its generated stack need. -/
theorem total_image (env : EnvH) (hae : env.alloc = AllocEnv.image) {need : Nat}
    (hn : Gen.Needs.Alloc.Vec.VecE.AsClone.Clone ≤ need) :
    Shared.CloneEC env (liftProg Gen.fns) Gen.Idx.Alloc.Vec.VecE.AsClone.Clone need := by
  unfold Gen.Needs.Alloc.Vec.VecE.AsClone.Clone at hn
  exact total (needM := need - 80) Gen.Alloc.Vec.VecE.AsClone.Clone.tmpl_eq Gen.Alloc.Vec.VecE.AsClone.Clone.wf rfl
    hae (Alloc.AllocateFirstFit.total_image env) (Mem.Closure.memcpy_image env (by omega))
    (Alloc.Halt.halt_image env) (by omega)

end Rv64mc.Proof.Runtime.CloneE

/-- info: 'Rv64mc.Proof.Runtime.CloneE.total_image' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Rv64mc.Proof.Runtime.CloneE.total_image
