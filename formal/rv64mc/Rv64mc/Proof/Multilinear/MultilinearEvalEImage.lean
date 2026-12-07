/-
  Rv64mc.Proof.Multilinear.MultilinearEvalEImage

  **`verifier::multilinear::multilinear_eval::<E>` of the faithful image meets `MultilinearEvalEC`**
  (`total_image`), on the image's allocator with the class mask in the data, from the proved contracts at the image
  of `allocate_first_fit` (`AllocateFirstFit.total_image`), `Scaler::new` (`ScalerNew.total_image`), `Scaled::mul`
  (`ScaledMul.total_image`), `deallocate` (`Deallocate.total_image`), `panic_bounds_check` and `halt`.

  ## Main results

  * `Multilinear.MultilinearEvalE.total_image`
-/

import Rv64mc.Proof.Multilinear.MultilinearEvalE
import Rv64mc.Gen.Link.Verifier.Multilinear
import Rv64mc.Proof.Multilinear.ScalerNewImage
import Rv64mc.Proof.Alloc.AllocateFirstFitImage
import Rv64mc.Proof.Field.ScaledMul
import Rv64mc.Proof.Alloc.DeallocateImage
import Rv64mc.Proof.Alloc.Halt
import Rv64mc.Proof.Runtime.Panics

namespace Rv64mc.Proof.Multilinear.MultilinearEvalE

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap
open Rv64mc.Proof.Shared.Contracts (MultilinearEvalEC)

open MachineChecked.RiscV.Lift in
/-- **`multilinear_eval::<E>` of the faithful image meets `MultilinearEvalEC`**, on the image's allocator with the
class mask in the data, for every `need` at least its own (`Gen.Needs`' 816). -/
theorem total_image (env : EnvH) (hae : env.alloc = AllocEnv.image)
    (hd : (0xa0000348#64, 0x8888888888888888#64) ∈ env.data) {need : Nat} (hn : 816 ≤ need) :
    MultilinearEvalEC env (liftProg Gen.fns) Gen.Idx.Verifier.Multilinear.MultilinearEvalE need :=
  total Gen.Verifier.Multilinear.MultilinearEvalE.tmpl_eq Gen.Verifier.Multilinear.MultilinearEvalE.wf
    (Gen.Verifier.Multilinear.MultilinearEvalE.wf.d_ALLOCATOR.trans rfl) hae
    (Alloc.AllocateFirstFit.total_image env) (ScalerNew.total_image env hae le_rfl)
    (Field.ScaledMul.total_image env le_rfl) (Alloc.Deallocate.total_image env le_rfl)
    (Runtime.Panics.panicBoundsCheck_image env _) (Alloc.Halt.halt_image env) hd hn

end Rv64mc.Proof.Multilinear.MultilinearEvalE

/--
info: 'Rv64mc.Proof.Multilinear.MultilinearEvalE.total_image' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.Proof.Multilinear.MultilinearEvalE.total_image
