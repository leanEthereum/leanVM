/-
  Rv64mc.Proof.Multilinear.EqKernelImage

  **`verifier::multilinear::eq_kernel` of the faithful image meets `EqKernelC`** (`total_image`), on the image's
  allocator with the class mask in the data, from the proved contracts at the image of `capacity_overflow`,
  `allocate_first_fit` (`AllocateFirstFit.total_image`), `memset` (`Mem.Memset.memsetH_image`), `Scaler::new`
  (`ScalerNew.total_image`), `Scaled::mul` (`ScaledMul.total_image`), `deallocate` (`Deallocate.total_image`),
  `slice_index_fail`, `panic_fmt` and `halt`.

  ## Main results

  * `Multilinear.EqKernel.total_image`
-/

import Rv64mc.Proof.Multilinear.EqKernel
import Rv64mc.Gen.Link.Verifier.Multilinear
import Rv64mc.Proof.Multilinear.ScalerNewImage
import Rv64mc.Proof.Alloc.AllocateFirstFitImage
import Rv64mc.Proof.Field.ScaledMul
import Rv64mc.Proof.Alloc.DeallocateImage
import Rv64mc.Proof.Mem.Memset
import Rv64mc.Proof.Alloc.Halt
import Rv64mc.Proof.Runtime.Panics

namespace Rv64mc.Proof.Multilinear.EqKernel

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap
open Rv64mc.Proof.Shared.Contracts (EqKernelC)

open MachineChecked.RiscV.Lift in
/-- **`eq_kernel` of the faithful image meets `EqKernelC`**, on the image's allocator with the class mask in the
data, for every `need` at least its own (`Gen.Needs`' 752). -/
theorem total_image (env : EnvH) (hae : env.alloc = AllocEnv.image)
    (hd : (0xa0000348#64, 0x8888888888888888#64) ∈ env.data) {need : Nat} (hn : 752 ≤ need) :
    EqKernelC env (liftProg Gen.fns) Gen.Idx.Verifier.Multilinear.EqKernel need :=
  total Gen.Verifier.Multilinear.EqKernel.tmpl_eq Gen.Verifier.Multilinear.EqKernel.wf
    (Gen.Verifier.Multilinear.EqKernel.wf.d_ALLOCATOR.trans rfl) hae (Alloc.Halt.capacity_overflow_image env _)
    (Alloc.AllocateFirstFit.total_image env) (Mem.Memset.memsetH_image env (by rw [hae]; rfl) _)
    (ScalerNew.total_image env hae le_rfl) (Field.ScaledMul.total_image env le_rfl)
    (Alloc.Deallocate.total_image env le_rfl) (Runtime.Panics.sliceIndexFail_image env _)
    (Alloc.Halt.panic_fmt_image env _) (Alloc.Halt.halt_image env) hd hn

end Rv64mc.Proof.Multilinear.EqKernel

/--
info: 'Rv64mc.Proof.Multilinear.EqKernel.total_image' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.Proof.Multilinear.EqKernel.total_image
