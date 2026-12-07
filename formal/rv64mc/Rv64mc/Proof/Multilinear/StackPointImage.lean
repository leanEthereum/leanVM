/-
  Rv64mc.Proof.Multilinear.StackPointImage

  **`verifier::multilinear::Placement::stack_point` of the faithful image meets `StackPointC`** (`total_image`), on
  the image's allocator, from the proved contracts at the image of `allocate_first_fit`
  (`AllocateFirstFit.total_image`), `deallocate` (`Deallocate.total_image`), `capacity_overflow` and `halt`, and from
  `concat`'s contract `ConcatSliceEC` as a hypothesis for every `need` at least `concat`'s (`Gen.Needs`' 320);
  `closed_image` discharges it with `ConcatSlice.total_image`, leaving only the allocator's environment fact.

  ## Main results

  * `Multilinear.StackPoint.total_image`
  * `Multilinear.StackPoint.closed_image`
-/

import Rv64mc.Proof.Multilinear.StackPoint
import Rv64mc.Gen.Link.Verifier.Multilinear
import Rv64mc.Proof.Alloc.AllocateFirstFitImage
import Rv64mc.Proof.Alloc.DeallocateImage
import Rv64mc.Proof.Alloc.Halt
import Rv64mc.Proof.Runtime.ConcatSlice.ConcatSliceImage

namespace Rv64mc.Proof.Multilinear.StackPoint

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Proof.Shared
open Rv64mc.Proof.Shared.Contracts (StackPointC)

open MachineChecked.RiscV.Lift in
/-- **`stack_point` of the faithful image meets `StackPointC`**, on the image's allocator, given `concat`'s
`ConcatSliceEC` for every `need` at least its own, for every `need` at least `stack_point`'s (`Gen.Needs`' 432). -/
theorem total_image (env : EnvH) (hae : env.alloc = AllocEnv.image)
    (hC : ∀ n, 320 ≤ n →
      ConcatSliceEC env (liftProg Gen.fns) Gen.Idx.Alloc.Slice.SliceRefSliceE.AsConcatE.Concat n)
    {need : Nat} (hn : 432 ≤ need) :
    StackPointC env (liftProg Gen.fns) Gen.Idx.Verifier.Multilinear.Placement.StackPoint need := by
  have h := total (needE := need - 112) Gen.Verifier.Multilinear.Placement.StackPoint.tmpl_eq
    Gen.Verifier.Multilinear.Placement.StackPoint.wf
    (Gen.Verifier.Multilinear.Placement.StackPoint.wf.d_ALLOCATOR.trans rfl) hae
    (Alloc.AllocateFirstFit.total_image env) (hC (need - 112) (by omega))
    (Alloc.Deallocate.total_image env (by omega)) (Alloc.Halt.capacity_overflow_image env _)
    (Alloc.Halt.halt_image env)
  rwa [show 112 + (need - 112) = need by omega] at h

open MachineChecked.RiscV.Lift in
/-- **`stack_point` of the faithful image meets `StackPointC`** with only the allocator's environment fact open:
`total_image` with `concat`'s contract discharged by `ConcatSlice.total_image`. -/
theorem closed_image (env : EnvH) (hae : env.alloc = AllocEnv.image) {need : Nat} (hn : 432 ≤ need) :
    StackPointC env (liftProg Gen.fns) Gen.Idx.Verifier.Multilinear.Placement.StackPoint need :=
  total_image env hae (fun n hn => Runtime.ConcatSlice.total_image env hae (need := n) hn) hn

end Rv64mc.Proof.Multilinear.StackPoint

/--
info: 'Rv64mc.Proof.Multilinear.StackPoint.total_image' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Rv64mc.Proof.Multilinear.StackPoint.total_image

/--
info: 'Rv64mc.Proof.Multilinear.StackPoint.closed_image' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Rv64mc.Proof.Multilinear.StackPoint.closed_image
