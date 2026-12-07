/-
  Rv64mc.Proof.Runtime.ConcatSlice.ConcatSliceImage

  **`<[&[E]] as Concat<E>>::concat` of the faithful image meets `ConcatSliceEC`** (`total_image`), on the image's
  allocator; `allocate_first_fit`, `memcpy` and `halt` are the image's.

  ## Main results

  * `total_image`
-/

import Rv64mc.Proof.Runtime.ConcatSlice.ConcatSlice
import Rv64mc.Proof.Alloc.AllocateFirstFitImage
import Rv64mc.Proof.Alloc.Halt
import Rv64mc.Proof.Mem.Closure
import Rv64mc.Gen.Link.Alloc
import Rv64mc.Gen.Needs

namespace Rv64mc.Proof.Runtime.ConcatSlice

open RiscvZkvm.Rv64 Lprog Lprog.RiscV MachineChecked.RiscV.Lift Rv64mc.Heap

/-- **`[&[E]]::concat` of the faithful image meets `ConcatSliceEC`**, on the image's allocator, for every `need` at
least its generated stack need. -/
theorem total_image (env : EnvH) (hae : env.alloc = AllocEnv.image) {need : Nat}
    (hn : Gen.Needs.Alloc.Slice.SliceRefSliceE.AsConcatE.Concat ≤ need) :
    Shared.ConcatSliceEC env (liftProg Gen.fns) Gen.Idx.Alloc.Slice.SliceRefSliceE.AsConcatE.Concat need := by
  unfold Gen.Needs.Alloc.Slice.SliceRefSliceE.AsConcatE.Concat at hn
  exact total (needC := need - 96) hae Gen.Alloc.Slice.SliceRefSliceE.AsConcatE.Concat.tmpl_eq
    Gen.Alloc.Slice.SliceRefSliceE.AsConcatE.Concat.wf rfl (by omega) (Alloc.AllocateFirstFit.total_image env)
    (Mem.Closure.memcpy_image env (by omega)) (Alloc.Halt.halt_image env)

end Rv64mc.Proof.Runtime.ConcatSlice

/-- info: 'Rv64mc.Proof.Runtime.ConcatSlice.total_image' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Rv64mc.Proof.Runtime.ConcatSlice.total_image
