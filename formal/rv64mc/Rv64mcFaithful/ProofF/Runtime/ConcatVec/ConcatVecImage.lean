/-
  Rv64mcFaithful.ProofF.Runtime.ConcatVec.ConcatVecImage

  **`<[Vec<E>] as Concat<E>>::concat` of the faithful image meets `ConcatVecEC`** (`total_image`), on the image's
  allocator; `allocate_first_fit`, `memcpy` and `halt` are the image's.

  ## Main results

  * `total_image`
-/

import Rv64mcFaithful.ProofF.Runtime.ConcatVec.ConcatVec
import Rv64mcFaithful.ProofF.Alloc.AllocateFirstFitImage
import Rv64mcFaithful.ProofF.Alloc.Halt
import Rv64mcFaithful.ProofF.Mem.Closure
import Rv64mc.GenF.Link.Alloc
import Rv64mc.GenF.Needs

namespace Rv64mc.ProofF.Runtime.ConcatVec

open RiscvZkvm.Rv64 Lprog Lprog.RiscV MachineChecked.RiscV.Lift Rv64mc.Heap

/-- **`[Vec<E>]::concat` of the faithful image meets `ConcatVecEC`**, on the image's allocator, for every `need` at
least its generated stack need. -/
theorem total_image (env : EnvH) (hae : env.alloc = AllocEnv.image) {need : Nat}
    (hn : GenF.Needs.Alloc.Slice.SliceVecE.AsConcatE.Concat ≤ need) :
    Shared.ConcatVecEC env (liftProg GenF.fns) GenF.Idx.Alloc.Slice.SliceVecE.AsConcatE.Concat need := by
  unfold GenF.Needs.Alloc.Slice.SliceVecE.AsConcatE.Concat at hn
  exact total (needC := need - 96) hae GenF.Alloc.Slice.SliceVecE.AsConcatE.Concat.tmpl_eq
    GenF.Alloc.Slice.SliceVecE.AsConcatE.Concat.wf rfl (by omega) (Alloc.AllocateFirstFit.total_image env)
    (Mem.Closure.memcpy_image env (by omega)) (Alloc.Halt.halt_image env)

end Rv64mc.ProofF.Runtime.ConcatVec

/-- info: 'Rv64mc.ProofF.Runtime.ConcatVec.total_image' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Rv64mc.ProofF.Runtime.ConcatVec.total_image
