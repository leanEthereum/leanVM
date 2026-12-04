/-
  Rv64mcFaithful.ProofF.Runtime.BoxNewUninit.BoxNewUninitImage

  **`Box::<T>::new_uninit` of the faithful image meets `BoxNewUninitC`** (`total_image`), on the image's allocator;
  `allocate_first_fit` and `halt` are the image's.

  ## Main results

  * `total_image`
-/

import Rv64mcFaithful.ProofF.Runtime.BoxNewUninit.BoxNewUninit
import Rv64mcFaithful.ProofF.Alloc.AllocateFirstFitImage
import Rv64mcFaithful.ProofF.Alloc.Halt
import Rv64mc.GenF.Link.Alloc
import Rv64mc.GenF.Needs

namespace Rv64mc.ProofF.Runtime.BoxNewUninit

open RiscvZkvm.Rv64 Lprog Lprog.RiscV MachineChecked.RiscV.Lift Rv64mc.Heap

/-- **`Box::<T>::new_uninit` of the faithful image meets `BoxNewUninitC`**, on the image's allocator, for every
`need` at least its 48 bytes. -/
theorem total_image (env : EnvH) (hae : env.alloc = AllocEnv.image) {need : Nat}
    (hn : GenF.Needs.Alloc.Boxed.BoxNewUninit ≤ need) :
    Shared.BoxNewUninitC env (liftProg GenF.fns) GenF.Idx.Alloc.Boxed.BoxNewUninit need :=
  total GenF.Alloc.Boxed.BoxNewUninit.tmpl_eq GenF.Alloc.Boxed.BoxNewUninit.wf rfl
    (by unfold GenF.Needs.Alloc.Boxed.BoxNewUninit at hn; omega) hae (Alloc.AllocateFirstFit.total_image env)
    (Alloc.Halt.halt_image env)

end Rv64mc.ProofF.Runtime.BoxNewUninit

/-- info: 'Rv64mc.ProofF.Runtime.BoxNewUninit.total_image' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Runtime.BoxNewUninit.total_image
