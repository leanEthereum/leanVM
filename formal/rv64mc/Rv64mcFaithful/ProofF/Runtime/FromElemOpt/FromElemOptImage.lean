/-
  Rv64mcFaithful.ProofF.Runtime.FromElemOpt.FromElemOptImage

  **`<Option<E> as SpecFromElem>::from_elem` of the faithful image meets `FromElemOptEC`** (`total_image`), on the
  image's allocator, from the word of static data the code loads its capacity bound `isize::MAX / 24` from;
  `allocate_first_fit`, `halt` and `capacity_overflow` are the image's.

  ## Main results

  * `total_image`
-/

import Rv64mcFaithful.ProofF.Runtime.FromElemOpt.FromElemOpt
import Rv64mcFaithful.ProofF.Alloc.AllocateFirstFitImage
import Rv64mcFaithful.ProofF.Alloc.Halt
import Rv64mc.GenF.Link.Alloc.Vec
import Rv64mc.GenF.Needs

namespace Rv64mc.ProofF.Runtime.FromElemOpt

open RiscvZkvm.Rv64 Lprog Lprog.RiscV MachineChecked.RiscV.Lift Rv64mc.Heap

/-- **`vec![o; n]` of the faithful image meets `FromElemOptEC`**, on the image's allocator, with the capacity bound
in the static data, for every `need` at least its 80 bytes. -/
theorem total_image (env : EnvH) (hae : env.alloc = AllocEnv.image)
    (hdat : (0xa0000388#64, 0x0555555555555555#64) ∈ env.data) {need : Nat}
    (hn : GenF.Needs.Alloc.Vec.SpecFromElem.OptionE.AsSpecFromElem.FromElemGlobal ≤ need) :
    Shared.FromElemOptEC env (liftProg GenF.fns)
      GenF.Idx.Alloc.Vec.SpecFromElem.OptionE.AsSpecFromElem.FromElemGlobal need :=
  total GenF.Alloc.Vec.SpecFromElem.OptionE.AsSpecFromElem.FromElemGlobal.tmpl_eq
    GenF.Alloc.Vec.SpecFromElem.OptionE.AsSpecFromElem.FromElemGlobal.wf rfl hdat
    (by unfold GenF.Needs.Alloc.Vec.SpecFromElem.OptionE.AsSpecFromElem.FromElemGlobal at hn; omega)
    hae (Alloc.AllocateFirstFit.total_image env) (Alloc.Halt.capacity_overflow_image env 0)
    (Alloc.Halt.halt_image env)

end Rv64mc.ProofF.Runtime.FromElemOpt

/-- info: 'Rv64mc.ProofF.Runtime.FromElemOpt.total_image' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Rv64mc.ProofF.Runtime.FromElemOpt.total_image
