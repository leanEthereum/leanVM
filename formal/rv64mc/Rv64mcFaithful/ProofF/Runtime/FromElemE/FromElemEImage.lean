/-
  Rv64mcFaithful.ProofF.Runtime.FromElemE.FromElemEImage

  **`vec![E::ZERO; n]` of the faithful image meets `FromElemEC`** (`total_image`), on the image's allocator;
  `allocate_first_fit`, `capacity_overflow`, `memset` and `halt` are the image's.

  ## Main results

  * `total_image`
-/

import Rv64mcFaithful.ProofF.Runtime.FromElemE.FromElemE
import Rv64mcFaithful.ProofF.Alloc.AllocateFirstFitImage
import Rv64mcFaithful.ProofF.Alloc.Halt
import Rv64mcFaithful.ProofF.Mem.Memset
import Rv64mc.GenF.Link.Alloc.Vec
import Rv64mc.GenF.Needs

namespace Rv64mc.ProofF.Runtime.FromElemE

open RiscvZkvm.Rv64 Lprog Lprog.RiscV MachineChecked.RiscV.Lift Rv64mc.Heap

/-- **`vec![E::ZERO; n]` of the faithful image meets `FromElemEC`**, on the image's allocator, for every `need` at
least its generated stack need. -/
theorem total_image (env : EnvH) (hae : env.alloc = AllocEnv.image) {need : Nat}
    (hn : GenF.Needs.Alloc.Vec.SpecFromElem.E.AsSpecFromElem.FromElemGlobal ≤ need) :
    Shared.FromElemEC env (liftProg GenF.fns) GenF.Idx.Alloc.Vec.SpecFromElem.E.AsSpecFromElem.FromElemGlobal
      need := by
  unfold GenF.Needs.Alloc.Vec.SpecFromElem.E.AsSpecFromElem.FromElemGlobal at hn
  exact total (needM := need - 80) GenF.Alloc.Vec.SpecFromElem.E.AsSpecFromElem.FromElemGlobal.tmpl_eq
    GenF.Alloc.Vec.SpecFromElem.E.AsSpecFromElem.FromElemGlobal.wf rfl hae (Alloc.AllocateFirstFit.total_image env)
    (Alloc.Halt.capacity_overflow_image env 0) (Mem.Memset.memset_image env _) (Alloc.Halt.halt_image env)
    (by omega)

end Rv64mc.ProofF.Runtime.FromElemE

/-- info: 'Rv64mc.ProofF.Runtime.FromElemE.total_image' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Rv64mc.ProofF.Runtime.FromElemE.total_image
