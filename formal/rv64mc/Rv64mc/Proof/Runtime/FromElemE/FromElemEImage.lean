/-
  Rv64mc.Proof.Runtime.FromElemE.FromElemEImage

  **`vec![E::ZERO; n]` of the faithful image meets `FromElemEC`** (`total_image`), on the image's allocator;
  `allocate_first_fit`, `capacity_overflow`, `memset` and `halt` are the image's.

  ## Main results

  * `total_image`
-/

import Rv64mc.Proof.Runtime.FromElemE.FromElemE
import Rv64mc.Proof.Alloc.AllocateFirstFitImage
import Rv64mc.Proof.Alloc.Halt
import Rv64mc.Proof.Mem.Memset
import Rv64mc.Gen.Link.Alloc.Vec
import Rv64mc.Gen.Needs

namespace Rv64mc.Proof.Runtime.FromElemE

open RiscvZkvm.Rv64 Lprog Lprog.RiscV MachineChecked.RiscV.Lift Rv64mc.Heap

/-- **`vec![E::ZERO; n]` of the faithful image meets `FromElemEC`**, on the image's allocator, for every `need` at
least its generated stack need. -/
theorem total_image (env : EnvH) (hae : env.alloc = AllocEnv.image) {need : Nat}
    (hn : Gen.Needs.Alloc.Vec.SpecFromElem.E.AsSpecFromElem.FromElemGlobal ≤ need) :
    Shared.FromElemEC env (liftProg Gen.fns) Gen.Idx.Alloc.Vec.SpecFromElem.E.AsSpecFromElem.FromElemGlobal
      need := by
  unfold Gen.Needs.Alloc.Vec.SpecFromElem.E.AsSpecFromElem.FromElemGlobal at hn
  exact total (needM := need - 80) Gen.Alloc.Vec.SpecFromElem.E.AsSpecFromElem.FromElemGlobal.tmpl_eq
    Gen.Alloc.Vec.SpecFromElem.E.AsSpecFromElem.FromElemGlobal.wf rfl hae (Alloc.AllocateFirstFit.total_image env)
    (Alloc.Halt.capacity_overflow_image env 0) (Mem.Memset.memset_image env _) (Alloc.Halt.halt_image env)
    (by omega)

end Rv64mc.Proof.Runtime.FromElemE

/-- info: 'Rv64mc.Proof.Runtime.FromElemE.total_image' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Rv64mc.Proof.Runtime.FromElemE.total_image
