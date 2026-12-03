/-
  Rv64mcFaithful.ProofF.Field.PowersImage

  **`verifier::field::powers` of the faithful image meets `PowersC`** (`total_image`), on the image's allocator, from
  the proved contracts at the image of `allocate_first_fit` (`AllocateFirstFit.total_image`), `capacity_overflow`
  (`Alloc.Halt.capacity_overflow_image`), `clmul` (`Field.Clmul.total_image`, given its class mask in `env.data`) and
  `halt` (`Alloc.Halt.halt_image`). `grow_one` is never reached (`Powers.Loop`), so its contract is not needed.

  ## Main results

  * `total_image`
-/

import Rv64mcFaithful.ProofF.Field.Powers
import Rv64mc.GenF.Link.Verifier.Field
import Rv64mcFaithful.ProofF.Alloc.Halt

namespace Rv64mc.ProofF.Field.Powers

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap
open Rv64mc.ProofF.Shared.Contracts (PowersC)

open MachineChecked.RiscV.Lift in
/-- **`powers` of the faithful image meets `PowersC`**, on the image's allocator, given `clmul`'s class mask in
`env.data`, for every `need` at least its own (`GenF.Needs`' 384). -/
theorem total_image (env : EnvH) (hae : env.alloc = AllocEnv.image)
    (hd : (0xa0000348#64, 0x8888888888888888#64) ∈ env.data) {need : Nat} (hn : 384 ≤ need) :
    PowersC env (liftProg GenF.fns) GenF.Idx.Verifier.Field.Powers need := by
  have h := total (needC := need - 160) GenF.Verifier.Field.Powers.tmpl_eq GenF.Verifier.Field.Powers.wf
    (GenF.Verifier.Field.Powers.wf.d_ALLOCATOR.trans rfl) hae (Alloc.AllocateFirstFit.total_image env)
    (Alloc.Halt.capacity_overflow_image env _) (Clmul.total_image env hd (by omega)) (Alloc.Halt.halt_image env)
  rwa [show 160 + (need - 160) = need by omega] at h

end Rv64mc.ProofF.Field.Powers

/--
info: 'Rv64mc.ProofF.Field.Powers.total_image' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Rv64mc.ProofF.Field.Powers.total_image
