/-
  Rv64mc.Proof.Field.PowersImage

  **`verifier::field::powers` of the faithful image meets `PowersC`** (`total_image`), on the image's allocator, from
  the proved contracts at the image of `allocate_first_fit` (`AllocateFirstFit.total_image`), `capacity_overflow`
  (`Alloc.Halt.capacity_overflow_image`), `clmul` (`Field.Clmul.total_image`, given its class mask in `env.data`) and
  `halt` (`Alloc.Halt.halt_image`). `grow_one` is never reached (`Powers.Loop`), so its contract is not needed.

  ## Main results

  * `total_image`
-/

import Rv64mc.Proof.Field.Powers
import Rv64mc.Gen.Link.Verifier.Field
import Rv64mc.Proof.Alloc.Halt

namespace Rv64mc.Proof.Field.Powers

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap
open Rv64mc.Proof.Shared.Contracts (PowersC)

open MachineChecked.RiscV.Lift in
/-- **`powers` of the faithful image meets `PowersC`**, on the image's allocator, given `clmul`'s class mask in
`env.data`, for every `need` at least its own (`Gen.Needs`' 384). -/
theorem total_image (env : EnvH) (hae : env.alloc = AllocEnv.image)
    (hd : (0xa0000348#64, 0x8888888888888888#64) ∈ env.data) {need : Nat} (hn : 384 ≤ need) :
    PowersC env (liftProg Gen.fns) Gen.Idx.Verifier.Field.Powers need := by
  have h := total (needC := need - 160) Gen.Verifier.Field.Powers.tmpl_eq Gen.Verifier.Field.Powers.wf
    (Gen.Verifier.Field.Powers.wf.d_ALLOCATOR.trans rfl) hae (Alloc.AllocateFirstFit.total_image env)
    (Alloc.Halt.capacity_overflow_image env _) (Clmul.total_image env hd (by omega)) (Alloc.Halt.halt_image env)
  rwa [show 160 + (need - 160) = need by omega] at h

end Rv64mc.Proof.Field.Powers

/--
info: 'Rv64mc.Proof.Field.Powers.total_image' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Rv64mc.Proof.Field.Powers.total_image
