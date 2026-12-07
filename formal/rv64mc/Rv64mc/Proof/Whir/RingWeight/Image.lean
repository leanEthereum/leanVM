/-
  Rv64mc.Proof.Whir.RingWeight.Image

  **`RingWeight::evaluate` at the faithful image**: its function in `liftProg fns` is the template at the image's
  link (`tmpl_eq`, `wf`), whose `ALLOCATOR` reference is at `0xa0002008`, so `total` applies with the parts' proofs
  and the proved contracts of `allocate_first_fit` (`Mem.Closure.alloc_image_c`), `memcpy`
  (`Mem.Closure.memcpy_image`), `deallocate` (`Alloc.Deallocate.total_image`), `assert_failed`
  (`Runtime.Panics.assertFailedUsizeUsize_image`) and `halt` (`Alloc.Halt.halt_image`). Its hypotheses: the image's
  allocator, and the two class masks P0 and P7 load from the static data.

  ## Main results

  * `total_image`
-/

import Rv64mc.Proof.Whir.RingWeight.RingWeight
import Rv64mc.Proof.Whir.RingWeight.P0
import Rv64mc.Proof.Whir.RingWeight.P1
import Rv64mc.Proof.Whir.RingWeight.P2
import Rv64mc.Proof.Whir.RingWeight.P3
import Rv64mc.Proof.Whir.RingWeight.P4
import Rv64mc.Proof.Whir.RingWeight.P5
import Rv64mc.Proof.Whir.RingWeight.P6
import Rv64mc.Proof.Whir.RingWeight.P7
import Rv64mc.Proof.Whir.RingWeight.PX
import Rv64mc.Proof.Whir.RingWeight.PL
import Rv64mc.Proof.Whir.RingWeight.PR
import Rv64mc.Proof.Mem.Closure
import Rv64mc.Proof.Alloc.DeallocateImage
import Rv64mc.Proof.Alloc.Halt
import Rv64mc.Proof.Runtime.Panics
import Rv64mc.Gen.Link.Verifier.RingSwitch
import Rv64mc.Gen.Needs
import Rv64mc.Proof.Shared.Contracts.MaskData

namespace Rv64mc.Proof.Whir.RingWeight

open MachineChecked.RiscV.Lift

/-- **`RingWeight::evaluate` of the faithful image meets `RingEvalC`**, on the image's allocator, with the class
masks `0x8888…` at `0xa0000348` and `0xaaaa…` at `0xa00003e0` in `env.data`, at every stack of at least its
generated need. -/
theorem total_image {env : EnvH} (hae : env.alloc = AllocEnv.image)
    (hd8 : (0xa0000348#64, 0x8888888888888888#64) ∈ env.data)
    (hda : Shared.MaskAData env) {need : Nat}
    (hneed : Gen.Needs.Verifier.RingSwitch.RingWeight.Evaluate ≤ need) :
    RingEvalC env (liftProg Gen.fns) Gen.Idx.Verifier.RingSwitch.RingWeight.Evaluate need :=
  total (n := 80) (p0_proof (L := Gen.Verifier.RingSwitch.RingWeight.Evaluate.link) hd8) p1_proof p2_proof
    p3_proof p4_proof p5_proof p6_proof (p7_proof (L := Gen.Verifier.RingSwitch.RingWeight.Evaluate.link) hda)
    px_proof pl_proof pr_proof Gen.Verifier.RingSwitch.RingWeight.Evaluate.tmpl_eq
    Gen.Verifier.RingSwitch.RingWeight.Evaluate.wf hae rfl
    (Mem.Closure.alloc_image_c env (by rw [hae]; decide)).1 (Mem.Closure.memcpy_image env (by omega))
    (Alloc.Deallocate.total_image env le_rfl) (Runtime.Panics.assertFailedUsizeUsize_image env 0)
    (Alloc.Halt.halt_image env)
    (by simp only [Gen.Needs.Verifier.RingSwitch.RingWeight.Evaluate] at hneed; omega)

end Rv64mc.Proof.Whir.RingWeight

/-- info: 'Rv64mc.Proof.Whir.RingWeight.total_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Whir.RingWeight.total_image
