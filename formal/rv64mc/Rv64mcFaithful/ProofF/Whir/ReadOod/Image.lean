/-
  Rv64mcFaithful.ProofF.Whir.ReadOod.Image

  **`read_ood` at the faithful image**: its function in `liftProg GenF.fns` is the template at the image's link
  (`tmpl_eq`, `wf`), so `total` applies with every part proved and every callee at the image, at the frame's need
  `n = 1024 - 0x60`.

  ## Main results

  * `total_image`
-/

import Rv64mcFaithful.ProofF.Whir.ReadOod.ReadOod
import Rv64mcFaithful.ProofF.Whir.ReadOod.P0
import Rv64mcFaithful.ProofF.Whir.ReadOod.P1
import Rv64mcFaithful.ProofF.Whir.ReadOod.P2
import Rv64mcFaithful.ProofF.Transcript.GrindCheckImage
import Rv64mcFaithful.ProofF.Transcript.DuplexImage
import Rv64mcFaithful.ProofF.Runtime.Panics
import Rv64mcFaithful.ProofF.Alloc.DeallocateImage
import Rv64mcFaithful.ProofF.Mem.Closure
import Rv64mc.GenF.Link.Verifier
import Rv64mc.GenF.Needs

namespace Rv64mc.ProofF.Whir.ReadOod

open MachineChecked.RiscV.Lift
open Rv64mc.ProofF.Shared (KeccakFData ReadOodC)

/-- **`read_ood` of the faithful image meets `ReadOodC`**, on the image's allocator, from `keccak_f`'s tables in the
static data and an 8-aligned stack limit, at every stack need from the generated `1024`. -/
theorem total_image {env : EnvH} (hae : env.alloc = AllocEnv.image) (hdata : KeccakFData env)
    (hsl : env.stackLimit.toNat % 8 = 0) {need : Nat} (hn : GenF.Needs.Verifier.ReadOod ≤ need) :
    ReadOodC env (liftProg GenF.fns) GenF.Idx.Verifier.ReadOod need := by
  have htop : env.alloc.top % 8 = 0 := by rw [hae]; decide
  obtain ⟨haff, -⟩ := Mem.Closure.alloc_image_c env htop
  have hn' : 0x60 + 928 ≤ need := by simp only [GenF.Needs.Verifier.ReadOod] at hn; omega
  exact total (n := 928) r0_proof r1_proof r2_proof GenF.Verifier.ReadOod.tmpl_eq GenF.Verifier.ReadOod.wf hae
    (GenF.Verifier.ReadOod.wf.d_ALLOCATOR.trans rfl) (GenF.Verifier.ReadOod.wf.d_ALLOCATOR_1.trans rfl) haff
    (Alloc.Deallocate.total_image env (by omega)) (Transcript.Duplex.duplex_image hdata hsl (by omega))
    (Transcript.GrindCheck.grindCheck_image hdata hsl le_rfl) (Alloc.Halt.capacity_overflow_image env 0)
    (Alloc.Halt.panic_fmt_image env 0) (Runtime.Panics.panicBoundsCheck_image env 0) (Alloc.Halt.halt_image env) hn'

end Rv64mc.ProofF.Whir.ReadOod

/-- info: 'Rv64mc.ProofF.Whir.ReadOod.total_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Whir.ReadOod.total_image
