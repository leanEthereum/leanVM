/-
  Rv64mcFaithful.ProofF.RingSwitch2.RingSwitchImage

  `verifier::ring_switch::ring_switch`'s contract at the faithful image: its function in `liftProg GenF.fns` is the
  template at the image's link (`tmpl_eq`, `wf`, the Link's addresses by `rfl`), so `RingSwitch2.total` applies,
  with every callee at the image: `grind_check` and `duplex` (from `keccak_f`'s tables in the static data and an
  8-aligned stack limit), `memcpy`, `halt`, `frobenius_8`, `poly_eval`, `clmul` (from the two class masks in the
  static data) and the allocator's contracts (`alloc_image_c`, `Deallocate.total_image`). The generated need is
  `1584`.

  ## Main results

  * `total_image`
-/

import Rv64mcFaithful.ProofF.RingSwitch2.RingSwitch
import Rv64mcFaithful.ProofF.Transcript.GrindCheckImage
import Rv64mcFaithful.ProofF.Transcript.DuplexImage
import Rv64mcFaithful.ProofF.Alloc.DeallocateImage
import Rv64mcFaithful.ProofF.Mem.Closure
import Rv64mcFaithful.ProofF.RingSwitch.Frobenius8.Frobenius8Image
import Rv64mcFaithful.ProofF.Multilinear.PolyEval

namespace Rv64mc.ProofF.RingSwitch2

open MachineChecked.RiscV.Lift
open Rv64mc.ProofF.Shared (RingSwitchC KeccakFData)

/-- **`ring_switch` of the faithful image keeps `RingSwitchC`**, on the image's allocator, from `keccak_f`'s tables
and the two class masks in the static data and an 8-aligned stack limit, at every stack need from the generated
`1584`. -/
theorem total_image {env : EnvH} (hae : env.alloc = AllocEnv.image) (hdata : KeccakFData env)
    (hsl : env.stackLimit.toNat % 8 = 0) (h1 : (0xa0000348#64, 0x8888888888888888#64) ∈ env.data)
    (h2 : (0xa00003e0#64, 0xaaaaaaaaaaaaaaaa#64) ∈ env.data) {need : Nat}
    (hn : GenF.Needs.Verifier.RingSwitch.RingSwitch ≤ need) :
    RingSwitchC env (liftProg GenF.fns) GenF.Idx.Verifier.RingSwitch.RingSwitch need := by
  obtain ⟨haff, -⟩ := Mem.Closure.alloc_image_c env (by rw [hae]; decide)
  exact total GenF.Verifier.RingSwitch.RingSwitch.tmpl_eq GenF.Verifier.RingSwitch.RingSwitch.wf
    ⟨rfl, rfl, rfl⟩ hn hae h1 h2 (Transcript.GrindCheck.grindCheck_image hdata hsl le_rfl)
    (Alloc.Deallocate.total_image env le_rfl) haff (Transcript.Duplex.duplex_image hdata hsl le_rfl)
    (Alloc.Halt.halt_image env) (Mem.Closure.memcpy_image env le_rfl) (RingSwitch.Frobenius8.total_image env h2)
    (Multilinear.PolyEval.total_image env h1 le_rfl) (Field.Clmul.total_image env h1 le_rfl)

end Rv64mc.ProofF.RingSwitch2

/-- info: 'Rv64mc.ProofF.RingSwitch2.total_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.RingSwitch2.total_image
