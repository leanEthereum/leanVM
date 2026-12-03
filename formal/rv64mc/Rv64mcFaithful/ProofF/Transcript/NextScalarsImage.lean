/-
  Rv64mcFaithful.ProofF.Transcript.NextScalarsImage

  `Transcript::next_scalars`' contract at the faithful image: its function in `liftProg GenF.fns` is the template at
  the image's link (`tmpl_eq`, `wf`), so `NextScalars.total` applies, with the image's `duplex` (`duplex_image`, from
  `keccak_f`'s tables in the static data and an 8-aligned stack limit), `panic_fmt`, `halt`, and the allocator's
  contracts (`alloc_image_c`, `Deallocate.total_image`). The generated need is `1040`: the frame's `160` above
  `duplex`'s `880`.

  ## Main results

  * `total_image`
-/

import Rv64mcFaithful.ProofF.Transcript.NextScalars
import Rv64mcFaithful.ProofF.Transcript.DuplexImage
import Rv64mcFaithful.ProofF.Alloc.DeallocateImage
import Rv64mcFaithful.ProofF.Mem.Closure

namespace Rv64mc.ProofF.Transcript.NextScalars

open MachineChecked.RiscV.Lift
open Rv64mc.ProofF.Shared (NextScalarsC KeccakFData)

/-- **`Transcript::next_scalars` of the faithful image keeps its contract**, on the image's allocator, from
`keccak_f`'s tables in the static data and an 8-aligned stack limit, at every stack need from the generated
`1040`. -/
theorem total_image {env : EnvH} (hae : env.alloc = AllocEnv.image) (hdata : KeccakFData env)
    (hsl : env.stackLimit.toNat % 8 = 0) {need : Nat}
    (hn : GenF.Needs.Verifier.Transcript.Transcript.NextScalars ≤ need) :
    NextScalarsC env (liftProg GenF.fns) GenF.Idx.Verifier.Transcript.Transcript.NextScalars need := by
  unfold GenF.Needs.Verifier.Transcript.Transcript.NextScalars at hn
  obtain ⟨haff, -, -, -, hgro⟩ := Mem.Closure.alloc_image_c env (by rw [hae]; decide)
  exact total GenF.Verifier.Transcript.Transcript.NextScalars.tmpl_eq GenF.Verifier.Transcript.Transcript.NextScalars.wf
    hae rfl (Duplex.duplex_image hdata hsl le_rfl) (Alloc.Halt.panic_fmt_image env 0) haff (Alloc.Halt.halt_image env)
    (hgro 224 le_rfl).2.2.2.2.2.2.2.2 (Alloc.Deallocate.total_image env le_rfl) (by omega) (by omega) (by omega)
    (by omega)

end Rv64mc.ProofF.Transcript.NextScalars

/-- info: 'Rv64mc.ProofF.Transcript.NextScalars.total_image' depends on axioms: [propext, Classical.choice,
  Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Transcript.NextScalars.total_image
