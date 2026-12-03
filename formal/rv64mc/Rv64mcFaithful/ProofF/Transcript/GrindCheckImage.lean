/-
  Rv64mcFaithful.ProofF.Transcript.GrindCheckImage

  `Transcript::grind_check`'s contract at the faithful image: its function in `liftProg GenF.fns` is the template at
  the image's link (`tmpl_eq`, `wf`), so `GrindCheck.total` applies, with the image's `duplex` (`duplex_image`, from
  `keccak_f`'s tables in the static data and an 8-aligned stack limit) and `panic_fmt` (`panic_fmt_image`). The
  generated need is `928`: the frame's `48` above `duplex`'s `880`.

  ## Main results

  * `grindCheck_image_of`: from `duplex`'s contract at the image
  * `grindCheck_image`: from environment facts only
-/

import Rv64mcFaithful.ProofF.Transcript.GrindCheck
import Rv64mcFaithful.ProofF.Transcript.DuplexImage

namespace Rv64mc.ProofF.Transcript.GrindCheck

open MachineChecked.RiscV.Lift
open Rv64mc.ProofF.Shared (DuplexC GrindCheckC KeccakFData)

/-- **`Transcript::grind_check` of the faithful image keeps its contract**, from `duplex`'s, at every stack need
from the generated `928`. -/
theorem grindCheck_image_of {env : EnvH}
    (hdup : DuplexC env (liftProg GenF.fns) GenF.Idx.Verifier.Transcript.Sponge.Duplex 880) {need : Nat}
    (hn : 928 ≤ need) :
    GrindCheckC env (liftProg GenF.fns) GenF.Idx.Verifier.Transcript.Transcript.GrindCheck need :=
  total GenF.Verifier.Transcript.Transcript.GrindCheck.tmpl_eq GenF.Verifier.Transcript.Transcript.GrindCheck.wf
    hdup (Alloc.Halt.panic_fmt_image env 0) (by omega) (by omega)

/-- **`Transcript::grind_check` of the faithful image keeps its contract**, from `keccak_f`'s tables in the static
data and an 8-aligned stack limit, at every stack need from the generated `928`. -/
theorem grindCheck_image {env : EnvH} (hdata : KeccakFData env) (hsl : env.stackLimit.toNat % 8 = 0) {need : Nat}
    (hn : 928 ≤ need) :
    GrindCheckC env (liftProg GenF.fns) GenF.Idx.Verifier.Transcript.Transcript.GrindCheck need :=
  grindCheck_image_of (Duplex.duplex_image hdata hsl le_rfl) hn

end Rv64mc.ProofF.Transcript.GrindCheck

/-- info: 'Rv64mc.ProofF.Transcript.GrindCheck.grindCheck_image_of' depends on axioms: [propext, Classical.choice,
  Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Transcript.GrindCheck.grindCheck_image_of

/-- info: 'Rv64mc.ProofF.Transcript.GrindCheck.grindCheck_image' depends on axioms: [propext, Classical.choice,
  Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Transcript.GrindCheck.grindCheck_image
