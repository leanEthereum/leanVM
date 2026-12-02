/-
  Rv64mcFaithful.ProofF.Transcript.SampleImage

  `Transcript::sample`'s contract at the faithful image: its function in `liftProg GenF.fns` is the template at the
  image's link, so `Sample.total` applies with `duplex_image`. The generated need is `896`: the frame's `16` above
  `duplex`'s `880`.

  ## Main results

  * `sample_image`
-/

import Rv64mcFaithful.ProofF.Transcript.Sample
import Rv64mcFaithful.ProofF.Transcript.DuplexImage

namespace Rv64mc.ProofF.Transcript.Sample

open MachineChecked.RiscV.Lift
open Rv64mc.ProofF.Shared (SampleC KeccakFData)

/-- **`Transcript::sample` of the faithful image keeps its contract**, at every stack need from the generated
`896`. -/
theorem sample_image {env : EnvH} (hdata : KeccakFData env) (hsl : env.stackLimit.toNat % 8 = 0) {need : Nat}
    (hn : 896 ≤ need) : SampleC env (liftProg GenF.fns) GenF.Idx.Verifier.Transcript.Transcript.Sample need :=
  total GenF.Verifier.Transcript.Transcript.Sample.tmpl_eq GenF.Verifier.Transcript.Transcript.Sample.wf
    (Duplex.duplex_image hdata hsl (le_refl 880)) (by omega)

end Rv64mc.ProofF.Transcript.Sample

/-- info: 'Rv64mc.ProofF.Transcript.Sample.sample_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Transcript.Sample.sample_image
