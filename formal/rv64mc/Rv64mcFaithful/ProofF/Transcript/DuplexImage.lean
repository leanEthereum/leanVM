/-
  Rv64mcFaithful.ProofF.Transcript.DuplexImage

  `Sponge::duplex`'s contract at the faithful image: its function in `liftProg GenF.fns` is the template at the
  image's link (`tmpl_eq`, `wf`), so `Duplex.total` applies, with the image's `memcpy`, `memset`, `keccak_f` and
  `slice_index_fail`, whose contracts hold from environment facts only: `keccak_f`'s tables in the static data
  (`KeccakFData`) and an 8-aligned stack limit. The generated need is `880`: the frame's `224` above `keccak_f`'s
  `656`.

  ## Main results

  * `duplex_image`
-/

import Rv64mcFaithful.ProofF.Transcript.Duplex
import Rv64mcFaithful.ProofF.Mem.Closure
import Rv64mcFaithful.ProofF.Runtime.Panics
import Rv64mc.GenF.Link.Verifier.Transcript

namespace Rv64mc.ProofF.Transcript.Duplex

open MachineChecked.RiscV.Lift
open Rv64mc.ProofF.Shared (DuplexC KeccakFData)

/-- **`Sponge::duplex` of the faithful image keeps its contract**, at every stack need from the generated `880`. -/
theorem duplex_image {env : EnvH} (hdata : KeccakFData env) (hsl : env.stackLimit.toNat % 8 = 0) {need : Nat}
    (hn : 880 ≤ need) : DuplexC env (liftProg GenF.fns) GenF.Idx.Verifier.Transcript.Sponge.Duplex need :=
  total GenF.Verifier.Transcript.Sponge.Duplex.tmpl_eq GenF.Verifier.Transcript.Sponge.Duplex.wf
    (Mem.Closure.memcpy_image env (le_refl 16)) (Mem.Memset.memset_image env 0)
    (Mem.Closure.keccakF_closed hdata hsl (le_refl 656)) (Runtime.Panics.sliceIndexFail_image env 0) (by omega)

end Rv64mc.ProofF.Transcript.Duplex

/-- info: 'Rv64mc.ProofF.Transcript.Duplex.duplex_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Transcript.Duplex.duplex_image
