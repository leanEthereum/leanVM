/-
  Rv64mc.Proof.Transcript.SumcheckImage

  `Transcript::sumcheck`'s contract at the faithful image: its function in `liftProg Gen.fns` is the template at the
  image's link (`tmpl_eq`, `wf`), so `Sumcheck.total` applies, with every callee at the image: the allocator's
  (`AllocateFirstFit.total_image`, `Deallocate.total_image`), `halt` and `panic_fmt`, `grind_check`, `duplex` and
  `next_scalars` (from `keccak_f`'s tables in the static data and an 8-aligned stack limit), `poly_eval` and `clmul`
  (from `clmul`'s class mask in the static data), `concat`. The generated need is `1376`: the frame's `0x150` above
  `next_scalars`' `1040`.

  ## Main results

  * `total_image`
-/

import Rv64mc.Proof.Transcript.Sumcheck
import Rv64mc.Proof.Transcript.NextScalarsImage
import Rv64mc.Proof.Transcript.GrindCheckImage
import Rv64mc.Proof.Multilinear.PolyEval
import Rv64mc.Proof.Field.Clmul
import Rv64mc.Proof.Runtime.ConcatVec.ConcatVecImage
import Rv64mc.Proof.Alloc.AllocateFirstFitImage
import Rv64mc.Proof.Alloc.DeallocateImage

namespace Rv64mc.Proof.Transcript.Sumcheck

open MachineChecked.RiscV.Lift
open Rv64mc.Proof.Shared (SumcheckC KeccakFData)

/-- **`Transcript::sumcheck` of the faithful image keeps its contract**, on the image's allocator, from `keccak_f`'s
tables and `clmul`'s class mask in the static data and an 8-aligned stack limit, at every stack need from the
generated `1376`. -/
theorem total_image {env : EnvH} (hae : env.alloc = AllocEnv.image) (hdata : KeccakFData env)
    (hsl : env.stackLimit.toNat % 8 = 0) (hd : (0xa0000348#64, 0x8888888888888888#64) ∈ env.data) {need : Nat}
    (hn : Gen.Needs.Verifier.Transcript.Sumcheck ≤ need) :
    SumcheckC env (liftProg Gen.fns) Gen.Idx.Verifier.Transcript.Sumcheck need := by
  have hn' := hn
  unfold Gen.Needs.Verifier.Transcript.Sumcheck at hn'
  exact total Gen.Verifier.Transcript.Sumcheck.tmpl_eq Gen.Verifier.Transcript.Sumcheck.wf rfl hae hn
    (Alloc.AllocateFirstFit.total_image env) (Alloc.Halt.halt_image env)
    (Alloc.Deallocate.total_image env (need := 80) le_rfl) (by omega)
    (GrindCheck.grindCheck_image hdata hsl (need := 928) le_rfl) (by omega)
    (Duplex.duplex_image hdata hsl (need := 880) le_rfl) (by omega)
    (Multilinear.PolyEval.total_image env hd (need := 272) le_rfl) (by omega)
    (Alloc.Halt.panic_fmt_image env 0) (by omega)
    (NextScalars.total_image hae hdata hsl (need := 1040) (by decide)) (by omega)
    (Field.Clmul.total_image env hd (need := 160) le_rfl) (by omega)
    (Runtime.ConcatVec.total_image env hae (need := 320) (by decide)) (by omega)

end Rv64mc.Proof.Transcript.Sumcheck

/-- info: 'Rv64mc.Proof.Transcript.Sumcheck.total_image' depends on axioms: [propext, Classical.choice,
  Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.Proof.Transcript.Sumcheck.total_image
