/-
  Rv64mc.Proof.Whir.SampleQueriesImage

  **`sample_queries` at the faithful image**: its function in `liftProg fns` is the template at the image's link
  (`tmpl_eq`, `wf`), whose `ALLOCATOR` is at `0xa0002008` and whose de Bruijn multiplier and table are at
  `0xa00003d0` and `0xa0000643`; `total` applies with `allocate_first_fit`'s, `halt`'s and `capacity_overflow`'s
  proved contracts at the image. The hypotheses: the image's allocator, the multiplier's word and the table's nine
  words in the static data, and `Sponge::duplex`'s contract (`Shared.DuplexC`, at its generated need).

  ## Main results

  * `total_image`
-/

import Rv64mc.Proof.Whir.SampleQueries
import Rv64mc.Proof.Alloc.AllocateFirstFitImage
import Rv64mc.Proof.Alloc.Halt
import Rv64mc.Gen.Link.Verifier.Whir
import Rv64mc.Gen.Needs

namespace Rv64mc.Proof.Whir.SampleQueries

open MachineChecked.RiscV.Lift

/-- **`sample_queries` of the faithful image meets `SampleQueriesC`**, on the image's allocator with the de Bruijn
multiplier and table in the static data, from `Sponge::duplex`'s contract, at every stack of at least its generated
need. -/
theorem total_image {env : EnvH} (hae : env.alloc = AllocEnv.image)
    (hmul : (0xa00003d0#64, 0x0218a392cd3d5dbf#64) ∈ env.data)
    (htab : ∀ k (h : k < 9), (0xa0000640#64 + BitVec.ofNat 64 (8 * k), tabW[k]) ∈ env.data)
    (hdup : Shared.DuplexC env (liftProg Gen.fns) Gen.Idx.Verifier.Transcript.Sponge.Duplex
      Gen.Needs.Verifier.Transcript.Sponge.Duplex)
    {need : Nat} (hneed : Gen.Needs.Verifier.Whir.SampleQueries ≤ need) :
    SampleQueriesC env (liftProg Gen.fns) Gen.Idx.Verifier.Whir.SampleQueries need :=
  total Gen.Verifier.Whir.SampleQueries.tmpl_eq Gen.Verifier.Whir.SampleQueries.wf hae rfl rfl rfl hmul htab
    (Alloc.AllocateFirstFit.total_image env) (Alloc.Halt.halt_image env) (Alloc.Halt.capacity_overflow_image env 0)
    hdup (by simp only [Gen.Needs.Verifier.Whir.SampleQueries] at hneed; exact hneed)

end Rv64mc.Proof.Whir.SampleQueries

/--
info: 'Rv64mc.Proof.Whir.SampleQueries.total_image' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Rv64mc.Proof.Whir.SampleQueries.total_image
