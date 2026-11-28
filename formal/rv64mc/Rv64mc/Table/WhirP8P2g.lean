/-
  Rv64mc.Table.WhirP8P2g

  The partial contracts of the WHIR family's transcript readers at the image (`liftProg Gen.fns`), over the sponge
  chain with `keccak_f` proved (`Table/TranscriptP8P2b`): `read_ood` (`Spec.Whir.Transcript.readOodSpec`, from
  `Proof/Whir/ReadOodP`) and `sample_queries` against its contract with a block length that is not zero
  (`Spec.Whir.Transcript.sampleQueriesSpecN`, from `Proof/Whir/SampleQueriesP`; the first contract
  `sampleQueriesSpec` is false at block length `0`, `Spec/Whir/SampleQueriesN`), both windows-free. Left as
  hypotheses: `keccak_f`'s constant tables (`HashT.KeccakTables`), the allocator's two facts (`hnext`, `hend`) and
  for `sample_queries` `log2_strict`'s two constant tables (`hdat`, as the total instance's), environment facts.

  ## Main results

  * `readOod`, `sampleQueriesN`
-/

import Rv64mc.Table.TranscriptP8P2b
import Rv64mc.Table.Runtime
import Rv64mc.Proof.Whir.ReadOodP
import Rv64mc.Proof.Whir.SampleQueriesP
import Rv64mc.Gen.Link.Verifier
import Rv64mc.Gen.Link.Verifier.Whir

namespace Rv64mc.Table.WhirP8P2g

open MachineChecked.RiscV.Lift Rv64mc.Gen

variable (env : Env) (hd : HashT.KeccakTables env)
include hd

/-- **`read_ood` at the image** (function 47). -/
theorem readOod (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
    (hend : env.heapEnd = 0x78000000#64) :
    Spec.Whir.Transcript.readOodSpec env (liftProg fns) Idx.Verifier.ReadOod Needs.Verifier.ReadOod :=
  Proof.Whir.ReadOodP.ok Verifier.ReadOod.tmpl_eq Verifier.ReadOod.wf (by decide) (by decide) (by decide)
    (TranscriptP8P2b.grindCheck env hd) (TranscriptP8P2b.samples env hd hnext hend) (TranscriptP8P2b.nextScalar env hd)

/-- **`sample_queries` at the image** (function 77), its block length not zero. -/
theorem sampleQueriesN
    (hdat : DataRef.InData env (Proof.Whir.SampleQueriesT.tables Verifier.Whir.SampleQueries.link))
    (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
    (hend : env.heapEnd = 0x78000000#64) :
    Spec.Whir.Transcript.sampleQueriesSpecN env (liftProg fns) Idx.Verifier.Whir.SampleQueries
      Needs.Verifier.Whir.SampleQueries :=
  Proof.Whir.SampleQueriesP.ok Verifier.Whir.SampleQueries.tmpl_eq Verifier.Whir.SampleQueries.wf
    (hdat.words (List.mem_cons_self ..)) (hdat.words (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    (by decide) (by decide)
    (needH := Needs.Alloc.RawVec.HandleError) (needA := Needs.VerifierRv64.Bump.AsGlobalAlloc.Alloc)
    (needS := Needs.Verifier.Transcript.Sponge.Sample) (by decide) (by decide) (by decide)
    (Runtime.handleError env) (Runtime.alloc env hnext hend) (TranscriptP8P2b.sample env hd)

end Rv64mc.Table.WhirP8P2g

/-- info: 'Rv64mc.Table.WhirP8P2g.readOod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.WhirP8P2g.readOod

/-- info: 'Rv64mc.Table.WhirP8P2g.sampleQueriesN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.WhirP8P2g.sampleQueriesN
