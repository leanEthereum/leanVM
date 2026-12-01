/-
  Rv64mc.Table.WhirP8P3q

  WHIR functions' contracts with the error's payload at the image (`liftProg Gen.fns`): `derive_config` (function 75,
  `Proof/Whir/DeriveConfigPE`: total `FnE` and windowed partial `specWE`) over the same callees as
  `Table/WhirP8P3d.deriveConfigF`, and `sample_queries` (function 77, `Proof/Whir/SampleQueriesPE.specE`) over the
  same callees as `Table/WhirP8P2g.sampleQueriesN`. Left as hypotheses: the environment's facts the callees take
  (`WHIR_QUERIES`' tables and `log2_strict`'s in the static data, `keccak_f`'s constant tables, the allocator's two
  facts).

  ## Main results

  * `deriveConfigFE`, `deriveConfigWE`, `sampleQueriesE`
-/

import Rv64mc.Table.WhirP8P3d
import Rv64mc.Table.WhirP8P2g
import Rv64mc.Proof.Whir.DeriveConfigPE
import Rv64mc.Proof.Whir.SampleQueriesPE

namespace Rv64mc.Table.WhirP8P3q

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Whir

variable (env : Env)

/-- `derive_config` (function 75) computes `Model.deriveConfigRust`, with the error's payload. -/
theorem deriveConfigFE (hdata : DataRef.InData env (Verifier.Whir.WhirQueries.tables Verifier.Whir.WhirQueries.link))
    (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
    (hend : env.heapEnd = 0x78000000#64) :
    DeriveConfigPE.FnE env (liftProg fns) Idx.Verifier.Whir.DeriveConfig Needs.Verifier.Whir.DeriveConfig :=
  DeriveConfigPE.totalE env _ _ _ Verifier.Whir.DeriveConfig.tmpl_eq Verifier.Whir.DeriveConfig.wf
    (needQ := Needs.Verifier.Whir.WhirQueries) (needA := Needs.VerifierRv64.Bump.AsGlobalAlloc.Alloc)
    (needG := Needs.Alloc.RawVec.RawVecUsize.GrowOne) (needP := Needs.Core.Panicking.PanicNounwindFmt)
    (by decide) (by decide) (by decide) (by decide) (WhirT.whirQueries env hdata) (RuntimeT.alloc env hnext hend)
    (AllocT.growOneUsize env hnext hend) (RuntimeT.panicNounwindFmt env)

/-- **Its windowed partial contract with the error's payload.** -/
theorem deriveConfigWE (hdata : DataRef.InData env (Verifier.Whir.WhirQueries.tables Verifier.Whir.WhirQueries.link))
    (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
    (hend : env.heapEnd = 0x78000000#64) :
    DeriveConfigPE.specWE env (liftProg fns) Idx.Verifier.Whir.DeriveConfig Needs.Verifier.Whir.DeriveConfig :=
  DeriveConfigPE.ofE (deriveConfigFE env hdata hnext hend)

/-- **`sample_queries` at the image with the error's payload** (function 77), its block length not zero. -/
theorem sampleQueriesE (hd : HashT.KeccakTables env)
    (hdat : DataRef.InData env (Proof.Whir.SampleQueriesT.tables Verifier.Whir.SampleQueries.link))
    (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
    (hend : env.heapEnd = 0x78000000#64) :
    SampleQueriesPE.specE env (liftProg fns) Idx.Verifier.Whir.SampleQueries Needs.Verifier.Whir.SampleQueries :=
  SampleQueriesPE.okE Verifier.Whir.SampleQueries.tmpl_eq Verifier.Whir.SampleQueries.wf
    (hdat.words (List.mem_cons_self ..)) (hdat.words (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    (by decide) (by decide)
    (needH := Needs.Alloc.RawVec.HandleError) (needA := Needs.VerifierRv64.Bump.AsGlobalAlloc.Alloc)
    (needS := Needs.Verifier.Transcript.Sponge.Sample) (by decide) (by decide) (by decide)
    (Runtime.handleError env) (Runtime.alloc env hnext hend) (TranscriptP8P2b.sample env hd)

end Rv64mc.Table.WhirP8P3q

/-- info: 'Rv64mc.Table.WhirP8P3q.deriveConfigFE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.WhirP8P3q.deriveConfigFE

/-- info: 'Rv64mc.Table.WhirP8P3q.deriveConfigWE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.WhirP8P3q.deriveConfigWE

/-- info: 'Rv64mc.Table.WhirP8P3q.sampleQueriesE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.WhirP8P3q.sampleQueriesE
