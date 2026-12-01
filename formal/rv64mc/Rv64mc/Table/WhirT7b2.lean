/-
  Rv64mc.Table.WhirT7b2

  `verify_whir::<verify_stacked_opening::{closure#1}>` (function 74) total at the image (`liftProg Gen.fns`), next
  to `WhirT7b.lean`: its total theorem at its index, with the generated link, the stack `Gen.Needs` gives (its bound
  over each callee's by `decide`), and its thirty-one callees' total theorems. Left as hypotheses: environment facts
  (the carry-less multiplication table, `keccak_f`'s tables, the WHIR query tables `derive_config` reads, `merkle`'s
  and `sample_queries`' tables, `from_elem`'s and `Scaled::new`'s static words, the allocator's two facts).

  ## Main results

  * `verifyWhir`
-/

import Rv64mc.Proof.Whir.VerifyWhirT
import Rv64mc.Table.RuntimeT
import Rv64mc.Table.AllocT
import Rv64mc.Table.VecT2
import Rv64mc.Table.VecT6c
import Rv64mc.Table.CopyUseT
import Rv64mc.Table.FieldT
import Rv64mc.Table.FieldT2
import Rv64mc.Table.DigestT
import Rv64mc.Table.MultilinearT7d
import Rv64mc.Table.TranscriptT3
import Rv64mc.Table.TranscriptT4
import Rv64mc.Table.TranscriptT5b
import Rv64mc.Table.TranscriptT7b
import Rv64mc.Table.WhirT2
import Rv64mc.Table.WhirT5b
import Rv64mc.Table.WhirT6b
import Rv64mc.Table.WhirT6d
import Rv64mc.Table.WhirT6f
import Rv64mc.Table.WhirT7b
import Rv64mc.Gen.Link.Verifier.Whir

namespace Rv64mc.Table.WhirT7b2

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof Rv64mc.Proof.Whir

variable (env : Env)

/-- **`verify_whir::<verify_stacked_opening::{closure#1}>` at the image**, its safety contract. -/
theorem verifyWhir (hc : FieldT.ClmulTable env) (hk : HashT.KeccakTables env)
    (hq : DataRef.InData env (Verifier.Whir.WhirQueries.tables Verifier.Whir.WhirQueries.link))
    (hmt : DataRef.InData env (Transcript.MerkleT.tables Verifier.Transcript.Transcript.Merkle.link))
    (hst : DataRef.InData env (SampleQueriesT.tables Verifier.Whir.SampleQueries.link))
    (hfe : DataRef.InData env [(Alloc.Vec.SpecFromElem.OptionE.AsSpecFromElem.FromElemGlobal.link.d_c8_d6dfd6bc,
      Alloc.Vec.SpecFromElem.OptionE.AsSpecFromElem.FromElemGlobal.d_c8_d6dfd6bc_words)])
    (hdiv : DataRef.InData env [(Verifier.Field.Scaled.New.link.d_c8_a4f5b9af,
      Verifier.Field.Scaled.New.d_c8_a4f5b9af_words)])
    (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
    (hend : env.heapEnd = 0x78000000#64) :
    VerifyWhirT.specT env (liftProg fns) Idx.Verifier.Whir.VerifyWhirVerifyStackedOpeningClosure1
      Needs.Verifier.Whir.VerifyWhirVerifyStackedOpeningClosure1 :=
  VerifyWhirT.total env _ _ _ Verifier.Whir.VerifyWhirVerifyStackedOpeningClosure1.tmpl_eq
    Verifier.Whir.VerifyWhirVerifyStackedOpeningClosure1.wf (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (WhirT5b.deriveConfig env hq hnext hend) (RuntimeT.alloc env hnext hend) (RuntimeT.handleError env)
    (TranscriptT4.nextScalars env hk hnext hend) (TranscriptT3.grindCheck env hk) (RuntimeT.panicBoundsCheck env)
    (TranscriptT3.sample env hk) (FieldT.eMul env hc) (AllocT.growOneE env hnext hend)
    (WhirT6d.subspaceNew env hc hnext hend) (DigestT.digestFromHalves env) (TranscriptT4.readOod env hk hnext hend)
    (WhirT6b.sampleQueries env hk hst hnext hend) (FieldT2.powers env hnext hend hc)
    (TranscriptT5b.merkle env hk hmt hnext hend) (WhirT6b.subspaceAt env hc hnext hend)
    (WhirT6f.novelEval env hc hnext hend) (FieldT.baseMul env hc) (WhirT6b.extRow env hnext hend)
    (AllocT.reserveE env hnext hend) (WhirT2.foldRow env hc) (AllocT.growOneGluedClaim env hnext hend)
    (CopyUseT.memcpy env) (WhirT6f.lanesOf env hnext hend) (VecT2.fromElemOptionE env hnext hend hfe)
    (TranscriptT7b.sumcheck env hnext hend hk hc) (VecT6c.concatSliceE env hnext hend)
    (RuntimeT.sliceIndexFail env) (WhirT7b.evaluateBasis env hc hnext hend)
    (WhirT7b.gluedWeightEvaluate env hc hnext hend) (MultilinearT7d.multilinearEvalE env hc hdiv hnext hend)

end Rv64mc.Table.WhirT7b2

/-- info: 'Rv64mc.Table.WhirT7b2.verifyWhir' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.WhirT7b2.verifyWhir
