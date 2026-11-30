/-
  Rv64mc.Table.WhirP8P7

  `verify_whir::<verify_stacked_opening::{closure#1}>` (function 74) functionally, with no abort, at the image:

  * `deriveConfigDcW`: `derive_config`'s no-abort contract with its value and heap use at `e₀`
    (`BoolB2a.deriveConfigBFW` at `e₀.lowerHeap e₀.heapEnd = e₀`).
  * `verifyWhirF`: `VerifyWhirW.total` at `e₀`, each callee in its functional no-abort form built from its no-abort
    contract (the arguments `BoolB2a7.verifyWhirB` passes) and its functional or partial contract at the image.
  * `verifyWhirWF`: its windowed partial contract (`VerifyWhirW.ofB`), `StackedOpening.WhirPost` under `PreF`.
  * `verifyStackedOpeningF`, `verifyStackedOpeningWF`: `verify_stacked_opening` (function 66) likewise
    (`VerifyStackedOpeningW.fnB` over `verifyWhirF`), and its windowed partial contract.

  All are stated at `e₀`, not at every `e₀.lowerHeap h`: the callees' functional contracts are proved over
  `alloc`'s total contract, which reads `hend`, a fact of `e₀` only.

  Left as hypotheses: the environment facts (the allocator's `NEXT`, the carry-less multiplication table,
  `keccak_f`'s tables, the WHIR query tables, `merkle`'s and `sample_queries`' tables, `from_elem`'s and
  `Scaled::new`'s static words) and `e₀`'s heap end.

  ## Main results

  * `deriveConfigDcW`, `verifyWhirF`, `verifyWhirWF`, `verifyStackedOpeningF`, `verifyStackedOpeningWF`
-/

import Rv64mc.Proof.Whir.VerifyWhirW.Total
import Rv64mc.Proof.Whir.VerifyWhirW.RoundN
import Rv64mc.Proof.Whir.VerifyWhirW.RoundS
import Rv64mc.Proof.Whir.VerifyWhirW.After
import Rv64mc.Proof.Whir.VerifyWhirW.MidD
import Rv64mc.Proof.Whir.VerifyWhirW.MidG
import Rv64mc.Proof.Whir.VerifyWhirW.MidI
import Rv64mc.Proof.Whir.VerifyWhirW.MidO
import Rv64mc.Proof.Whir.VerifyWhirW.FinE
import Rv64mc.Proof.Whir.VerifyWhirW.FinK
import Rv64mc.Proof.Whir.VerifyWhirW.FinK2
import Rv64mc.Proof.Whir.VerifyWhirW.FinK3
import Rv64mc.Proof.Whir.VerifyWhirW.FinP
import Rv64mc.Proof.Whir.VerifyWhirW.FinP2
import Rv64mc.Proof.Whir.VerifyWhirW.Pay
import Rv64mc.Table.BoolB2a7
import Rv64mc.Table.TranscriptP8P2b
import Rv64mc.Table.TranscriptP8P2f
import Rv64mc.Table.TranscriptP8P2h
import Rv64mc.Table.TranscriptP8P3q
import Rv64mc.Table.TranscriptP8P3q2
import Rv64mc.Table.TranscriptP8P6e
import Rv64mc.Table.WhirP8P2g
import Rv64mc.Table.WhirP8P3b
import Rv64mc.Table.WhirP8P3c
import Rv64mc.Table.WhirP8P3d
import Rv64mc.Table.WhirP8P3e
import Rv64mc.Table.WhirP8P3f
import Rv64mc.Table.WhirP8P3g
import Rv64mc.Table.WhirP8P3h
import Rv64mc.Table.WhirP8P3q
import Rv64mc.Table.WhirP8P3q2
import Rv64mc.Table.RuntimeP8P3i
import Rv64mc.Table.RuntimeP8P3j
import Rv64mc.Table.MultilinearP8P3k
import Rv64mc.Table.MultilinearP8p4
import Rv64mc.Proof.Whir.VerifyStackedOpeningW

namespace Rv64mc.Table.WhirP8P7

open RiscvZkvm.Rv64 Lprog Lprog.RiscV
open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof Rv64mc.Proof.Whir

variable (e₀ : Env) (hc : FieldT.ClmulTable e₀) (hk : HashT.KeccakTables e₀)
  (hq : DataRef.InData e₀ (Verifier.Whir.WhirQueries.tables Verifier.Whir.WhirQueries.link))
  (hmt : DataRef.InData e₀ (Transcript.MerkleT.tables Verifier.Transcript.Transcript.Merkle.link))
  (hst : DataRef.InData e₀ (SampleQueriesT.tables Verifier.Whir.SampleQueries.link))
  (hfe : DataRef.InData e₀ [(Alloc.Vec.SpecFromElem.OptionE.AsSpecFromElem.FromElemGlobal.link.d_c8_d6dfd6bc,
    Alloc.Vec.SpecFromElem.OptionE.AsSpecFromElem.FromElemGlobal.d_c8_d6dfd6bc_words)])
  (hdiv : DataRef.InData e₀ [(Verifier.Field.Scaled.New.link.d_c8_a4f5b9af,
    Verifier.Field.Scaled.New.d_c8_a4f5b9af_words)])
  (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = e₀.nextAddr)
  (hend : e₀.heapEnd = 0x78000000#64)

include hq hnext hend in
/-- `derive_config` with no abort, its value and its heap use at `e₀`: `BoolB2a.deriveConfigBFW` at
    `e₀.lowerHeap e₀.heapEnd`. -/
theorem deriveConfigDcW :
    VerifyWhirB.DcW e₀ (liftProg fns) Idx.Verifier.Whir.DeriveConfig Needs.Verifier.Whir.DeriveConfig := by
  have h := BoolB2a.deriveConfigBFW e₀ e₀.heapEnd hq hnext hend
  rwa [Env.lowerHeap_self] at h

include hc hk hq hmt hst hfe hdiv hnext hend

/-- **`verify_whir::<verify_stacked_opening::{closure#1}>` functionally, with no abort** (function 74), at `e₀`. -/
theorem verifyWhirF :
    VerifyWhirW.FnB e₀ (liftProg fns) Idx.Verifier.Whir.VerifyWhirVerifyStackedOpeningClosure1
      Needs.Verifier.Whir.VerifyWhirVerifyStackedOpeningClosure1 :=
  VerifyWhirW.total e₀ _ _ _ Verifier.Whir.VerifyWhirVerifyStackedOpeningClosure1.tmpl_eq
    Verifier.Whir.VerifyWhirVerifyStackedOpeningClosure1.wf (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (VerifyWhirW.dcF_ofE (deriveConfigDcW e₀ hq hnext hend) (WhirP8P3q.deriveConfigFE e₀ hq hnext hend))
    (BoolB1a.allocW _ hnext) (RuntimeT.handleError _)
    (VerifyWhirW.nsF_of (BoolB2b2.nextScalarsWE _ hk hnext) (TranscriptP8P2h.nextScalars e₀ hk hnext hend)
      (VerifyWhirW.nsPay_of (TranscriptP8P6e.nextScalarsE e₀ hk hnext hend)))
    (VerifyWhirW.gcF_of (BoolB1c.grindCheckW _ hk) (TranscriptP8P2b.grindCheck e₀ hk))
    (RuntimeT.panicBoundsCheck _) (BoolB1c.sampleW _ hk) (TranscriptP8P2b.sample e₀ hk)
    (BoolB1c4.eMulW _ hc) (BoolB1a2.growOneEW _ hnext)
    (VerifyWhirW.snF_ofT (BoolB2a.subspaceNewW _ hc hnext) (WhirP8P3f.subspaceNewF e₀ hc hnext hend))
    (BoolB2a7.digestFromHalvesW _)
    (VerifyWhirW.roF_of (BoolB2a5.readOodW _ hnext hk) (WhirP8P2g.readOod e₀ hk hnext hend)
      (VerifyWhirW.roPay_of (WhirP8P3q2.readOodE e₀ hk hnext hend)))
    (VerifyWhirW.sqFE_of (BoolB2a.sampleQueriesW _ hk hst hnext) (WhirP8P3q.sampleQueriesE e₀ hk hst hnext hend))
    (BoolB1b3.powersW _ hnext hc)
    (VerifyWhirW.mkF_of (BoolB2a7.merkleRowsW _ hnext hk hmt) (TranscriptP8P2f.merkleAlN e₀ hk hmt hnext hend)
      (VerifyWhirW.mkPay_of (TranscriptP8P3q.merkleAlNE e₀ hk hmt hnext hend)))
    (VerifyWhirW.atF_of (BoolB2a.subspaceAtW _ hc hnext) (WhirP8P3c.subspaceAtF e₀ hnext hend hc))
    (VerifyWhirW.neF_of (BoolB2a.novelEvalW _ hc hnext) (WhirP8P3e.novelEvalF e₀ hc hnext hend))
    (BoolB1a.baseMulW _ hc)
    (VerifyWhirW.erF_of (BoolB2a.extRowW _ hnext) (WhirP8P3d.extRowF e₀ hnext hend))
    (BoolB1a.reserveEW _ hnext)
    (VerifyWhirW.frF_of (BoolB0.foldRowW _ hc) (WhirP8P3b.foldRowF e₀ hc))
    (BoolB1a2.growOneGluedClaimW _ hnext) (BoolB1a.memcpyN _)
    (VerifyWhirW.feLoF_of (BoolB2a4.lanesOfW _ hnext) (WhirP8P3h.lanesOfF e₀ hnext hend))
    (VerifyWhirW.fkFeF_of (BoolB1a3.fromElemOptionEW _ hnext hfe) (RuntimeP8P3j.fromElemOptionEW e₀ hnext hend hfe))
    (VerifyWhirW.fkScF_ofE (BoolB1c4.sumcheckW _ hk hnext hc) (TranscriptP8P3q2.sumcheckFE e₀ hk hc hnext hend))
    (VerifyWhirW.fkCcF_of (BoolB1b3.concatSliceEW _ hnext) (RuntimeP8P3i.concatSliceW e₀ hnext hend))
    (RuntimeT.sliceIndexFail _)
    (VerifyWhirW.fkEbF_of (BoolB2a4.evaluateBasisW _ hnext hc) (WhirP8P3g.evaluateBasisW e₀ hc hnext hend))
    (VerifyWhirW.gwF_of (BoolB2a3.gluedWeightEvaluateW _ hc hnext)
      (WhirP8P3g.gluedWeightEvaluateF e₀ hc hnext hend))
    (VerifyWhirW.meF_of (BoolB1bI.multilinearEvalEW _ hnext hdiv hc)
      (MultilinearP8P3k.multilinearEvalEF e₀ hdiv hnext hend hc))

/-- **`verify_whir`'s windowed partial contract** at `e₀`: `StackedOpening.WhirPost` under `PreF`. -/
theorem verifyWhirWF :
    VerifyWhirW.specW e₀ (liftProg fns) Idx.Verifier.Whir.VerifyWhirVerifyStackedOpeningClosure1
      Needs.Verifier.Whir.VerifyWhirVerifyStackedOpeningClosure1 :=
  VerifyWhirW.ofB (verifyWhirF e₀ hc hk hq hmt hst hfe hdiv hnext hend)

/-- **`verify_stacked_opening` functionally, with no abort** (function 66), at `e₀`, over `verifyWhirF`. -/
theorem verifyStackedOpeningF :
    VerifyStackedOpeningW.FnB e₀ (liftProg fns) Idx.Verifier.VerifyStackedOpening
      Needs.Verifier.VerifyStackedOpening :=
  VerifyStackedOpeningW.fnB e₀ _ _ _ Verifier.VerifyStackedOpening.tmpl_eq Verifier.VerifyStackedOpening.wf
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (BoolB1a.allocW _ hnext) (BoolB1a.reserveEW _ hnext) (RuntimeT.handleError _) (BoolB1c.sampleW _ hk)
    (TranscriptP8P2b.sample e₀ hk) (BoolB1b3.powersW _ hnext hc) (BoolB1b.dotSliceW _ hc)
    (MultilinearP8p4.dotOwn e₀ (hc.words (List.mem_singleton_self _)))
    (verifyWhirF e₀ hc hk hq hmt hst hfe hdiv hnext hend)

/-- **`verify_stacked_opening`'s windowed partial contract** at `e₀`: `StackedOpening.Post` under its `PreF`. -/
theorem verifyStackedOpeningWF :
    VerifyStackedOpeningW.specW e₀ (liftProg fns) Idx.Verifier.VerifyStackedOpening
      Needs.Verifier.VerifyStackedOpening :=
  VerifyStackedOpeningW.ofB (verifyStackedOpeningF e₀ hc hk hq hmt hst hfe hdiv hnext hend)

end Rv64mc.Table.WhirP8P7

/-- info: 'Rv64mc.Table.WhirP8P7.deriveConfigDcW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.WhirP8P7.deriveConfigDcW

/-- info: 'Rv64mc.Table.WhirP8P7.verifyWhirF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.WhirP8P7.verifyWhirF

/-- info: 'Rv64mc.Table.WhirP8P7.verifyWhirWF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.WhirP8P7.verifyWhirWF

/-- info: 'Rv64mc.Table.WhirP8P7.verifyStackedOpeningF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.WhirP8P7.verifyStackedOpeningF

/-- info: 'Rv64mc.Table.WhirP8P7.verifyStackedOpeningWF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.WhirP8P7.verifyStackedOpeningWF
