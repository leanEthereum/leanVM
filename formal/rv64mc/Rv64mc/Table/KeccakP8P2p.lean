/-
  Rv64mc.Table.KeccakP8P2p

  Wave 8's track P2p at the image (`liftProg Gen.fns`): `keccak::verify_keccak` (function 60) computes
  `Model.verifyKeccakRust` (`verifyKeccakF`, `VerifyKeccakW.FnT`, under `VerifyKeccak.Pre`: `instance` and `output`
  allocated, the result and the transcript in the caller's frame, `depth ≤ 12`), two-sided, and its windowed partial
  contract (`verifyKeccakW`), over its callees' functional `Table` theorems. The static `&[None; 4]` of its inputs'
  `sumcheck` is `KeccakP8P2o.noneKeccak`'s, its words a data hypothesis. Open hypotheses: `keccak_f`'s constant
  tables, the carry-less multiplication table, the static data's tables named below, the allocator's two facts.

  ## Main results

  * `verifyKeccakF`, `verifyKeccakW`
-/

import Rv64mc.Table.KeccakP8P2o
import Rv64mc.Table.KeccakT7d3
import Rv64mc.Table.RuntimeP8P3i
import Rv64mc.Table.MultilinearP8P3k
import Rv64mc.Proof.Keccak.VerifyKeccakW

namespace Rv64mc.Table.KeccakP8P2p

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof Rv64mc.Proof.Keccak Rv64mc.Proof.Transcript
open Rv64mc.Proof.Field

variable (env : Env) (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
  (hend : env.heapEnd = 0x78000000#64)
  (hz11 : DataRef.InData env [(Verifier.Keccak.VerifyLayer.link.d_c264_44b8aa4d,
    Verifier.Keccak.VerifyLayer.d_c264_44b8aa4d_words)])
  (hz4 : DataRef.InData env [(Verifier.Keccak.VerifyKeccak.link.d_c96_2ea9ab91,
    Verifier.Keccak.VerifyKeccak.d_c96_2ea9ab91_words)])
  (hk : HashT.KeccakTables env) (hc : FieldT.ClmulTable env)
  (hpr : ESumProjectT.Tab env Verifier.Field.E.SumMapFilterRangeUsizeVeHf05a01b5.link)
  (hdiv : DataRef.InData env [(Verifier.Field.Scaled.New.link.d_c8_a4f5b9af,
    Verifier.Field.Scaled.New.d_c8_a4f5b9af_words)])
  (hemb : DataRef.InData env [(Verifier.Keccak.InstanceWeights.link.d_c64_a72ced70,
    Verifier.Keccak.InstanceWeights.d_c64_a72ced70_words)])
  (hfo : DataRef.InData env
    [(Alloc.Vec.SpecFromIterNested.VecOptionE.AsSpecFromIterNestedOptiH0c7a0891.FromIter.link.d_c8_131d94e1,
      Alloc.Vec.SpecFromIterNested.VecOptionE.AsSpecFromIterNestedOptiH0c7a0891.FromIter.d_c8_131d94e1_words)])
  (hlc : DataRef.InData env [(Core.Array.TryFromFnNeverShortCircuHc949fc7d.link.d_c8_e5d50e4a,
    Core.Array.TryFromFnNeverShortCircuHc949fc7d.d_c8_e5d50e4a_words)])
  (hpi : DataRef.InData env [(Verifier.Keccak.LinearTransposeE.link.d_c200_f4afdee4,
    Verifier.Keccak.LinearTransposeE.d_c200_f4afdee4_words)])
  (hrhoD : DataRef.InData env [(Verifier.Keccak.LinearTransposeE.link.d_c100_179d68cc,
    Verifier.Keccak.LinearTransposeE.d_c100_179d68cc_words)])
  (hrho : LinearTranspose.RhoAt env Verifier.Keccak.LinearTransposeE.link.d_c100_179d68cc)
  (hmagic : DataRef.InData env [(Verifier.Keccak.LinearTransposeE.link.d_c8_e5d50e4a,
    Verifier.Keccak.LinearTransposeE.d_c8_e5d50e4a_words)])
  (hfe : DataRef.InData env [(Alloc.Vec.SpecFromElem.OptionE.AsSpecFromElem.FromElemGlobal.link.d_c8_d6dfd6bc,
    Alloc.Vec.SpecFromElem.OptionE.AsSpecFromElem.FromElemGlobal.d_c8_d6dfd6bc_words)])
include hnext hend hz11 hz4 hk hc hpr hdiv hemb hfo hlc hpi hrhoD hrho hmagic hfe

/-- **`keccak::verify_keccak` at the image** (function 60): the mirror's `verify_keccak`. -/
theorem verifyKeccakF :
    VerifyKeccakW.FnT env (liftProg fns) Idx.Verifier.Keccak.VerifyKeccak Needs.Verifier.Keccak.VerifyKeccak :=
  VerifyKeccakW.total env _ _ _ Verifier.Keccak.VerifyKeccak.tmpl_eq Verifier.Keccak.VerifyKeccak.wf
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
    (TranscriptT.grindingBits env)
    (SumcheckRoundPolyW.gcF_of (TranscriptT3.grindCheck env hk) (TranscriptP8P2b.grindCheck env hk))
    (TranscriptT3.samples env hk hnext hend) (TranscriptP8P2b.samples env hk hnext hend)
    (RuntimeP8P3i.concatSliceF env hnext hend) (MultilinearP8P2l.eqKernelF env hc hdiv hnext hend)
    (RuntimeT.alloc env hnext hend) (RuntimeT.handleError env) (AllocT.reserveE env hnext hend)
    (FieldT.baseMul env hc) (RuntimeT.panicBoundsCheck env) (DotT2.dotOwn env hc)
    (FieldT.eMul env hc) (RuntimeT.sliceIndexFail env) (TranscriptT3.nextScalar env hk)
    (TranscriptP8P2b.nextScalar env hk)
    (KeccakP8P2n.verifyLayerF env hnext hend hz11 hk hc hpr hdiv hemb hfo hlc hpi hrhoD hrho hmagic)
    (KeccakP8P2o.openF env hnext hend hk hc hdiv hfe) (TranscriptP8P3m.sumcheckF env hk hc hnext hend)
    (CopyUseT.memcpy env) (TranscriptT4.nextScalars env hk hnext hend) (TranscriptP8P2h.nextScalars env hk hnext hend)
    (MultilinearP8P3k.multilinearEvalEF env hdiv hnext hend hc)
    (by
      rw [show Verifier.Keccak.VerifyKeccak.link.d_c96_2ea9ab91.hi +
        Verifier.Keccak.VerifyKeccak.link.d_c96_2ea9ab91.lo = Verifier.Keccak.VerifyKeccak.link.d_c96_2ea9ab91.addr
        by decide]
      exact TranscriptT7b.eqFactorsStatic.2.1)
    (KeccakP8P2o.noneKeccak env hnext hend hz4)

/-- `keccak::verify_keccak`'s windowed partial contract at the image. -/
theorem verifyKeccakW :
    VerifyKeccakW.specW env (liftProg fns) Idx.Verifier.Keccak.VerifyKeccak Needs.Verifier.Keccak.VerifyKeccak :=
  VerifyKeccakW.ofT
    (verifyKeccakF env hnext hend hz11 hz4 hk hc hpr hdiv hemb hfo hlc hpi hrhoD hrho hmagic hfe)

end Rv64mc.Table.KeccakP8P2p

/-- info: 'Rv64mc.Table.KeccakP8P2p.verifyKeccakF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.KeccakP8P2p.verifyKeccakF

/-- info: 'Rv64mc.Table.KeccakP8P2p.verifyKeccakW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.KeccakP8P2p.verifyKeccakW
