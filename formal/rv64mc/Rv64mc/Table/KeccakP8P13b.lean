/-
  Rv64mc.Table.KeccakP8P13b

  Wave 8's track P13b at the image (`liftProg Gen.fns`): `keccak::verify_keccak` (function 60) computes
  `Model.verifyKeccakRust`, two-sided, and returns its openings in fresh buffers (`verifyKeccakFr`,
  `VerifyKeccakFr.FnFr`: `KeccakP8P2p.verifyKeccakF`'s contract with `FreshPost`: where the run returns openings, the
  inputs' point, the slices and the committed outputs' point each of no capacity or allocated between the entry's and
  the return's `NEXT`), over the same callees' `Table` theorems as `verifyKeccakF`. Open hypotheses: those of
  `KeccakP8P2p.verifyKeccakF`, environment and static data facts.

  ## Main results

  * `verifyKeccakFr`
-/

import Rv64mc.Table.KeccakP8P2p
import Rv64mc.Proof.Keccak.VerifyKeccakFr

namespace Rv64mc.Table.KeccakP8P13b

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

/-- **`keccak::verify_keccak` at the image with its openings fresh** (function 60). -/
theorem verifyKeccakFr :
    VerifyKeccakFr.FnFr env (liftProg fns) Idx.Verifier.Keccak.VerifyKeccak Needs.Verifier.Keccak.VerifyKeccak :=
  VerifyKeccakFr.totalFr env _ _ _ Verifier.Keccak.VerifyKeccak.tmpl_eq Verifier.Keccak.VerifyKeccak.wf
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

end Rv64mc.Table.KeccakP8P13b

/-- info: 'Rv64mc.Table.KeccakP8P13b.verifyKeccakFr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.KeccakP8P13b.verifyKeccakFr
