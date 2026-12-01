/-
  Rv64mc.Table.KeccakT7d3

  `verify_keccak`'s total contract at the image (`liftProg Gen.fns`): its total theorem at its index, with the
  generated link, the stack `Gen.Needs` gives (its bound over each callee's by `decide`), and its callees' total
  theorems; `dot`'s second contract on slices of unequal lengths is `DotNe.neT` at `dot`'s link. The static
  `eq_factors` of its inputs' `sumcheck` is `TranscriptT7b.eqFactorsStatic`'s. Left as hypotheses: environment facts
  only (its callees').

  ## Main results

  * `verifyKeccak`
-/

import Rv64mc.Table.KeccakT7d2
import Rv64mc.Table.VecT6c
import Rv64mc.Table.DotT2
import Rv64mc.Table.AllocT
import Rv64mc.Table.MultilinearT7d
import Rv64mc.Proof.Keccak.VerifyKeccakT.Total

namespace Rv64mc.Table.KeccakT7d3

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof Rv64mc.Proof.Keccak

variable (env : Env) (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
  (hend : env.heapEnd = 0x78000000#64)
include hnext hend

/-- **`verify_keccak` at the image** (function 60). -/
theorem verifyKeccak (hd : FieldT.ClmulTable env) (hk : HashT.KeccakTables env)
    (hpr : Field.ESumProjectT.Tab env Verifier.Field.E.SumMapFilterRangeUsizeVeHf05a01b5.link)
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
    (hrho : Keccak.LinearTranspose.RhoAt env Verifier.Keccak.LinearTransposeE.link.d_c100_179d68cc)
    (hmagic : DataRef.InData env [(Verifier.Keccak.LinearTransposeE.link.d_c8_e5d50e4a,
      Verifier.Keccak.LinearTransposeE.d_c8_e5d50e4a_words)])
    (hfe : DataRef.InData env [(Alloc.Vec.SpecFromElem.OptionE.AsSpecFromElem.FromElemGlobal.link.d_c8_d6dfd6bc,
      Alloc.Vec.SpecFromElem.OptionE.AsSpecFromElem.FromElemGlobal.d_c8_d6dfd6bc_words)]) :
    VerifyKeccakT.specT env (liftProg fns) Idx.Verifier.Keccak.VerifyKeccak Needs.Verifier.Keccak.VerifyKeccak :=
  VerifyKeccakT.total env _ _ _ Verifier.Keccak.VerifyKeccak.tmpl_eq Verifier.Keccak.VerifyKeccak.wf
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
    (TranscriptT.grindingBits env) (TranscriptT3.grindCheck env hk) (TranscriptT3.samples env hk hnext hend)
    (VecT6c.concatSliceE env hnext hend) (MultilinearT7c.eqKernel env hd hdiv hnext hend)
    (RuntimeT.alloc env hnext hend) (RuntimeT.handleError env) (AllocT.reserveE env hnext hend)
    (FieldT.baseMul env hd) (RuntimeT.panicBoundsCheck env) (DotT2.dotOwn env hd)
    (VerifyKeccakT.neT env _ _ _ Verifier.Multilinear.Dot.tmpl_eq Verifier.Multilinear.Dot.wf (by decide)
      (RuntimeT.assertFailedUsizeUsize env))
    (FieldT.eMul env hd) (RuntimeT.sliceIndexFail env) (TranscriptT3.nextScalar env hk)
    (KeccakT7d2.verifyLayer env hnext hend hd hk hpr hdiv hemb hfo hlc hpi hrhoD hrho hmagic)
    (KeccakT7d2.keccakOpen env hnext hend hd hk hdiv hfe) (TranscriptT7b.sumcheck env hnext hend hk hd)
    (CopyUseT.memcpy env) (TranscriptT4.nextScalars env hk hnext hend)
    (MultilinearT7d.multilinearEvalE env hd hdiv hnext hend)
    (by
      rw [show Verifier.Keccak.VerifyKeccak.link.d_c96_2ea9ab91.hi +
        Verifier.Keccak.VerifyKeccak.link.d_c96_2ea9ab91.lo = Verifier.Keccak.VerifyKeccak.link.d_c96_2ea9ab91.addr
        by decide]
      exact TranscriptT7b.eqFactorsStatic.2.1)

end Rv64mc.Table.KeccakT7d3

/-- info: 'Rv64mc.Table.KeccakT7d3.verifyKeccak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.KeccakT7d3.verifyKeccak
