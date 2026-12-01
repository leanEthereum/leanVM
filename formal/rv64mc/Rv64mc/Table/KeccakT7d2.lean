/-
  Rv64mc.Table.KeccakT7d2

  The Keccak verifier's total contracts of wave 7, track T4, batch 2, at the image (`liftProg Gen.fns`):
  `keccak::verify_layer`'s total theorem at its index, with the generated link, the stack `Gen.Needs` gives (its
  bound over each callee's by `decide`), and its callees' total theorems. The static `eq_factors` of its second
  `sumcheck` is `TranscriptT7b.eqFactorsStatic`'s. Left as hypotheses: environment facts only (`DataRef.InData` and its
  callees'); the round constants `verify_layer` reads at its own link are `keccak tables`' first table (`hrc`).

  ## Main results

  * `verifyLayer`, `keccakOpen`
-/

import Rv64mc.Table.RuntimeT
import Rv64mc.Table.FieldT
import Rv64mc.Table.SumT
import Rv64mc.Table.SumT6f
import Rv64mc.Table.SumT7d
import Rv64mc.Table.TranscriptT
import Rv64mc.Table.TranscriptT3
import Rv64mc.Table.TranscriptT4
import Rv64mc.Table.TranscriptT7b
import Rv64mc.Table.MultilinearT6e
import Rv64mc.Table.MultilinearT7c
import Rv64mc.Table.KeccakT
import Rv64mc.Table.KeccakT6d
import Rv64mc.Table.VecT2
import Rv64mc.Table.BuildT
import Rv64mc.Proof.Keccak.VerifyLayerT
import Rv64mc.Proof.Keccak.OpenT
import Rv64mc.Table.CopyUseT
import Rv64mc.Gen.Link.Verifier.Keccak

namespace Rv64mc.Table.KeccakT7d2

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof Rv64mc.Proof.Keccak

variable (env : Env) (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
  (hend : env.heapEnd = 0x78000000#64)
include hnext hend

/-- **`keccak::verify_layer` at the image** (function 138). -/
theorem verifyLayer (hd : FieldT.ClmulTable env) (hk : HashT.KeccakTables env)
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
      Verifier.Keccak.LinearTransposeE.d_c8_e5d50e4a_words)]) :
    VerifyLayerT.specT env (liftProg fns) Idx.Verifier.Keccak.VerifyLayer Needs.Verifier.Keccak.VerifyLayer :=
  have hrc : VerifyLayerT.RcTab env Verifier.Keccak.VerifyLayer.link := by
    intro t ht k hk'
    rw [List.mem_singleton] at ht
    subst ht
    have e1 : Verifier.Keccak.VerifyLayer.link.d_c192_f8e6964a.hi + Verifier.Keccak.VerifyLayer.link.d_c192_f8e6964a.lo
        = Verifier.Hash.KeccakF.link.d_c192_f8e6964a.hi + Verifier.Hash.KeccakF.link.d_c192_f8e6964a.lo := by decide
    have e2 : Verifier.Keccak.VerifyLayer.d_c192_f8e6964a_words = Verifier.Hash.KeccakF.d_c192_f8e6964a_words := by
      decide
    simp only [e1, e2] at hk' ⊢
    exact hk _ List.mem_cons_self k hk'
  VerifyLayerT.total env _ _ _ Verifier.Keccak.VerifyLayer.tmpl_eq Verifier.Keccak.VerifyLayer.wf
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)
    (TranscriptT4.nextScalars env hk hnext hend) (SumT7d.eSumRange env hd hpr)
    (MultilinearT7c.eqKernel env hd hdiv hnext hend) (RuntimeT.sliceIndexFail env) (RuntimeT.panicBoundsCheck env)
    (SumT.eSumRcBits env) (FieldT.eMul env hd) (TranscriptT7b.eSumCopiedSafe env) (TranscriptT.grindingBits env)
    (TranscriptT3.grindCheck env hk) (TranscriptT3.sample env hk) (KeccakT6d.instanceWeights env hd hemb hnext hend)
    (MultilinearT6e.polyEvalOwn env hd) (VecT2.fromIterOptionE env hnext hend hfo)
    (TranscriptT7b.sumcheck env hnext hend hk hd) (SumT6f.eSumLane env hd) (BuildT.tryFromFnLanes env hd hlc)
    (BuildT.fromIterE env hnext hend hd) (KeccakT.linearTranspose env hnext hend hpi hrhoD hrho hmagic) hrc
    (by
      rw [show Verifier.Keccak.VerifyLayer.link.d_c264_44b8aa4d.hi +
        Verifier.Keccak.VerifyLayer.link.d_c264_44b8aa4d.lo = Verifier.Keccak.VerifyLayer.link.d_c264_44b8aa4d.addr
        by decide]
      exact TranscriptT7b.eqFactorsStatic.2.2)

/-- **`keccak::open` at the image** (function 139). -/
theorem keccakOpen (hd : FieldT.ClmulTable env) (hk : HashT.KeccakTables env)
    (hdiv : DataRef.InData env [(Verifier.Field.Scaled.New.link.d_c8_a4f5b9af,
      Verifier.Field.Scaled.New.d_c8_a4f5b9af_words)])
    (hfe : DataRef.InData env [(Alloc.Vec.SpecFromElem.OptionE.AsSpecFromElem.FromElemGlobal.link.d_c8_d6dfd6bc,
      Alloc.Vec.SpecFromElem.OptionE.AsSpecFromElem.FromElemGlobal.d_c8_d6dfd6bc_words)]) :
    OpenT.specT env (liftProg fns) Idx.Verifier.Keccak.Open Needs.Verifier.Keccak.Open :=
  OpenT.total env _ _ _ Verifier.Keccak.Open.tmpl_eq Verifier.Keccak.Open.wf
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (VecT2.fromElemOptionE env hnext hend hfe) (TranscriptT7b.sumcheck env hnext hend hk hd)
    (RuntimeT.sliceIndexFail env) (MultilinearT7c.eqKernel env hd hdiv hnext hend) (RuntimeT.memset env)
    (RuntimeT.panicBoundsCheck env) (FieldT.eMul env hd) (CopyUseT.memcpy env)

end Rv64mc.Table.KeccakT7d2

/-- info: 'Rv64mc.Table.KeccakT7d2.verifyLayer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.KeccakT7d2.verifyLayer

/-- info: 'Rv64mc.Table.KeccakT7d2.keccakOpen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.KeccakT7d2.keccakOpen
