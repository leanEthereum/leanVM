/-
  Rv64mc.Table.BusT7c4

  Wave 7, track T3's total contract of `verify_bus_balance` (48) at the image (`liftProg Gen.fns`): its total
  theorem `BusBalT.total'` (of the second contract `specTB`) at its index, with the generated link, the stack
  `Gen.Needs` gives (the bounds over the callees' by `decide`), and its callees' total theorems. The static
  `eq_factors` (step 288) by `TranscriptT7b.eqFactorsStatic`, side 2's static weights `[ONE]` by `decide`. Open:
  `env`, `keccak_f`'s tables (`HashT.KeccakTables`), `clmul_low`'s table (`FieldT.ClmulTable`), `Scaled::new`'s
  divisor, `spec_from_iter_nested`'s, `from_elem::<Form>`'s and `<Vec<Form> as Clone>::clone`'s data words in the
  static data, environment facts. Also `busFormsT_eq`: the bus forms `verify_bus_balance` returns are, by
  definition, what `table_sumcheck` takes. `verifyBusBalanceC`: the third contract `specTC` (`BusBalT.totalC'`), the
  same arguments.

  ## Main results

  * `verifyBusBalance`, `verifyBusBalanceC`, `busFormsT_eq`
-/

import Rv64mc.Table.BusT
import Rv64mc.Table.BusT2
import Rv64mc.Table.BusT6c
import Rv64mc.Table.BusT7c3
import Rv64mc.Table.TranscriptT3
import Rv64mc.Table.TranscriptT4
import Rv64mc.Table.TranscriptT7b
import Rv64mc.Table.RuntimeT
import Rv64mc.Table.BuildT
import Rv64mc.Table.VecT
import Rv64mc.Table.VecT6c
import Rv64mc.Table.AllocT
import Rv64mc.Table.MultilinearT6e
import Rv64mc.Table.MultilinearT7c
import Rv64mc.Table.DotT2
import Rv64mc.Table.FieldT
import Rv64mc.Table.BytecodeT7c
import Rv64mc.Table.LayoutT
import Rv64mc.Table.FormT6a
import Rv64mc.Table.FormT6e
import Rv64mc.Table.FormT7c
import Rv64mc.Table.LayoutT7c4f
import Rv64mc.Table.LayoutT7c4s
import Rv64mc.Proof.Bus.BusBalT.TotalC
import Rv64mc.Proof.Bus.TableSumcheckT.Base
import Rv64mc.Gen.Link.Verifier

namespace Rv64mc.Table.BusT7c4

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Bus

/-- The bus forms `verify_bus_balance` returns (`ResOk`) are `table_sumcheck`'s `BusFormsT`: a change to either
    fails here. -/
theorem busFormsT_eq : BusBalT.BusFormsT = TableSumcheckT.BusFormsT := rfl

variable (env : Env) (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
  (hend : env.heapEnd = 0x78000000#64)
include hnext hend

/-- `verify_bus_balance` (48), its second contract `specTB`. -/
theorem verifyBusBalance (hd : HashT.KeccakTables env) (hc : FieldT.ClmulTable env)
    (hdiv : DataRef.InData env [(Verifier.Field.Scaled.New.link.d_c8_a4f5b9af,
      Verifier.Field.Scaled.New.d_c8_a4f5b9af_words)])
    (hfd : DataRef.InData env
      [(Alloc.Vec.SpecFromIterNested.VecOptionE.AsSpecFromIterNestedOptiH0c7a0891.FromIter.link.d_c8_131d94e1,
        Alloc.Vec.SpecFromIterNested.VecOptionE.AsSpecFromIterNestedOptiH0c7a0891.FromIter.d_c8_131d94e1_words)])
    (hfe : DataRef.InData env
      [(Alloc.Vec.SpecFromElem.Form.AsSpecFromElem.FromElemGlobal.link.d_c8_51ab739d,
        Alloc.Vec.SpecFromElem.Form.AsSpecFromElem.FromElemGlobal.d_c8_51ab739d_words)])
    (hfv : DataRef.InData env
      [(Alloc.Vec.VecForm.AsClone.Clone.link.d_c8_d6dfd6bc, Alloc.Vec.VecForm.AsClone.Clone.d_c8_d6dfd6bc_words),
        (Alloc.Vec.VecForm.AsClone.Clone.link.d_c8_51ab739d, Alloc.Vec.VecForm.AsClone.Clone.d_c8_51ab739d_words)]) :
    BusBalT.specTB env (liftProg fns) Idx.Verifier.Bus.VerifyBusBalance Needs.Verifier.Bus.VerifyBusBalance :=
  BusBalT.total' env _ _ _ Verifier.Bus.VerifyBusBalance.tmpl_eq Verifier.Bus.VerifyBusBalance.wf
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)
    (BusT6c.busLayout env hnext hend) (BusT.busGrindingBits env) (TranscriptT3.grindCheck env hd)
    (TranscriptT3.samples env hd hnext hend) (TranscriptT3.sample env hd)
    (BusT7c3.verifyGkrGrandProducts env hnext hend hd hc hdiv hfd) (TranscriptT3.nextScalar env hd)
    (TranscriptT4.nextScalars env hd hnext hend) (RuntimeT.sliceIndexFail env) (BuildT.tryMapClaims env hnext hend)
    (VecT.claimsFrom env hnext hend) (VecT.columnClaim env hnext hend) (AllocT.growOneColumnClaim env hnext hend)
    (MultilinearT6e.indexMleOwn env hc) (TranscriptT7b.sumcheck env hnext hend hd hc)
    TranscriptT7b.eqFactorsStatic.1 (VecT6c.concatSliceE env hnext hend)
    (MultilinearT7c.eqKernel env hc hdiv hnext hend) (DotT2.dotOwn env hc) (FieldT.eMul env hc)
    (BytecodeT7c.bytecodeEvaluate env hc hdiv hnext hend) (LayoutT.gpow env hc) (BusT2.framework env hnext hend hc)
    (FormT6a.fromElemForm env hnext hend hfe) (LayoutT7c4f.fromElemVecFormFresh env hnext hend hfv) (by decide)
    (RuntimeT.alloc env hnext hend) (RuntimeT.handleError env) (AllocT.reserveE env hnext hend)
    (MultilinearT6e.eqAbove env hc hnext hend)
    (BusBalT.dotAny env _ _ Verifier.Multilinear.Dot.link Verifier.Multilinear.Dot.tmpl_eq
      Verifier.Multilinear.Dot.wf (need := Needs.Verifier.Multilinear.Dot) (by decide) (by decide)
      (FieldT.eMul env hc) (RuntimeT.assertFailedUsizeUsize env))
    (BusBalT.sumChainAny Verifier.Field.E.SumChainIntoIterEIntoIterE.tmpl_eq) (RuntimeT.panicBoundsCheck env)
    (AllocT.growOneE env hnext hend) (FormT6e.constantAl env hnext hend)
    (LayoutT7c4s.addScaledFresh env hnext hend hc) (MultilinearT6e.paddingWeightOwn env hc)
    (FormT7c.formEvaluate env hc)

/-- `verify_bus_balance` (48), its third contract `specTC` (the claims' buffer fresh, apart from the forms). -/
theorem verifyBusBalanceC (hd : HashT.KeccakTables env) (hc : FieldT.ClmulTable env)
    (hdiv : DataRef.InData env [(Verifier.Field.Scaled.New.link.d_c8_a4f5b9af,
      Verifier.Field.Scaled.New.d_c8_a4f5b9af_words)])
    (hfd : DataRef.InData env
      [(Alloc.Vec.SpecFromIterNested.VecOptionE.AsSpecFromIterNestedOptiH0c7a0891.FromIter.link.d_c8_131d94e1,
        Alloc.Vec.SpecFromIterNested.VecOptionE.AsSpecFromIterNestedOptiH0c7a0891.FromIter.d_c8_131d94e1_words)])
    (hfe : DataRef.InData env
      [(Alloc.Vec.SpecFromElem.Form.AsSpecFromElem.FromElemGlobal.link.d_c8_51ab739d,
        Alloc.Vec.SpecFromElem.Form.AsSpecFromElem.FromElemGlobal.d_c8_51ab739d_words)])
    (hfv : DataRef.InData env
      [(Alloc.Vec.VecForm.AsClone.Clone.link.d_c8_d6dfd6bc, Alloc.Vec.VecForm.AsClone.Clone.d_c8_d6dfd6bc_words),
        (Alloc.Vec.VecForm.AsClone.Clone.link.d_c8_51ab739d, Alloc.Vec.VecForm.AsClone.Clone.d_c8_51ab739d_words)]) :
    BusBalT.specTC env (liftProg fns) Idx.Verifier.Bus.VerifyBusBalance Needs.Verifier.Bus.VerifyBusBalance :=
  BusBalT.totalC' env _ _ _ Verifier.Bus.VerifyBusBalance.tmpl_eq Verifier.Bus.VerifyBusBalance.wf
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)
    (BusT6c.busLayout env hnext hend) (BusT.busGrindingBits env) (TranscriptT3.grindCheck env hd)
    (TranscriptT3.samples env hd hnext hend) (TranscriptT3.sample env hd)
    (BusT7c3.verifyGkrGrandProducts env hnext hend hd hc hdiv hfd) (TranscriptT3.nextScalar env hd)
    (TranscriptT4.nextScalars env hd hnext hend) (RuntimeT.sliceIndexFail env) (BuildT.tryMapClaims env hnext hend)
    (VecT.claimsFrom env hnext hend) (VecT.columnClaim env hnext hend) (AllocT.growOneColumnClaim env hnext hend)
    (MultilinearT6e.indexMleOwn env hc) (TranscriptT7b.sumcheck env hnext hend hd hc)
    TranscriptT7b.eqFactorsStatic.1 (VecT6c.concatSliceE env hnext hend)
    (MultilinearT7c.eqKernel env hc hdiv hnext hend) (DotT2.dotOwn env hc) (FieldT.eMul env hc)
    (BytecodeT7c.bytecodeEvaluate env hc hdiv hnext hend) (LayoutT.gpow env hc) (BusT2.framework env hnext hend hc)
    (FormT6a.fromElemForm env hnext hend hfe) (LayoutT7c4f.fromElemVecFormFresh env hnext hend hfv) (by decide)
    (RuntimeT.alloc env hnext hend) (RuntimeT.handleError env) (AllocT.reserveE env hnext hend)
    (MultilinearT6e.eqAbove env hc hnext hend)
    (BusBalT.dotAny env _ _ Verifier.Multilinear.Dot.link Verifier.Multilinear.Dot.tmpl_eq
      Verifier.Multilinear.Dot.wf (need := Needs.Verifier.Multilinear.Dot) (by decide) (by decide)
      (FieldT.eMul env hc) (RuntimeT.assertFailedUsizeUsize env))
    (BusBalT.sumChainAny Verifier.Field.E.SumChainIntoIterEIntoIterE.tmpl_eq) (RuntimeT.panicBoundsCheck env)
    (AllocT.growOneE env hnext hend) (FormT6e.constantAl env hnext hend)
    (LayoutT7c4s.addScaledFresh env hnext hend hc) (MultilinearT6e.paddingWeightOwn env hc)
    (FormT7c.formEvaluate env hc)

end Rv64mc.Table.BusT7c4

/-- info: 'Rv64mc.Table.BusT7c4.verifyBusBalance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BusT7c4.verifyBusBalance

/-- info: 'Rv64mc.Table.BusT7c4.verifyBusBalanceC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BusT7c4.verifyBusBalanceC
