/-
  Rv64mc.Table.BusP8P6g

  `verify_bus_balance` (function 48) at the image (`liftProg Gen.fns`): the corrected functional total contract
  (`BusBalW.FnTB`: `PreB`, to the mirror's `verifyBusBalanceRust`, two-sided) and its windowed form, over the callees'
  functional `Table` theorems (`BusBalW.totalF`). The static data the template reads: the sumcheck's `&[None; 4]`
  (`eqStatic`, between the heap's end and `NEXT`'s address) and the count side's weights `[ONE]` (`wStatic`, in
  `[heapEnd, staticHi)`, given the image's `staticHi = nextAddr`), with their words as data hypotheses. Open: the
  allocator's two facts, `staticHi = nextAddr`, the keccak and clmul tables, and the static words read by
  `Scaled::new`, `from_elem::<Form>`, `<Vec<Form> as Clone>::clone`, `spec_from_iter_nested` (the GKR's) and the two
  above.

  ## Main results

  * `eqStatic`, `wStatic`, `verifyBusBalanceF`, `verifyBusBalanceW`
-/

import Rv64mc.Table.BusT
import Rv64mc.Table.BusP8P6
import Rv64mc.Table.BusP8P6b
import Rv64mc.Table.BusP8P6c
import Rv64mc.Table.BusP8P6d
import Rv64mc.Table.TranscriptT3
import Rv64mc.Table.TranscriptT4
import Rv64mc.Table.TranscriptT7b
import Rv64mc.Table.TranscriptP8P2b
import Rv64mc.Table.TranscriptP8P2h
import Rv64mc.Table.TranscriptP8P3m
import Rv64mc.Table.RuntimeT
import Rv64mc.Table.RuntimeP8P3i
import Rv64mc.Table.AllocT
import Rv64mc.Table.MultilinearT6e
import Rv64mc.Table.MultilinearP8P2l
import Rv64mc.Table.MultilinearP8P6f
import Rv64mc.Table.FieldT
import Rv64mc.Table.BytecodeP8P3p
import Rv64mc.Table.LayoutT
import Rv64mc.Table.FormT6a
import Rv64mc.Table.FormT6e
import Rv64mc.Table.LayoutT7c4s
import Rv64mc.Table.LayoutP8P5
import Rv64mc.Table.LayoutP8P5c
import Rv64mc.Table.LayoutP8P6g
import Rv64mc.Table.BusP8P6g2
import Rv64mc.Proof.Bus.BusBalW.Total

namespace Rv64mc.Table.BusP8P6g

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof Rv64mc.Proof.Bus

variable (env : Env) (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
  (hend : env.heapEnd = 0x78000000#64)
include hnext hend

/-- **The sumcheck's static `&[None; 4]`** (site 288): between the heap's end and `NEXT`, its words in place. -/
theorem eqStatic (hz : DataRef.InData env [(Verifier.Bus.VerifyBusBalance.link.d_c96_2ea9ab91,
      Verifier.Bus.VerifyBusBalance.d_c96_2ea9ab91_words)]) :
    BusBalW.Mid.EqStatic env Verifier.Bus.VerifyBusBalance.link := by
  refine ⟨?_, hz⟩
  unfold Spec.Transcript.InStatic
  rw [hend, ← hnext]
  decide

/-- **The count side's static weights `[ONE]`**: in `[heapEnd, staticHi)` when `staticHi` is `NEXT`'s address (the
    image's environment, `Final.env`), its words in place. -/
theorem wStatic (hhi : env.staticHi = env.nextAddr)
    (hw : DataRef.InData env [(Verifier.Bus.VerifyBusBalance.link.d_c16_4cbbd8ca,
      Verifier.Bus.VerifyBusBalance.d_c16_4cbbd8ca_words)]) :
    BusBalW.Mid.WStatic env Verifier.Bus.VerifyBusBalance.link := by
  refine ⟨⟨?_, ?_⟩, hw⟩
  · rw [hend]; decide
  · rw [hhi, ← hnext]; decide

/-- **`verify_bus_balance` at the image computes `verifyBusBalanceRust`**, or ends the run with `a0 = 2`. -/
theorem verifyBusBalanceF (hhi : env.staticHi = env.nextAddr) (hk : HashT.KeccakTables env)
    (hc : FieldT.ClmulTable env)
    (hdiv : DataRef.InData env [(Verifier.Field.Scaled.New.link.d_c8_a4f5b9af,
      Verifier.Field.Scaled.New.d_c8_a4f5b9af_words)])
    (hfe : DataRef.InData env
      [(Alloc.Vec.SpecFromElem.Form.AsSpecFromElem.FromElemGlobal.link.d_c8_51ab739d,
        Alloc.Vec.SpecFromElem.Form.AsSpecFromElem.FromElemGlobal.d_c8_51ab739d_words)])
    (hfv : DataRef.InData env
      [(Alloc.Vec.VecForm.AsClone.Clone.link.d_c8_d6dfd6bc, Alloc.Vec.VecForm.AsClone.Clone.d_c8_d6dfd6bc_words),
        (Alloc.Vec.VecForm.AsClone.Clone.link.d_c8_51ab739d, Alloc.Vec.VecForm.AsClone.Clone.d_c8_51ab739d_words)])
    (hz : DataRef.InData env [(Verifier.Bus.VerifyBusBalance.link.d_c96_2ea9ab91,
      Verifier.Bus.VerifyBusBalance.d_c96_2ea9ab91_words)])
    (hw : DataRef.InData env [(Verifier.Bus.VerifyBusBalance.link.d_c16_4cbbd8ca,
      Verifier.Bus.VerifyBusBalance.d_c16_4cbbd8ca_words)])
    (hfd : DataRef.InData env
      [(Alloc.Vec.SpecFromIterNested.VecOptionE.AsSpecFromIterNestedOptiH0c7a0891.FromIter.link.d_c8_131d94e1,
        Alloc.Vec.SpecFromIterNested.VecOptionE.AsSpecFromIterNestedOptiH0c7a0891.FromIter.d_c8_131d94e1_words)]) :
    BusBalW.FnTB env (liftProg fns) Idx.Verifier.Bus.VerifyBusBalance Needs.Verifier.Bus.VerifyBusBalance :=
  BusBalW.totalF env _ _ _ Verifier.Bus.VerifyBusBalance.tmpl_eq Verifier.Bus.VerifyBusBalance.wf
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (BusP8P6d.busLayoutF env hnext hend) (BusT.busGrindingBits env)
    (TranscriptT3.grindCheck env hk) (TranscriptP8P2b.grindCheck env hk)
    (TranscriptT3.samples env hk hnext hend) (TranscriptP8P2b.samples env hk hnext hend)
    (TranscriptT3.sample env hk) (TranscriptP8P2b.sample env hk)
    (BusP8P6g2.verifyGkrL env hnext hend hk hc hdiv hfd)
    (TranscriptT3.nextScalar env hk) (TranscriptP8P2b.nextScalar env hk)
    (TranscriptT4.nextScalars env hk hnext hend) (TranscriptP8P2h.nextScalars env hk hnext hend)
    (RuntimeT.sliceIndexFail env) (BusP8P6b.tryMapF env hnext hend) (BusP8P6.claimsFromF env hnext hend)
    (BusP8P6.columnClaimF env hnext hend) (AllocT.growOneColumnClaim env hnext hend)
    (MultilinearT6e.indexMleOwn env hc) (TranscriptP8P3m.sumcheckF env hk hc hnext hend)
    (RuntimeP8P3i.concatSliceF env hnext hend) (MultilinearP8P2l.eqKernelF env hc hdiv hnext hend)
    (MultilinearP8P6f.dotLen env hc) (FieldT.eMul env hc)
    (BytecodeP8P3p.bytecodeEvaluateF env hc hdiv hnext hend) (LayoutT.gpow env hc)
    (BusP8P6c.frameworkF env hnext hend hc) (FormT6a.fromElemForm env hnext hend hfe)
    (LayoutP8P6g.fromElemVecFormL env hnext hend hfv) (eqStatic env hnext hend hz)
    TranscriptT7b.eqFactorsStatic.1 (wStatic env hnext hend hhi hw) (by decide)
    (RuntimeT.alloc env hnext hend) (RuntimeT.handleError env) (AllocT.reserveE env hnext hend)
    (MultilinearT6e.eqAbove env hc hnext hend)
    (BusBalW.Side.sumAnyF Verifier.Field.E.SumChainIntoIterEIntoIterE.tmpl_eq) (RuntimeT.panicBoundsCheck env)
    (AllocT.growOneE env hnext hend) (FormT6e.constantAl env hnext hend)
    (LayoutT7c4s.addScaledFresh env hnext hend hc) (LayoutP8P5c.addScaledF env hnext hend hc)
    (MultilinearT6e.paddingWeightOwn env hc) (LayoutP8P5.formEvaluateFE env hc)

/-- `verify_bus_balance`'s windowed partial contract at the image. -/
theorem verifyBusBalanceW (hhi : env.staticHi = env.nextAddr) (hk : HashT.KeccakTables env)
    (hc : FieldT.ClmulTable env)
    (hdiv : DataRef.InData env [(Verifier.Field.Scaled.New.link.d_c8_a4f5b9af,
      Verifier.Field.Scaled.New.d_c8_a4f5b9af_words)])
    (hfe : DataRef.InData env
      [(Alloc.Vec.SpecFromElem.Form.AsSpecFromElem.FromElemGlobal.link.d_c8_51ab739d,
        Alloc.Vec.SpecFromElem.Form.AsSpecFromElem.FromElemGlobal.d_c8_51ab739d_words)])
    (hfv : DataRef.InData env
      [(Alloc.Vec.VecForm.AsClone.Clone.link.d_c8_d6dfd6bc, Alloc.Vec.VecForm.AsClone.Clone.d_c8_d6dfd6bc_words),
        (Alloc.Vec.VecForm.AsClone.Clone.link.d_c8_51ab739d, Alloc.Vec.VecForm.AsClone.Clone.d_c8_51ab739d_words)])
    (hz : DataRef.InData env [(Verifier.Bus.VerifyBusBalance.link.d_c96_2ea9ab91,
      Verifier.Bus.VerifyBusBalance.d_c96_2ea9ab91_words)])
    (hw : DataRef.InData env [(Verifier.Bus.VerifyBusBalance.link.d_c16_4cbbd8ca,
      Verifier.Bus.VerifyBusBalance.d_c16_4cbbd8ca_words)])
    (hfd : DataRef.InData env
      [(Alloc.Vec.SpecFromIterNested.VecOptionE.AsSpecFromIterNestedOptiH0c7a0891.FromIter.link.d_c8_131d94e1,
        Alloc.Vec.SpecFromIterNested.VecOptionE.AsSpecFromIterNestedOptiH0c7a0891.FromIter.d_c8_131d94e1_words)]) :
    BusBalW.specWB env (liftProg fns) Idx.Verifier.Bus.VerifyBusBalance Needs.Verifier.Bus.VerifyBusBalance :=
  BusBalW.ofTB (verifyBusBalanceF env hnext hend hhi hk hc hdiv hfe hfv hz hw hfd)

end Rv64mc.Table.BusP8P6g

/-- info: 'Rv64mc.Table.BusP8P6g.verifyBusBalanceF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BusP8P6g.verifyBusBalanceF

/-- info: 'Rv64mc.Table.BusP8P6g.verifyBusBalanceW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BusP8P6g.verifyBusBalanceW
