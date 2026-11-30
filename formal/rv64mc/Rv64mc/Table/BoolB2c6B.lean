/-
  Rv64mc.Table.BoolB2c6B

  `verify_bus_balance` (48) with no abort at the image, wave 8's track B2c batch 6: its parts A and B
  (`BusBalB.PA.partA`, `BusBalB.PB.partB`) at its index with the generated link, the stack `Gen.Needs` gives (by
  `decide`), the static windows by `decide`, and its callees' no-abort `Table` theorems; `specBOf` assembles
  `BusBalB.specB` from part C (`BusBalB.PD.totalB`). Open: `env`, `alloc`'s `hnext`, `0x78000000 ≤ staticLo`,
  `keccak_f`'s tables, `clmul_low`'s table, and the static data words of `Scaled::new`, `spec_from_iter_nested`,
  `from_elem::<Form>` and `<Vec<Form> as Clone>::clone`.

  ## Main results

  * `partAI`, `partBI`, `specBOf`
-/

import Rv64mc.Table.BoolB2c6PA
import Rv64mc.Table.BoolB2c6L
import Rv64mc.Table.BoolB1c
import Rv64mc.Table.BoolB2c3
import Rv64mc.Table.BoolB2b2
import Rv64mc.Table.BoolB1a4
import Rv64mc.Table.BoolB1a3
import Rv64mc.Table.BoolB2c
import Rv64mc.Table.BoolB1a2
import Rv64mc.Table.BoolB1b
import Rv64mc.Table.BoolB1c4
import Rv64mc.Table.BoolB1b3
import Rv64mc.Table.BoolB1bI
import Rv64mc.Table.BoolB1d2
import Rv64mc.Table.BoolB1e
import Rv64mc.Proof.Bus.BusBalB.PA
import Rv64mc.Proof.Bus.BusBalB.PB
import Rv64mc.Proof.Bus.BusBalB.PDTotal
import Rv64mc.Gen.Link.Verifier

namespace Rv64mc.Table.BoolB2c6B

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Bus

/-- **Part A of `verify_bus_balance` with no abort**, at the image. -/
theorem partAI (env : Env) (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
    (hlo : 0x78000000 ≤ env.staticLo.toNat)
    (hd : HashT.KeccakTables env) (hc : FieldT.ClmulTable env)
    (hdiv : DataRef.InData env [(Verifier.Field.Scaled.New.link.d_c8_a4f5b9af,
      Verifier.Field.Scaled.New.d_c8_a4f5b9af_words)])
    (hfd : DataRef.InData env
      [(Alloc.Vec.SpecFromIterNested.VecOptionE.AsSpecFromIterNestedOptiH0c7a0891.FromIter.link.d_c8_131d94e1,
        Alloc.Vec.SpecFromIterNested.VecOptionE.AsSpecFromIterNestedOptiH0c7a0891.FromIter.d_c8_131d94e1_words)]) :
    BusBalB.PartA env (liftProg fns) Idx.Verifier.Bus.VerifyBusBalance Needs.Verifier.Bus.VerifyBusBalance :=
  BusBalB.PA.partA env _ _ _ Verifier.Bus.VerifyBusBalance.tmpl_eq Verifier.Bus.VerifyBusBalance.wf
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (BoolB2c6PA.busLayoutBFE env hnext hlo) (BoolB2c6PA.busGrindingBitsW env) (BoolB1c.grindCheckW env hd)
    (BoolB1c.samplesW env hd hnext) (BoolB1c.sampleW env hd) (BoolB2c3.verifyGkrWV env hd hnext hc hdiv hfd)
    (BoolB1c.nextScalarW env hd) (BoolB2b2.nextScalarsWE env hd hnext) (BoolB1a4.tryMapClaimsW env hnext)
    (BoolB1a3.claimsFromW env hnext) (BoolB2c.columnClaimW env hnext) (BoolB1a2.growOneColumnClaimW env hnext)
    (fun xs => BoolB1b.indexMleW env hc xs)

/-- **Part B of `verify_bus_balance` with no abort**, at the image. -/
theorem partBI (env : Env) (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
    (hd : HashT.KeccakTables env) (hc : FieldT.ClmulTable env)
    (hdiv : DataRef.InData env [(Verifier.Field.Scaled.New.link.d_c8_a4f5b9af,
      Verifier.Field.Scaled.New.d_c8_a4f5b9af_words)])
    (hfe : DataRef.InData env
      [(Alloc.Vec.SpecFromElem.Form.AsSpecFromElem.FromElemGlobal.link.d_c8_51ab739d,
        Alloc.Vec.SpecFromElem.Form.AsSpecFromElem.FromElemGlobal.d_c8_51ab739d_words)])
    (hfv : DataRef.InData env
      [(Alloc.Vec.VecForm.AsClone.Clone.link.d_c8_d6dfd6bc, Alloc.Vec.VecForm.AsClone.Clone.d_c8_d6dfd6bc_words),
        (Alloc.Vec.VecForm.AsClone.Clone.link.d_c8_51ab739d, Alloc.Vec.VecForm.AsClone.Clone.d_c8_51ab739d_words)]) :
    BusBalB.PartB env (liftProg fns) Idx.Verifier.Bus.VerifyBusBalance Needs.Verifier.Bus.VerifyBusBalance :=
  BusBalB.PB.partB <| BusBalB.PB.partBM env _ _ _ Verifier.Bus.VerifyBusBalance.tmpl_eq
    Verifier.Bus.VerifyBusBalance.wf
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (BoolB1c.nextScalarW env hd) (BoolB1c4.sumcheckW env hd hnext hc) (BoolB1b3.concatSliceEW env hnext)
    (BoolB1bI.eqKernelW env hnext hdiv hc) (BoolB1b.dotSafeW env hc) (BoolB1c4.eMulW env hc)
    (BoolB1d2.bytecodeEvaluateW env hnext hdiv hc) (BoolB1e.gpowW env hc) (BoolB2c.frameworkW env hnext hc)
    (BoolB1a4.fromElemFormW env hnext hfe) (BoolB2c6L.fromElemVecFormWL env hnext hfv) (by decide) (by decide)

/-- **`verify_bus_balance` never aborts** at the image, from its part C. -/
theorem specBOf (env : Env) (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
    (hlo : 0x78000000 ≤ env.staticLo.toNat)
    (hd : HashT.KeccakTables env) (hc : FieldT.ClmulTable env)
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
        (Alloc.Vec.VecForm.AsClone.Clone.link.d_c8_51ab739d, Alloc.Vec.VecForm.AsClone.Clone.d_c8_51ab739d_words)])
    (hC : BusBalB.PartC env (liftProg fns) Idx.Verifier.Bus.VerifyBusBalance Needs.Verifier.Bus.VerifyBusBalance) :
    BusBalB.specB env (liftProg fns) Idx.Verifier.Bus.VerifyBusBalance Needs.Verifier.Bus.VerifyBusBalance :=
  BusBalB.PD.totalB env _ _ _ Verifier.Bus.VerifyBusBalance.tmpl_eq (by decide)
    (partAI env hnext hlo hd hc hdiv hfd) (partBI env hnext hd hc hdiv hfe hfv) hC

end Rv64mc.Table.BoolB2c6B

/-- info: 'Rv64mc.Table.BoolB2c6B.partAI' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB2c6B.partAI

/-- info: 'Rv64mc.Table.BoolB2c6B.partBI' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB2c6B.partBI

/-- info: 'Rv64mc.Table.BoolB2c6B.specBOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB2c6B.specBOf
