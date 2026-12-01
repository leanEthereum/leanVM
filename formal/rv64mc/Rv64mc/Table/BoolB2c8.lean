/-
  Rv64mc.Table.BoolB2c8

  `verify_bus_balance` (48) with no abort, its fourth contract (`BusBalBC.specBC`: the result's four claims, columns
  `0` to `3` with points `log_memory` three times and `log_bytecode` long, and each `ClaimOk` where the `Layout`
  places those columns, unless `Err`), at the image (track B2c batch 8), at a plain `env`:

  * `partAIC`: part A with the claims (`BusBalBC.partAC`), over `BoolB2c7.partAIC`'s callees;
  * `partBIG`, `partCIG`: parts B and C over a join parameter (`BusBalBC.partBG`, `partCG`), over
    `BoolB2c7.partBIG`'s and `partCIG`'s callees;
  * `verifyBusBalanceBC`: `BusBalBC.specBC` (`BusBalBC.totalBC`);
  * `verifyBusBalanceWC`: its heap use, `NEXT` at most `bbB` higher (`BusBalBC.withinC`), with `bbB < 2^30`
    (`BusBalB.bbB_lt`, pinned below).

  The open hypotheses are `BoolB2c7`'s: `hnext`, `hlo`, the keccak and clmul tables and four static-data words.

  ## Main results

  * `partAIC`, `partBIG`, `partCIG`, `verifyBusBalanceBC`, `verifyBusBalanceWC`
-/

import Rv64mc.Table.BoolB2c6B
import Rv64mc.Table.BoolB2c6C
import Rv64mc.Proof.Bus.BusBalBC.Total
import Rv64mc.Proof.Bus.BusBalBC.A
import Rv64mc.Proof.Bus.BusBalBC.B
import Rv64mc.Proof.Bus.BusBalBC.C
import Rv64mc.Proof.Bus.BusBalBC.DErr
import Rv64mc.Proof.Bus.BusBalBC.DOk

namespace Rv64mc.Table.BoolB2c8

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Bus Rv64mc.Proof.Layout

/-- **Part A of `verify_bus_balance` with no abort** with the claims, at the image. -/
theorem partAIC (env : Env) (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
    (hlo : 0x78000000 ≤ env.staticLo.toNat)
    (hd : HashT.KeccakTables env) (hc : FieldT.ClmulTable env)
    (hdiv : DataRef.InData env [(Verifier.Field.Scaled.New.link.d_c8_a4f5b9af,
      Verifier.Field.Scaled.New.d_c8_a4f5b9af_words)])
    (hfd : DataRef.InData env
      [(Alloc.Vec.SpecFromIterNested.VecOptionE.AsSpecFromIterNestedOptiH0c7a0891.FromIter.link.d_c8_131d94e1,
        Alloc.Vec.SpecFromIterNested.VecOptionE.AsSpecFromIterNestedOptiH0c7a0891.FromIter.d_c8_131d94e1_words)]) :
    BusBalBC.PartAC env (liftProg fns) Idx.Verifier.Bus.VerifyBusBalance Needs.Verifier.Bus.VerifyBusBalance :=
  BusBalBC.partAC env _ _ _ Verifier.Bus.VerifyBusBalance.tmpl_eq Verifier.Bus.VerifyBusBalance.wf
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (BoolB2c6PA.busLayoutBFE env hnext hlo) (BoolB2c6PA.busGrindingBitsW env) (BoolB1c.grindCheckW env hd)
    (BoolB1c.samplesW env hd hnext) (BoolB1c.sampleW env hd) (BoolB2c3.verifyGkrWV env hd hnext hc hdiv hfd)
    (BoolB1c.nextScalarW env hd) (BoolB2b2.nextScalarsWE env hd hnext) (BoolB1a4.tryMapClaimsW env hnext)
    (BoolB1a3.claimsFromW env hnext) (BoolB2c.columnClaimW env hnext) (BoolB1a2.growOneColumnClaimW env hnext)
    (fun xs => BoolB1b.indexMleW env hc xs)

/-- **Part B of `verify_bus_balance` with no abort** over a join parameter, at the image. -/
theorem partBIG (env : Env) (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
    (hd : HashT.KeccakTables env) (hc : FieldT.ClmulTable env)
    (hdiv : DataRef.InData env [(Verifier.Field.Scaled.New.link.d_c8_a4f5b9af,
      Verifier.Field.Scaled.New.d_c8_a4f5b9af_words)])
    (hfe : DataRef.InData env
      [(Alloc.Vec.SpecFromElem.Form.AsSpecFromElem.FromElemGlobal.link.d_c8_51ab739d,
        Alloc.Vec.SpecFromElem.Form.AsSpecFromElem.FromElemGlobal.d_c8_51ab739d_words)])
    (hfv : DataRef.InData env
      [(Alloc.Vec.VecForm.AsClone.Clone.link.d_c8_d6dfd6bc, Alloc.Vec.VecForm.AsClone.Clone.d_c8_d6dfd6bc_words),
        (Alloc.Vec.VecForm.AsClone.Clone.link.d_c8_51ab739d, Alloc.Vec.VecForm.AsClone.Clone.d_c8_51ab739d_words)]) :
    BusBalBC.PartBG env (liftProg fns) Idx.Verifier.Bus.VerifyBusBalance Needs.Verifier.Bus.VerifyBusBalance :=
  BusBalBC.partBG env _ _ _ Verifier.Bus.VerifyBusBalance.tmpl_eq Verifier.Bus.VerifyBusBalance.wf
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (BoolB1c.nextScalarW env hd) (BoolB1c4.sumcheckW env hd hnext hc) (BoolB1b3.concatSliceEW env hnext)
    (BoolB1bI.eqKernelW env hnext hdiv hc) (BoolB1b.dotSafeW env hc) (BoolB1c4.eMulW env hc)
    (BoolB1d2.bytecodeEvaluateW env hnext hdiv hc) (BoolB1e.gpowW env hc) (BoolB2c.frameworkW env hnext hc)
    (BoolB1a4.fromElemFormW env hnext hfe) (BoolB2c6L.fromElemVecFormWL env hnext hfv) (by decide) (by decide)

section
variable (env : Env) (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
  (hlo : 0x78000000 ≤ env.staticLo.toNat) (hc : FieldT.ClmulTable env)
include hnext hlo hc

/-- **The side loop of `verify_bus_balance` with no abort** to `OInvBX` over a join parameter, at `env`. -/
theorem partCIG :
    BusBalBC.PartCG env (liftProg fns) Idx.Verifier.Bus.VerifyBusBalance Needs.Verifier.Bus.VerifyBusBalance :=
  BusBalBC.partCG env _ _ Verifier.Bus.VerifyBusBalance.link Verifier.Bus.VerifyBusBalance.tmpl_eq
    Verifier.Bus.VerifyBusBalance.wf (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (BoolB1a.allocW env hnext) (BoolB1a.reserveEW env hnext) (BoolB2a2.eqAboveSafeW env hc hnext)
    (BoolB1b.dotSliceW env hc) (BoolB2c6C.constBFE env hnext hlo) (BoolB2c6.addScaledBGE env hnext hlo hc)
    (fun xs => BoolB1b.paddingWeightW env hc xs) (BoolB1c4.eMulW env hc) (BoolB2c2F.formEvaluateGW env hc)
    (BoolB2c5.sumChainAnyW env) (BoolB1a2.growOneEW env hnext)

end

section
variable (env : Env) (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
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
include hnext hlo hd hc hdiv hfd hfe hfv

/-- **`verify_bus_balance` never aborts, with its claims**, at the image: `BusBalBC.specBC`. -/
theorem verifyBusBalanceBC :
    BusBalBC.specBC env (liftProg fns) Idx.Verifier.Bus.VerifyBusBalance Needs.Verifier.Bus.VerifyBusBalance :=
  BusBalBC.totalBC env _ _ _ Verifier.Bus.VerifyBusBalance.tmpl_eq (by decide)
    (partAIC env hnext hlo hd hc hdiv hfd) (partBIG env hnext hd hc hdiv hfe hfv) (partCIG env hnext hlo hc)
    (BusBalBC.errG env _ _ _ Verifier.Bus.VerifyBusBalance.tmpl_eq (by decide))
    (BusBalBC.okBC env _ _ _ Verifier.Bus.VerifyBusBalance.tmpl_eq (by decide))
    (BusBalBC.finBC env _ _ _ Verifier.Bus.VerifyBusBalance.tmpl_eq (by decide))

/-- **Its heap use**: `NEXT` at most `bbB` (below `2^30`, `BusBalB.bbB_lt`) higher. -/
theorem verifyBusBalanceWC :
    HoldsT env (liftProg fns) Idx.Verifier.Bus.VerifyBusBalance Needs.Verifier.Bus.VerifyBusBalance
      (BusBalB.PreB env)
      (fun regs m r' m' => BusBalBC.PostBC env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + BusBalB.bbB)
      BusBalT.Out :=
  BusBalBC.withinC (verifyBusBalanceBC env hnext hlo hd hc hdiv hfd hfe hfv)
    fun hE => verifyBusBalanceBC (env.lowerHeap hE) hnext hlo hd hc hdiv hfd hfe hfv

end

end Rv64mc.Table.BoolB2c8

/-- info: 'Rv64mc.Table.BoolB2c8.partAIC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB2c8.partAIC

/-- info: 'Rv64mc.Table.BoolB2c8.partBIG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB2c8.partBIG

/-- info: 'Rv64mc.Table.BoolB2c8.partCIG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB2c8.partCIG

/-- info: 'Rv64mc.Table.BoolB2c8.verifyBusBalanceBC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB2c8.verifyBusBalanceBC

/-- info: 'Rv64mc.Table.BoolB2c8.verifyBusBalanceWC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB2c8.verifyBusBalanceWC

/-- info: 'Rv64mc.Proof.Bus.BusBalB.bbB_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalB.bbB_lt
