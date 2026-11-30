/-
  Rv64mc.Table.BoolB2c7

  `verify_bus_balance` (48) with no abort, its third contract (`BusBalBX.specBX`: the result's point of the push
  layout's depth and its three totals, unless `Err`), at the image (track B2c batch 7), at a plain `env`:

  * `partAIX`, `partBIX`, `partCIX`: the parts over the new joins (`BusBalBX.partAX`, `partBX`, `partCX`), over the
    same callees' no-abort `Table` theorems as `BoolB2c6B.partAI`, `partBI`, `BoolB2c6C.partCI`;
  * `verifyBusBalanceBX`: `BusBalBX.specBX` (`BusBalBX.totalBX`);
  * `verifyBusBalanceWX`: its heap use, `NEXT` at most `bbB` higher (`BusBalBX.withinX`), with `bbB < 2^30`
    (`BusBalB.bbB_lt`, pinned below).

  The open hypotheses are `BoolB2c6B.specBOf`'s: `hnext`, `hlo`, the keccak and clmul tables and four static-data
  words.

  ## Main results

  * `partAIX`, `partBIX`, `partCIX`, `verifyBusBalanceBX`, `verifyBusBalanceWX`
-/

import Rv64mc.Table.BoolB2c6B
import Rv64mc.Table.BoolB2c6C
import Rv64mc.Proof.Bus.BusBalBX.Total

namespace Rv64mc.Table.BoolB2c7

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Bus Rv64mc.Proof.Layout

/-- **Part A of `verify_bus_balance` with no abort** over `FInvBX`, at the image. -/
theorem partAIX (env : Env) (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
    (hlo : 0x78000000 ≤ env.staticLo.toNat)
    (hd : HashT.KeccakTables env) (hc : FieldT.ClmulTable env)
    (hdiv : DataRef.InData env [(Verifier.Field.Scaled.New.link.d_c8_a4f5b9af,
      Verifier.Field.Scaled.New.d_c8_a4f5b9af_words)])
    (hfd : DataRef.InData env
      [(Alloc.Vec.SpecFromIterNested.VecOptionE.AsSpecFromIterNestedOptiH0c7a0891.FromIter.link.d_c8_131d94e1,
        Alloc.Vec.SpecFromIterNested.VecOptionE.AsSpecFromIterNestedOptiH0c7a0891.FromIter.d_c8_131d94e1_words)]) :
    BusBalBX.PartAX env (liftProg fns) Idx.Verifier.Bus.VerifyBusBalance Needs.Verifier.Bus.VerifyBusBalance :=
  BusBalBX.partAX env _ _ _ Verifier.Bus.VerifyBusBalance.tmpl_eq Verifier.Bus.VerifyBusBalance.wf
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (BoolB2c6PA.busLayoutBFE env hnext hlo) (BoolB2c6PA.busGrindingBitsW env) (BoolB1c.grindCheckW env hd)
    (BoolB1c.samplesW env hd hnext) (BoolB1c.sampleW env hd) (BoolB2c3.verifyGkrWV env hd hnext hc hdiv hfd)
    (BoolB1c.nextScalarW env hd) (BoolB2b2.nextScalarsWE env hd hnext) (BoolB1a4.tryMapClaimsW env hnext)
    (BoolB1a3.claimsFromW env hnext) (BoolB2c.columnClaimW env hnext) (BoolB1a2.growOneColumnClaimW env hnext)
    (fun xs => BoolB1b.indexMleW env hc xs)

/-- **Part B of `verify_bus_balance` with no abort** over `FInvBX`, at the image. -/
theorem partBIX (env : Env) (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
    (hd : HashT.KeccakTables env) (hc : FieldT.ClmulTable env)
    (hdiv : DataRef.InData env [(Verifier.Field.Scaled.New.link.d_c8_a4f5b9af,
      Verifier.Field.Scaled.New.d_c8_a4f5b9af_words)])
    (hfe : DataRef.InData env
      [(Alloc.Vec.SpecFromElem.Form.AsSpecFromElem.FromElemGlobal.link.d_c8_51ab739d,
        Alloc.Vec.SpecFromElem.Form.AsSpecFromElem.FromElemGlobal.d_c8_51ab739d_words)])
    (hfv : DataRef.InData env
      [(Alloc.Vec.VecForm.AsClone.Clone.link.d_c8_d6dfd6bc, Alloc.Vec.VecForm.AsClone.Clone.d_c8_d6dfd6bc_words),
        (Alloc.Vec.VecForm.AsClone.Clone.link.d_c8_51ab739d, Alloc.Vec.VecForm.AsClone.Clone.d_c8_51ab739d_words)]) :
    BusBalBX.PartBX env (liftProg fns) Idx.Verifier.Bus.VerifyBusBalance Needs.Verifier.Bus.VerifyBusBalance :=
  BusBalBX.partBX env _ _ _ Verifier.Bus.VerifyBusBalance.tmpl_eq Verifier.Bus.VerifyBusBalance.wf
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

/-- **The side loop of `verify_bus_balance` with no abort** to `OInvBX`, at `env`. -/
theorem partCIX :
    BusBalBX.PartCX env (liftProg fns) Idx.Verifier.Bus.VerifyBusBalance Needs.Verifier.Bus.VerifyBusBalance :=
  BusBalBX.partCX env _ _ Verifier.Bus.VerifyBusBalance.link Verifier.Bus.VerifyBusBalance.tmpl_eq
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

/-- **`verify_bus_balance` never aborts, with its point's and totals' lengths**, at the image: `BusBalBX.specBX`. -/
theorem verifyBusBalanceBX :
    BusBalBX.specBX env (liftProg fns) Idx.Verifier.Bus.VerifyBusBalance Needs.Verifier.Bus.VerifyBusBalance :=
  BusBalBX.totalBX env _ _ _ Verifier.Bus.VerifyBusBalance.tmpl_eq (by decide)
    (partAIX env hnext hlo hd hc hdiv hfd) (partBIX env hnext hd hc hdiv hfe hfv) (partCIX env hnext hlo hc)

/-- **Its heap use**: `NEXT` at most `bbB` (below `2^30`, `BusBalB.bbB_lt`) higher. -/
theorem verifyBusBalanceWX :
    HoldsT env (liftProg fns) Idx.Verifier.Bus.VerifyBusBalance Needs.Verifier.Bus.VerifyBusBalance
      (BusBalB.PreB env)
      (fun regs m r' m' => BusBalBX.PostBX env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + BusBalB.bbB)
      BusBalT.Out :=
  BusBalBX.withinX (verifyBusBalanceBX env hnext hlo hd hc hdiv hfd hfe hfv)
    fun hE => verifyBusBalanceBX (env.lowerHeap hE) hnext hlo hd hc hdiv hfd hfe hfv

end

end Rv64mc.Table.BoolB2c7

/-- info: 'Rv64mc.Table.BoolB2c7.partAIX' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB2c7.partAIX

/-- info: 'Rv64mc.Table.BoolB2c7.partBIX' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB2c7.partBIX

/-- info: 'Rv64mc.Table.BoolB2c7.partCIX' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB2c7.partCIX

/-- info: 'Rv64mc.Table.BoolB2c7.verifyBusBalanceBX' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB2c7.verifyBusBalanceBX

/-- info: 'Rv64mc.Table.BoolB2c7.verifyBusBalanceWX' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB2c7.verifyBusBalanceWX

/-- info: 'Rv64mc.Proof.Bus.BusBalB.bbB_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalB.bbB_lt
