/-
  Rv64mc.Table.BusP8P10a

  `verify_bus_balance` (48) with no abort and its claims' points apart from their buffer, its fifth contract
  (`BusBalBS.specBS`), and its functional contract with no abort and that separation (`BusBalBS.FnTS`), at the image
  (wave 8 track P10):

  * `partAIS`: part A with the claims apart (`BusBalBS.partAS`), over `BoolB2c8.partAIC`'s callees;
  * `verifyBusBalanceBS`: `BusBalBS.specBS` (`BusBalBS.totalBS`), over `BoolB2c8.partBIG` and `partCIG`;
  * `verifyBusBalanceWS`: its heap use, `NEXT` at most `bbB` higher (`BusBalBS.withinS`);
  * `verifyBusBalanceFS`: `BusBalBS.FnTS`, with `BusP8P6g.verifyBusBalanceF`.

  The open hypotheses are `BoolB2c8`'s and `BusP8P6g`'s: `hnext`, `hlo`, `hend`, `staticHi = nextAddr`, the keccak
  and clmul tables and the static-data words.

  ## Main results

  * `partAIS`, `verifyBusBalanceBS`, `verifyBusBalanceWS`, `verifyBusBalanceFS`
-/

import Rv64mc.Table.BoolB2c8
import Rv64mc.Table.BusP8P6g
import Rv64mc.Proof.Bus.BusBalBS.A
import Rv64mc.Proof.Bus.BusBalBS.D
import Rv64mc.Proof.Bus.BusBalBS.Fn

namespace Rv64mc.Table.BusP8P10a

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Bus Rv64mc.Proof.Layout

/-- **Part A of `verify_bus_balance` with no abort** with the claims apart from their buffer, at the image. -/
theorem partAIS (env : Env) (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
    (hlo : 0x78000000 ≤ env.staticLo.toNat)
    (hd : HashT.KeccakTables env) (hc : FieldT.ClmulTable env)
    (hdiv : DataRef.InData env [(Verifier.Field.Scaled.New.link.d_c8_a4f5b9af,
      Verifier.Field.Scaled.New.d_c8_a4f5b9af_words)])
    (hfd : DataRef.InData env
      [(Alloc.Vec.SpecFromIterNested.VecOptionE.AsSpecFromIterNestedOptiH0c7a0891.FromIter.link.d_c8_131d94e1,
        Alloc.Vec.SpecFromIterNested.VecOptionE.AsSpecFromIterNestedOptiH0c7a0891.FromIter.d_c8_131d94e1_words)]) :
    BusBalBS.PartAS env (liftProg fns) Idx.Verifier.Bus.VerifyBusBalance Needs.Verifier.Bus.VerifyBusBalance :=
  BusBalBS.partAS env _ _ _ Verifier.Bus.VerifyBusBalance.tmpl_eq Verifier.Bus.VerifyBusBalance.wf
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (BoolB2c6PA.busLayoutBFE env hnext hlo) (BoolB2c6PA.busGrindingBitsW env) (BoolB1c.grindCheckW env hd)
    (BoolB1c.samplesW env hd hnext) (BoolB1c.sampleW env hd) (BoolB2c3.verifyGkrWV env hd hnext hc hdiv hfd)
    (BoolB1c.nextScalarW env hd) (BoolB2b2.nextScalarsWE env hd hnext) (BoolB1a4.tryMapClaimsW env hnext)
    (BoolB1a3.claimsFromW env hnext) (BoolB2c.columnClaimW env hnext) (BoolB1a2.growOneColumnClaimW env hnext)
    (fun xs => BoolB1b.indexMleW env hc xs)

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

/-- **`verify_bus_balance` never aborts, its claims apart from their buffer**, at the image: `BusBalBS.specBS`. -/
theorem verifyBusBalanceBS :
    BusBalBS.specBS env (liftProg fns) Idx.Verifier.Bus.VerifyBusBalance Needs.Verifier.Bus.VerifyBusBalance :=
  BusBalBS.totalBS env _ _ _ Verifier.Bus.VerifyBusBalance.tmpl_eq (by decide)
    (partAIS env hnext hlo hd hc hdiv hfd) (BoolB2c8.partBIG env hnext hd hc hdiv hfe hfv)
    (BoolB2c8.partCIG env hnext hlo hc)
    (BusBalBC.errG env _ _ _ Verifier.Bus.VerifyBusBalance.tmpl_eq (by decide))
    (BusBalBS.okBS env _ _ _ Verifier.Bus.VerifyBusBalance.tmpl_eq (by decide))
    (BusBalBS.finBS env _ _ _ Verifier.Bus.VerifyBusBalance.tmpl_eq (by decide))

/-- **Its heap use**: `NEXT` at most `bbB` (below `2^30`, `BusBalB.bbB_lt`) higher. -/
theorem verifyBusBalanceWS :
    HoldsT env (liftProg fns) Idx.Verifier.Bus.VerifyBusBalance Needs.Verifier.Bus.VerifyBusBalance
      (BusBalB.PreB env)
      (fun regs m r' m' => BusBalBS.PostBS env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + BusBalB.bbB)
      BusBalT.Out :=
  BusBalBS.withinS (verifyBusBalanceBS env hnext hlo hd hc hdiv hfd hfe hfv)
    fun hE => verifyBusBalanceBS (env.lowerHeap hE) hnext hlo hd hc hdiv hfd hfe hfv

/-- **`verify_bus_balance`'s functional contract with no abort, its claims apart from their buffer**, at the image:
    `BusBalBS.FnTS`. -/
theorem verifyBusBalanceFS (hend : env.heapEnd = 0x78000000#64) (hhi : env.staticHi = env.nextAddr)
    (hz : DataRef.InData env [(Verifier.Bus.VerifyBusBalance.link.d_c96_2ea9ab91,
      Verifier.Bus.VerifyBusBalance.d_c96_2ea9ab91_words)])
    (hw : DataRef.InData env [(Verifier.Bus.VerifyBusBalance.link.d_c16_4cbbd8ca,
      Verifier.Bus.VerifyBusBalance.d_c16_4cbbd8ca_words)]) :
    BusBalBS.FnTS env (liftProg fns) Idx.Verifier.Bus.VerifyBusBalance Needs.Verifier.Bus.VerifyBusBalance :=
  BusBalBS.fnTS (verifyBusBalanceBS env hnext hlo hd hc hdiv hfd hfe hfv)
    (BusP8P6g.verifyBusBalanceF env hnext hend hhi hd hc hdiv hfe hfv hz hw hfd)

end

end Rv64mc.Table.BusP8P10a

/-- info: 'Rv64mc.Table.BusP8P10a.partAIS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BusP8P10a.partAIS

/-- info: 'Rv64mc.Table.BusP8P10a.verifyBusBalanceBS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BusP8P10a.verifyBusBalanceBS

/-- info: 'Rv64mc.Table.BusP8P10a.verifyBusBalanceWS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BusP8P10a.verifyBusBalanceWS

/-- info: 'Rv64mc.Table.BusP8P10a.verifyBusBalanceFS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BusP8P10a.verifyBusBalanceFS
