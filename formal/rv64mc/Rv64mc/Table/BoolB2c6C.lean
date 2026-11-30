/-
  Rv64mc.Table.BoolB2c6C

  `verify_bus_balance` (48) with no abort at the image (track B2c batch 6), at a plain `env`:

  * `constBFE`: `constant` (162) with no abort, its value and the result's alignment (`LayoutLimbB.ConstBF`), at
    `env` through `Env.raise` (`BoolB1e10`'s `constBF_lower` at `e₀`);
  * `partCI`: the side loop (`BusBalB.PC.partC`) over its callees' no-abort `Table` theorems;
  * `verifyBusBalanceB`: `BusBalB.specB`, from `BoolB2c6B.specBOf` and `partCI`;
  * `verifyBusBalanceW`: its heap use, `NEXT` at most `bbB` higher (`BusBalB.PD.within`), with `bbB < 2^30`
    (`BusBalB.bbB_lt`).

  The open hypotheses are `BoolB2c6B.specBOf`'s: `hnext`, `hlo`, the keccak and clmul tables and four static-data
  words.

  ## Main results

  * `constBFE`, `partCI`, `verifyBusBalanceB`, `verifyBusBalanceW`
-/

import Rv64mc.Table.BoolB2c6B
import Rv64mc.Table.BoolB2c6
import Rv64mc.Table.BoolB2a2
import Rv64mc.Table.BoolB2c2F
import Rv64mc.Table.BoolB2c5
import Rv64mc.Table.BoolB1e10
import Rv64mc.Proof.Bus.BusBalB.PC

namespace Rv64mc.Table.BoolB2c6C

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Bus Rv64mc.Proof.Layout

section
variable (env : Env) (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
  (hlo : 0x78000000 ≤ env.staticLo.toNat)
include hnext hlo

/-- `constant` with no abort, its value and alignment, at `env`. -/
theorem constBFE : LayoutLimbB.ConstBF env (liftProg fns) Idx.Verifier.Layout.Constant := fun v =>
  HoldsT.of_heapEnd_le fun he => env.raise_lowerHeap hlo he ▸
    LayoutLimbB.constBF_lower (e₀ := env.raise hlo) (h := env.heapEnd) (by rw [Env.raise_heapEnd]; decide)
      (fun v => BoolB1e.constantW ((env.raise hlo).lowerHeap env.heapEnd) hnext v)
      (FormT6e.constantAl (env.raise hlo) hnext rfl) v

variable (hd : HashT.KeccakTables env) (hc : FieldT.ClmulTable env)
include hc

/-- **The side loop of `verify_bus_balance` with no abort**, at `env`. -/
theorem partCI :
    BusBalB.PartC env (liftProg fns) Idx.Verifier.Bus.VerifyBusBalance Needs.Verifier.Bus.VerifyBusBalance :=
  BusBalB.PC.partC env _ _ Verifier.Bus.VerifyBusBalance.link Verifier.Bus.VerifyBusBalance.tmpl_eq
    Verifier.Bus.VerifyBusBalance.wf (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (BoolB1a.allocW env hnext) (BoolB1a.reserveEW env hnext) (BoolB2a2.eqAboveSafeW env hc hnext)
    (BoolB1b.dotSliceW env hc) (constBFE env hnext hlo) (BoolB2c6.addScaledBGE env hnext hlo hc)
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

/-- **`verify_bus_balance` never aborts** at the image: `BusBalB.specB`. -/
theorem verifyBusBalanceB :
    BusBalB.specB env (liftProg fns) Idx.Verifier.Bus.VerifyBusBalance Needs.Verifier.Bus.VerifyBusBalance :=
  BoolB2c6B.specBOf env hnext hlo hd hc hdiv hfd hfe hfv (partCI env hnext hlo hc)

/-- **Its heap use**: `NEXT` at most `bbB` (below `2^30`, `BusBalB.bbB_lt`) higher. -/
theorem verifyBusBalanceW :
    HoldsT env (liftProg fns) Idx.Verifier.Bus.VerifyBusBalance Needs.Verifier.Bus.VerifyBusBalance
      (BusBalB.PreB env)
      (fun regs m r' m' => BusBalB.PostB env regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + BusBalB.bbB)
      BusBalT.Out :=
  BusBalB.PD.within (verifyBusBalanceB env hnext hlo hd hc hdiv hfd hfe hfv)
    fun hE => verifyBusBalanceB (env.lowerHeap hE) hnext hlo hd hc hdiv hfd hfe hfv

end

end Rv64mc.Table.BoolB2c6C

/-- info: 'Rv64mc.Table.BoolB2c6C.partCI' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB2c6C.partCI

/-- info: 'Rv64mc.Table.BoolB2c6C.verifyBusBalanceB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB2c6C.verifyBusBalanceB

/-- info: 'Rv64mc.Table.BoolB2c6C.verifyBusBalanceW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB2c6C.verifyBusBalanceW

/-- info: 'Rv64mc.Table.BoolB2c6C.constBFE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB2c6C.constBFE
