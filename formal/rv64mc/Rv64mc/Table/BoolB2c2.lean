/-
  Rv64mc.Table.BoolB2c2

  `MainSpecB`'s second contracts of wave 8's track B2c, batch 2, at the image (`liftProg Gen.fns`), each over every
  `env` with `keccak_f`'s tables (`hd`) and `NEXT`'s data reference (`hnext`), none reading the heap's end, with its
  heap use (`HoldsT.within`, `...WL`):

  * `shuntScalarsBL`, `shuntScalarsWL`: the `GenericShunt` over `verify_gkr_grand_products`' `next_scalars` closure
    (171) with no abort and, unless the slot holds `None`, its vector at most `shuntCount` long
    (`ShuntScalarsBL.specBL`), from `BoolB1c4.nextScalarsBL`; heap use `shuntBudget`.

  * `verifyGkrB`, `verifyGkrW`: `verify_gkr_grand_products` (152) with no abort (`GkrB.specB`), also over the clmul
    table (`hc`), `Scaled::new`'s divisor and `from_iter`'s bound (`hdiv`, `hfd`); heap use `gkBudget`.

  ## Main results

  * `shuntScalarsBL`, `shuntScalarsWL`, `verifyGkrB`, `verifyGkrW`
-/

import Rv64mc.Table.BoolB1c4
import Rv64mc.Proof.Bus.ShuntScalarsBL
import Rv64mc.Proof.Bus.GkrB
import Rv64mc.Table.BoolB1c
import Rv64mc.Table.BoolB1b3
import Rv64mc.Table.BoolB1a4
import Rv64mc.Table.BoolB1a
import Rv64mc.Table.BoolB2b4

namespace Rv64mc.Table.BoolB2c2

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof Rv64mc.Proof.Transcript

variable (env : Env) (hd : HashT.KeccakTables env)
  (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
include hd hnext

/-- **The shunt over `next_scalars` with no abort and its vector's length bounded** (function 171). -/
theorem shuntScalarsBL :
    Bus.ShuntScalarsBL.specBL env (liftProg fns)
      Idx.Core.Iter.Adapters.GenericShuntMapRangeUsizH358d5da0.AsIterator.Next
      Needs.Core.Iter.Adapters.GenericShuntMapRangeUsizH358d5da0.AsIterator.Next :=
  Bus.ShuntScalarsBL.totalBL env _ _ _ Core.Iter.Adapters.GenericShuntMapRangeUsizH358d5da0.AsIterator.Next.tmpl_eq
    Core.Iter.Adapters.GenericShuntMapRangeUsizH358d5da0.AsIterator.Next.wf (by decide)
    (BoolB1c4.nextScalarsBL env hd hnext)

theorem shuntScalarsWL :
    HoldsT env (liftProg fns) Idx.Core.Iter.Adapters.GenericShuntMapRangeUsizH358d5da0.AsIterator.Next
      Needs.Core.Iter.Adapters.GenericShuntMapRangeUsizH358d5da0.AsIterator.Next (Bus.ShuntScalarsB.PreB env)
      (fun r m r' m' => Bus.ShuntScalarsBL.PostBL env r m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + Bus.ShuntScalarsB.shuntBudget r m)
      Bus.ShuntScalarsT.OutT :=
  HoldsT.within (Pre := Bus.ShuntScalarsB.PreB) (shuntScalarsBL env hd hnext)
    (fun hE => shuntScalarsBL (env.lowerHeap hE) hd hnext) fun _ _ _ _ _ h hE => Bus.ShuntScalarsB.preB_lower h hE

section
variable (hc : FieldT.ClmulTable env)
  (hdiv : DataRef.InData env [(Verifier.Field.Scaled.New.link.d_c8_a4f5b9af,
    Verifier.Field.Scaled.New.d_c8_a4f5b9af_words)])
  (hfd : DataRef.InData env
    [(Alloc.Vec.SpecFromIterNested.VecOptionE.AsSpecFromIterNestedOptiH0c7a0891.FromIter.link.d_c8_131d94e1,
      Alloc.Vec.SpecFromIterNested.VecOptionE.AsSpecFromIterNestedOptiH0c7a0891.FromIter.d_c8_131d94e1_words)])
include hc hdiv hfd

/-- **`verify_gkr_grand_products` with no abort** (function 152). -/
theorem verifyGkrB :
    Bus.GkrB.specB env (liftProg fns) Idx.Verifier.Bus.VerifyGkrGrandProducts
      Needs.Verifier.Bus.VerifyGkrGrandProducts :=
  Bus.GkrB.totalB env _ _ _ Verifier.Bus.VerifyGkrGrandProducts.tmpl_eq Verifier.Bus.VerifyGkrGrandProducts.wf
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (BoolB1c.grindCheckW env hd) (BoolB1c.sampleW env hd) (BoolB1c4.polySafeW env hc)
    (BoolB1a4.fromIterOptionEW env hnext hfd) (BoolB1c4.sumcheckW env hd hnext hc) (shuntScalarsWL env hd hnext)
    (BoolB1a.allocW env hnext) (BoolB1a.reserveEW env hnext) (BoolB1c4.eMulW env hc) (BoolB2b4.gbW env)
    (BoolB1c.samplesW env hd hnext) (BoolB1b3.shuntEvalW env hnext hc hdiv) (BoolB1b3.concatVecEW env hnext)
    (BoolB1c.nextScalarW env hd)

/-- `verify_gkr_grand_products`' heap use: at most `gk depth`. -/
theorem verifyGkrW :
    HoldsT env (liftProg fns) Idx.Verifier.Bus.VerifyGkrGrandProducts Needs.Verifier.Bus.VerifyGkrGrandProducts
      (Bus.GkrB.PreB env)
      (fun r m r' m' => Bus.GkrB.PostB env r m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + Bus.GkrB.gkBudget r m) Bus.GkrT.Out :=
  HoldsT.within (Pre := Bus.GkrB.PreB) (verifyGkrB env hd hnext hc hdiv hfd)
    (fun hE => verifyGkrB (env.lowerHeap hE) hd hnext hc hdiv hfd) fun _ _ _ _ _ h hE => Bus.GkrB.preB_lower h hE

end

end Rv64mc.Table.BoolB2c2

/-- info: 'Rv64mc.Table.BoolB2c2.verifyGkrB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB2c2.verifyGkrB

/-- info: 'Rv64mc.Table.BoolB2c2.verifyGkrW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB2c2.verifyGkrW

/-- info: 'Rv64mc.Table.BoolB2c2.shuntScalarsBL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB2c2.shuntScalarsBL

/-- info: 'Rv64mc.Table.BoolB2c2.shuntScalarsWL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB2c2.shuntScalarsWL
