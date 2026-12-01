/-
  Rv64mc.Table.BoolB2c3N

  `MainSpecB`'s second contracts of wave 8's track B2c, batch 3, at the image (`liftProg Gen.fns`), each over every
  `env` with `keccak_f`'s tables (`hd`) and `NEXT`'s data reference (`hnext`), none reading the heap's end:

  * `nextScalarsBE`: `Transcript::next_scalars` (44) with no abort, an `Ok` vector of at most `count` elements and an
    `Err`'s error word not `usize::MAX` (`NextScalarsBE.specBE`), with `BoolB1c4.nextScalarsBL`'s callees.
  * `shuntScalarsBR`, `shuntScalarsWR`: the `GenericShunt` over `verify_gkr_grand_products`' `next_scalars` closure
    (171) with no abort, its vector at most `shuntCount` long and, where it stops early, an error in its residual
    (`ShuntScalarsBR.specBR`, the slot apart from the residual), from `nextScalarsBE`; heap use `shuntBudget`.

  ## Main results

  * `nextScalarsBE`, `shuntScalarsBR`, `shuntScalarsWR`
-/

import Rv64mc.Table.BoolB1c4
import Rv64mc.Proof.Transcript.NextScalarsBE
import Rv64mc.Proof.Bus.ShuntScalarsBR

namespace Rv64mc.Table.BoolB2c3N

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof Rv64mc.Proof.Transcript

variable (env : Env) (hd : HashT.KeccakTables env)
  (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
include hd hnext

/-- **`Transcript::next_scalars` with no abort, its length bounded and an `Err`'s error not `Ok`'s niche**
    (function 44). -/
theorem nextScalarsBE :
    NextScalarsBE.specBE env (liftProg fns) Idx.Verifier.Transcript.Transcript.NextScalars
      Needs.Verifier.Transcript.Transcript.NextScalars :=
  NextScalarsBE.totalE env _ _ _ Verifier.Transcript.Transcript.NextScalars.tmpl_eq
    Verifier.Transcript.Transcript.NextScalars.wf (by decide) (by decide) (by decide) (by decide)
    (BoolB1c3.scalarsIterW env hd) (BoolB1a.allocW env hnext) (BoolB1a.reserveEW env hnext) (RuntimeT.handleError env)

/-- **The shunt over `next_scalars` with no abort, its vector's length bounded and an error in its residual where it
    stops early** (function 171). -/
theorem shuntScalarsBR :
    Bus.ShuntScalarsBR.specBR env (liftProg fns)
      Idx.Core.Iter.Adapters.GenericShuntMapRangeUsizH358d5da0.AsIterator.Next
      Needs.Core.Iter.Adapters.GenericShuntMapRangeUsizH358d5da0.AsIterator.Next :=
  Bus.ShuntScalarsBR.totalBR env _ _ _ Core.Iter.Adapters.GenericShuntMapRangeUsizH358d5da0.AsIterator.Next.tmpl_eq
    Core.Iter.Adapters.GenericShuntMapRangeUsizH358d5da0.AsIterator.Next.wf (by decide)
    (nextScalarsBE env hd hnext)

/-- `shuntScalarsBR` with its heap use `shuntBudget`. -/
theorem shuntScalarsWR :
    HoldsT env (liftProg fns) Idx.Core.Iter.Adapters.GenericShuntMapRangeUsizH358d5da0.AsIterator.Next
      Needs.Core.Iter.Adapters.GenericShuntMapRangeUsizH358d5da0.AsIterator.Next (Bus.ShuntScalarsBR.PreBR env)
      (fun r m r' m' => Bus.ShuntScalarsBR.PostBR env r m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + Bus.ShuntScalarsB.shuntBudget r m)
      Bus.ShuntScalarsT.OutT :=
  HoldsT.within (Pre := Bus.ShuntScalarsBR.PreBR) (shuntScalarsBR env hd hnext)
    (fun hE => shuntScalarsBR (env.lowerHeap hE) hd hnext) fun _ _ _ _ _ h hE => Bus.ShuntScalarsBR.preBR_lower h hE

end Rv64mc.Table.BoolB2c3N

/-- info: 'Rv64mc.Table.BoolB2c3N.nextScalarsBE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB2c3N.nextScalarsBE

/-- info: 'Rv64mc.Table.BoolB2c3N.shuntScalarsBR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB2c3N.shuntScalarsBR

/-- info: 'Rv64mc.Table.BoolB2c3N.shuntScalarsWR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB2c3N.shuntScalarsWR
