/-
  Rv64mc.Table.BusT7d

  Wave 7, track T4's total contract of `verify_gkr_grand_products`' `GenericShunt` over `next_scalars` (171) at the
  image (`liftProg Gen.fns`): its total theorem at its index, with the generated link, the stack `Gen.Needs` gives
  (the bound over `next_scalars`' by `decide`), and `TranscriptT4.nextScalars`. Open: `env` and `keccak_f`'s tables
  (`HashT.KeccakTables`), environment facts.

  ## Main results

  * `shuntScalars`
-/

import Rv64mc.Table.TranscriptT4
import Rv64mc.Proof.Bus.ShuntScalarsT
import Rv64mc.Gen.Link.Core

namespace Rv64mc.Table.BusT7d

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Bus

variable (env : Env)

/-- `GenericShunt::next` over `next_scalars` (171). -/
theorem shuntScalars (hd : HashT.KeccakTables env)
    (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
    (hend : env.heapEnd = 0x78000000#64) :
    ShuntScalarsT.specT env (liftProg fns) Idx.Core.Iter.Adapters.GenericShuntMapRangeUsizH358d5da0.AsIterator.Next
      Needs.Core.Iter.Adapters.GenericShuntMapRangeUsizH358d5da0.AsIterator.Next :=
  ShuntScalarsT.total env _ _ _ Core.Iter.Adapters.GenericShuntMapRangeUsizH358d5da0.AsIterator.Next.tmpl_eq
    Core.Iter.Adapters.GenericShuntMapRangeUsizH358d5da0.AsIterator.Next.wf (by decide)
    (TranscriptT4.nextScalars env hd hnext hend)

end Rv64mc.Table.BusT7d

/-- info: 'Rv64mc.Table.BusT7d.shuntScalars' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BusT7d.shuntScalars
