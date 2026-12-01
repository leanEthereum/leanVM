/-
  Rv64mc.Table.BusP8P6e

  `GenericShunt::next` over `next_scalars` (function 171) at the image (`liftProg Gen.fns`): its functional total
  theorem (`Proof/Bus/ShuntScalarsW.total`) at its index with the generated link and the stack `Gen.Needs` gives,
  over `next_scalars`' total theorem (`Table/TranscriptT4.nextScalars`) and its partial one with the error's payload
  (`Table/TranscriptP8P6e.nextScalarsE`), and the windowed partial contract from it by `ofT`. Left as hypotheses:
  `keccak_f`'s constant tables (`HashT.KeccakTables`) and the allocator's two facts (`NEXT`'s data reference and the
  heap's end), environment facts.

  ## Main results

  * `shuntScalarsF`, `shuntScalarsW`
-/

import Rv64mc.Table.BusT7d
import Rv64mc.Table.TranscriptP8P6e
import Rv64mc.Proof.Bus.ShuntScalarsW

namespace Rv64mc.Table.BusP8P6e

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Bus

variable (env : Env) (hd : HashT.KeccakTables env)
  (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
  (hend : env.heapEnd = 0x78000000#64)
include hd hnext hend

/-- `GenericShunt::next` over `next_scalars` (171): one step of `Model.TM.nextScalars`, total. -/
theorem shuntScalarsF :
    ShuntScalarsW.FnT env (liftProg fns) Idx.Core.Iter.Adapters.GenericShuntMapRangeUsizH358d5da0.AsIterator.Next
      Needs.Core.Iter.Adapters.GenericShuntMapRangeUsizH358d5da0.AsIterator.Next :=
  ShuntScalarsW.total env _ _ _ Core.Iter.Adapters.GenericShuntMapRangeUsizH358d5da0.AsIterator.Next.tmpl_eq
    Core.Iter.Adapters.GenericShuntMapRangeUsizH358d5da0.AsIterator.Next.wf (by decide)
    (TranscriptT4.nextScalars env hd hnext hend) (TranscriptP8P6e.nextScalarsE env hd hnext hend)

/-- Its windowed partial contract. -/
theorem shuntScalarsW :
    ShuntScalarsW.specW env (liftProg fns) Idx.Core.Iter.Adapters.GenericShuntMapRangeUsizH358d5da0.AsIterator.Next
      Needs.Core.Iter.Adapters.GenericShuntMapRangeUsizH358d5da0.AsIterator.Next :=
  ShuntScalarsW.ofT (shuntScalarsF env hd hnext hend)

end Rv64mc.Table.BusP8P6e

/-- info: 'Rv64mc.Table.BusP8P6e.shuntScalarsF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BusP8P6e.shuntScalarsF

/-- info: 'Rv64mc.Table.BusP8P6e.shuntScalarsW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BusP8P6e.shuntScalarsW
