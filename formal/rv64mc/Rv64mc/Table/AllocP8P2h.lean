/-
  Rv64mc.Table.AllocP8P2h

  `Vec<E>::reserve` (function 38) at the image against its corrected contract `ReserveSpecA`
  (`Spec/Runtime/VecReserveAligned.lean`: the grown block 8-aligned), with the growth chain's aligned contracts
  (`Proof/Runtime/ReserveA/`): `finish_grow` over `alloc` and `memcpy` (`Table/RuntimeP8P1.builtinMemcpy`),
  `grow_amortized`, `do_reserve_and_handle`. Left: `alloc`'s two facts about the image (`hnext`, `hend`).

  ## Main results

  * `finishGrowA`, `growAmortizedA`, `doReserveA`, `reserveEA`
-/

import Rv64mc.Table.RuntimeP8P1
import Rv64mc.Proof.Runtime.ReserveA.FinishGrow
import Rv64mc.Proof.Runtime.ReserveA.GrowAmortized
import Rv64mc.Proof.Runtime.ReserveA.DoReserve
import Rv64mc.Proof.Runtime.ReserveA.Reserve

namespace Rv64mc.Table.AllocP8P2h

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Spec.Runtime Rv64mc.Proof.Runtime

variable (env : Env) (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
  (hend : env.heapEnd = 0x78000000#64)
include hnext hend

/-- **`finish_grow` at the image** (function 41), the new block aligned. -/
theorem finishGrowA :
    FinishGrowSpecA env (liftProg fns) Idx.Alloc.RawVec.RawVecInner.FinishGrow
      Needs.Alloc.RawVec.RawVecInner.FinishGrow :=
  ReserveA.FinishGrow.ok env _ _ Alloc.RawVec.RawVecInner.FinishGrow.link Alloc.RawVec.RawVecInner.FinishGrow.tmpl_eq
    Alloc.RawVec.RawVecInner.FinishGrow.wf (by decide) (by decide) (Table.Runtime.alloc env hnext hend)
    (Table.Runtime.memcpy env (RuntimeP8P1.builtinMemcpy env))

/-- **`grow_amortized` at the image** (function 40), the new block aligned. -/
theorem growAmortizedA :
    GrowAmortizedSpecA env (liftProg fns) Idx.Alloc.RawVec.RawVecInner.GrowAmortized
      Needs.Alloc.RawVec.RawVecInner.GrowAmortized :=
  ReserveA.GrowAmortized.ok Alloc.RawVec.RawVecInner.GrowAmortized.tmpl_eq Alloc.RawVec.RawVecInner.GrowAmortized.wf
    (finishGrowA env hnext hend)

/-- **`do_reserve_and_handle` at the image** (function 39), the new block aligned. -/
theorem doReserveA :
    DoReserveSpecA env (liftProg fns) Idx.Alloc.RawVec.RawVecInnerAny.Reserve.DoReserveAndHandleGlobal
      Needs.Alloc.RawVec.RawVecInnerAny.Reserve.DoReserveAndHandleGlobal :=
  ReserveA.DoReserve.ok env _ _ Alloc.RawVec.RawVecInnerAny.Reserve.DoReserveAndHandleGlobal.link
    Alloc.RawVec.RawVecInnerAny.Reserve.DoReserveAndHandleGlobal.tmpl_eq
    Alloc.RawVec.RawVecInnerAny.Reserve.DoReserveAndHandleGlobal.wf (by decide) (growAmortizedA env hnext hend)
    ((Table.Runtime.handleError env).mono_need (by decide))

/-- **`Vec<E>::reserve` at the image** (function 38), the grown block aligned. -/
theorem reserveEA :
    ReserveSpecA env 8 16 (liftProg fns) Idx.Alloc.Vec.VecE.Reserve Needs.Alloc.Vec.VecE.Reserve :=
  ReserveA.Reserve.e_ok Alloc.Vec.VecE.Reserve.link Alloc.Vec.VecE.Reserve.tmpl_eq Alloc.Vec.VecE.Reserve.wf
    (doReserveA env hnext hend)

end Rv64mc.Table.AllocP8P2h

/-- info: 'Rv64mc.Table.AllocP8P2h.finishGrowA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.AllocP8P2h.finishGrowA

/-- info: 'Rv64mc.Table.AllocP8P2h.growAmortizedA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.AllocP8P2h.growAmortizedA

/-- info: 'Rv64mc.Table.AllocP8P2h.doReserveA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.AllocP8P2h.doReserveA

/-- info: 'Rv64mc.Table.AllocP8P2h.reserveEA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.AllocP8P2h.reserveEA
