/-
  Rv64mc.Table.AllocP8P1

  `Vec<T>::reserve`'s partial contract (`ReserveSpec`) at the image for each `T` the image keeps, from its proof
  (`Proof/Runtime/Reserve.lean`) and `do_reserve_and_handle`'s instance with `memcpy` proved
  (`Table/RuntimeP8P1.doReserve`); both instances of `try_allocate_in` (`Proof/Runtime/TryAllocateIn.lean`), the
  verifier's over `memset`'s corrected contract. Left: `alloc`'s two facts about the image (`hnext`, `hend`).

  ## Main results

  * `reserveE`, `reserveOptionE`, `reserveK`, `reserveU8`, `reserveForm`, `reserveUsize`, `reserveBusBlock`
  * `tryAllocateInRv64`, `tryAllocateIn`
-/

import Rv64mc.Table.RuntimeP8P1
import Rv64mc.Proof.Runtime.Reserve
import Rv64mc.Proof.Runtime.TryAllocateIn

namespace Rv64mc.Table.AllocP8P1

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Spec.Runtime Rv64mc.Proof.Runtime

variable (env : Env) (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
  (hend : env.heapEnd = 0x78000000#64)
include hnext hend

/-- **`Vec<T>::reserve` at the image** (function 38). -/
theorem reserveE :
    ReserveSpec env 8 16 (liftProg fns) Idx.Alloc.Vec.VecE.Reserve Needs.Alloc.Vec.VecE.Reserve :=
  Reserve.e_ok Alloc.Vec.VecE.Reserve.link Alloc.Vec.VecE.Reserve.tmpl_eq Alloc.Vec.VecE.Reserve.wf
    (RuntimeP8P1.doReserve env hnext hend)

/-- **`Vec<T>::reserve` at the image** (function 115). -/
theorem reserveOptionE :
    ReserveSpec env 8 24 (liftProg fns) Idx.Alloc.Vec.VecOptionE.Reserve Needs.Alloc.Vec.VecOptionE.Reserve :=
  Reserve.optionE_ok Alloc.Vec.VecOptionE.Reserve.link Alloc.Vec.VecOptionE.Reserve.tmpl_eq
    Alloc.Vec.VecOptionE.Reserve.wf
    (RuntimeP8P1.doReserve env hnext hend)

/-- **`Vec<T>::reserve` at the image** (function 117). -/
theorem reserveK :
    ReserveSpec env 8 8 (liftProg fns) Idx.Alloc.Vec.VecK.Reserve Needs.Alloc.Vec.VecK.Reserve :=
  Reserve.k_ok Alloc.Vec.VecK.Reserve.link Alloc.Vec.VecK.Reserve.tmpl_eq Alloc.Vec.VecK.Reserve.wf
    (RuntimeP8P1.doReserve env hnext hend)

/-- **`Vec<T>::reserve` at the image** (function 124). -/
theorem reserveU8 :
    ReserveSpec env 1 1 (liftProg fns) Idx.Alloc.Vec.VecU8.Reserve Needs.Alloc.Vec.VecU8.Reserve :=
  Reserve.u8_ok Alloc.Vec.VecU8.Reserve.link Alloc.Vec.VecU8.Reserve.tmpl_eq Alloc.Vec.VecU8.Reserve.wf
    (RuntimeP8P1.doReserve env hnext hend)

/-- **`Vec<T>::reserve` at the image** (function 169). -/
theorem reserveForm :
    ReserveSpec env 8 24 (liftProg fns) Idx.Alloc.Vec.VecForm.Reserve Needs.Alloc.Vec.VecForm.Reserve :=
  Reserve.form_ok Alloc.Vec.VecForm.Reserve.link Alloc.Vec.VecForm.Reserve.tmpl_eq Alloc.Vec.VecForm.Reserve.wf
    (RuntimeP8P1.doReserve env hnext hend)

/-- **`Vec<T>::reserve` at the image** (function 173). -/
theorem reserveUsize :
    ReserveSpec env 8 8 (liftProg fns) Idx.Alloc.Vec.VecUsize.Reserve Needs.Alloc.Vec.VecUsize.Reserve :=
  Reserve.usize_ok Alloc.Vec.VecUsize.Reserve.link Alloc.Vec.VecUsize.Reserve.tmpl_eq Alloc.Vec.VecUsize.Reserve.wf
    (RuntimeP8P1.doReserve env hnext hend)

/-- **`Vec<T>::reserve` at the image** (function 178). -/
theorem reserveBusBlock :
    ReserveSpec env 8 48 (liftProg fns) Idx.Alloc.Vec.VecBusBlock.Reserve Needs.Alloc.Vec.VecBusBlock.Reserve :=
  Reserve.busBlock_ok Alloc.Vec.VecBusBlock.Reserve.link Alloc.Vec.VecBusBlock.Reserve.tmpl_eq
    Alloc.Vec.VecBusBlock.Reserve.wf
    (RuntimeP8P1.doReserve env hnext hend)

/-- **The guest crate's `try_allocate_in` at the image** (function 3). -/
theorem tryAllocateInRv64 :
    TryAllocRv64Spec env (liftProg fns) Idx.Alloc.RawVec.RawVecInner.TryAllocateInInVerifierRv64
      Needs.Alloc.RawVec.RawVecInner.TryAllocateInInVerifierRv64 :=
  TryAllocateIn.rv64_ok env _ _ Alloc.RawVec.RawVecInner.TryAllocateInInVerifierRv64.link
    Alloc.RawVec.RawVecInner.TryAllocateInInVerifierRv64.tmpl_eq Alloc.RawVec.RawVecInner.TryAllocateInInVerifierRv64.wf
    (by decide) (Table.Runtime.alloc env hnext hend)

/-- **The verifier's `try_allocate_in` at the image** (function 37). -/
theorem tryAllocateIn :
    TryAllocSpec env (liftProg fns) Idx.Alloc.RawVec.RawVecInner.TryAllocateInInVerifier
      Needs.Alloc.RawVec.RawVecInner.TryAllocateInInVerifier :=
  TryAllocateIn.ok env _ _ Alloc.RawVec.RawVecInner.TryAllocateInInVerifier.link
    Alloc.RawVec.RawVecInner.TryAllocateInInVerifier.tmpl_eq Alloc.RawVec.RawVecInner.TryAllocateInInVerifier.wf
    (by decide) (by decide) (Table.Runtime.alloc env hnext hend) (RuntimeP8P1.memset env)

end Rv64mc.Table.AllocP8P1

/-- info: 'Rv64mc.Table.AllocP8P1.reserveE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.AllocP8P1.reserveE

/-- info: 'Rv64mc.Table.AllocP8P1.reserveOptionE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.AllocP8P1.reserveOptionE

/-- info: 'Rv64mc.Table.AllocP8P1.reserveK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.AllocP8P1.reserveK

/-- info: 'Rv64mc.Table.AllocP8P1.reserveU8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.AllocP8P1.reserveU8

/-- info: 'Rv64mc.Table.AllocP8P1.reserveForm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.AllocP8P1.reserveForm

/-- info: 'Rv64mc.Table.AllocP8P1.reserveUsize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.AllocP8P1.reserveUsize

/-- info: 'Rv64mc.Table.AllocP8P1.reserveBusBlock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.AllocP8P1.reserveBusBlock

/-- info: 'Rv64mc.Table.AllocP8P1.tryAllocateInRv64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.AllocP8P1.tryAllocateInRv64

/-- info: 'Rv64mc.Table.AllocP8P1.tryAllocateIn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.AllocP8P1.tryAllocateIn
