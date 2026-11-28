/-
  Rv64mc.Table.RuntimeP8P1

  `compiler_builtins`' `memcpy` and `memmove` at the image (`liftProg Gen.fns`), proved (`Proof/Runtime/Memcpy.lean`,
  `Memmove.lean`), with their C wrappers, and the runtime's class-A theorems that took `memcpy` as a hypothesis,
  re-instantiated with it: `finish_grow`, and through it `grow_amortized`, `do_reserve_and_handle` and every
  `grow_one`. Beside the old ones in `Table/Runtime.lean`, which keep their hypotheses. `memset` and its C wrapper
  against its corrected contract `MemsetSpecO` (`Spec/Runtime/MemsetOwned.lean`: the destination owned). Left:
  `alloc`'s two facts about the image (`hnext`, `hend`), which `Final/EnvFacts.lean` discharges at `Rv64mc.env`.

  ## Main results

  * `builtinMemcpy`, `memcpy`, `builtinMemmove`, `memmove`, `builtinMemset`, `memset`
  * `finishGrow`, `growAmortized`, `doReserve`, `growOne_*`
-/

import Rv64mc.Table.Runtime
import Rv64mc.Proof.Runtime.Memcpy
import Rv64mc.Gen.Tmpl.CompilerBuiltins.Mem.Memcpy
import Rv64mc.Proof.Runtime.Memset
import Rv64mc.Proof.Runtime.Memmove

namespace Rv64mc.Table.RuntimeP8P1

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Spec.Runtime

variable (env : Env)

/-- **`compiler_builtins`' `memcpy` at the image** (function 223). -/
theorem builtinMemcpy :
    MemcpySpec env (liftProg fns) Idx.CompilerBuiltins.Mem.Memcpy Needs.CompilerBuiltins.Mem.Memcpy :=
  Holds.mono_need (Proof.Runtime.Memcpy.ok CompilerBuiltins.Mem.Memcpy.tmpl_eq) (by decide)

/-- **The C wrapper `memcpy` at the image** (function 227). -/
theorem memcpy : MemcpySpec env (liftProg fns) Idx.Memcpy Needs.Memcpy :=
  Table.Runtime.memcpy env (builtinMemcpy env)

/-- **`compiler_builtins`' `memset` at the image** (function 224), against the corrected `MemsetSpecO`. -/
theorem builtinMemset :
    MemsetSpecO env (liftProg fns) Idx.CompilerBuiltins.Mem.Memset Needs.CompilerBuiltins.Mem.Memset :=
  Holds.mono_need (Proof.Runtime.Memset.ok _ _ _ CompilerBuiltins.Mem.Memset.tmpl_eq) (Nat.zero_le _)

/-- **The C wrapper `memset` at the image** (function 229), against `MemsetSpecO`. -/
theorem memset : MemsetSpecO env (liftProg fns) Idx.Memset Needs.Memset :=
  Proof.Runtime.Memset.wrapper_ok Memset.link Memset.tmpl_eq Memset.wf (builtinMemset env)

/-- **`compiler_builtins`' `memmove` at the image** (function 225). -/
theorem builtinMemmove :
    MemmoveSpec env (liftProg fns) Idx.CompilerBuiltins.Mem.Memmove Needs.CompilerBuiltins.Mem.Memmove :=
  Holds.mono_need (Proof.Runtime.Memmove.ok CompilerBuiltins.Mem.Memmove.tmpl_eq) (by decide)

/-- **The C wrapper `memmove` at the image** (function 228). -/
theorem memmove : MemmoveSpec env (liftProg fns) Idx.Memmove Needs.Memmove :=
  Table.Runtime.memmove env (builtinMemmove env)

section
variable (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
  (hend : env.heapEnd = 0x78000000#64)
include hnext hend

/-- Function 41 at the image (`Table.Runtime.finishGrow`), with `memcpy` proved. -/
theorem finishGrow :
    FinishGrowSpec env (liftProg fns) Idx.Alloc.RawVec.RawVecInner.FinishGrow
      Needs.Alloc.RawVec.RawVecInner.FinishGrow :=
  Table.Runtime.finishGrow env hnext hend (builtinMemcpy env)

/-- Function 40 at the image (`Table.Runtime.growAmortized`), with `memcpy` proved. -/
theorem growAmortized :
    GrowAmortizedSpec env (liftProg fns) Idx.Alloc.RawVec.RawVecInner.GrowAmortized
      Needs.Alloc.RawVec.RawVecInner.GrowAmortized :=
  Table.Runtime.growAmortized env (finishGrow env hnext hend)

/-- Function 62 at the image (`Table.Runtime.growOne_columnClaim`), with `memcpy` proved. -/
theorem growOne_columnClaim :
    GrowOneSpec env Layouts.ColumnClaim.byteAlign Layouts.ColumnClaim.byteSize (liftProg fns)
      Idx.Alloc.RawVec.RawVecColumnClaim.GrowOne Needs.Alloc.RawVec.RawVecColumnClaim.GrowOne :=
  Table.Runtime.growOne_columnClaim env (finishGrow env hnext hend)

/-- Function 91 at the image (`Table.Runtime.growOne_e`), with `memcpy` proved. -/
theorem growOne_e :
    GrowOneSpec env Layouts.E.byteAlign Layouts.E.byteSize (liftProg fns) Idx.Alloc.RawVec.RawVecE.GrowOne
      Needs.Alloc.RawVec.RawVecE.GrowOne :=
  Table.Runtime.growOne_e env (finishGrow env hnext hend)

/-- Function 92 at the image (`Table.Runtime.growOne_foldRound`), with `memcpy` proved. -/
theorem growOne_foldRound :
    GrowOneSpec env Layouts.FoldRound.byteAlign Layouts.FoldRound.byteSize (liftProg fns)
      Idx.Alloc.RawVec.RawVecFoldRound.GrowOne Needs.Alloc.RawVec.RawVecFoldRound.GrowOne :=
  Table.Runtime.growOne_foldRound env (finishGrow env hnext hend)

/-- Function 81 at the image (`Table.Runtime.growOne_gluedClaim`), with `memcpy` proved. -/
theorem growOne_gluedClaim :
    GrowOneSpec env Layouts.GluedClaim.byteAlign Layouts.GluedClaim.byteSize (liftProg fns)
      Idx.Alloc.RawVec.RawVecGluedClaim.GrowOne Needs.Alloc.RawVec.RawVecGluedClaim.GrowOne :=
  Table.Runtime.growOne_gluedClaim env (finishGrow env hnext hend)

/-- Function 118 at the image (`Table.Runtime.growOne_k`), with `memcpy` proved. -/
theorem growOne_k :
    GrowOneSpec env Layouts.K.byteAlign Layouts.K.byteSize (liftProg fns) Idx.Alloc.RawVec.RawVecK.GrowOne
      Needs.Alloc.RawVec.RawVecK.GrowOne :=
  Table.Runtime.growOne_k env (finishGrow env hnext hend)

/-- Function 221 at the image (`Table.Runtime.growOne_kVecU16`), with `memcpy` proved. -/
theorem growOne_kVecU16 :
    GrowOneSpec env Layouts.KVecU16.byteAlign Layouts.KVecU16.byteSize (liftProg fns)
      Idx.Alloc.RawVec.RawVecTKVecU16E.GrowOne Needs.Alloc.RawVec.RawVecTKVecU16E.GrowOne :=
  Table.Runtime.growOne_kVecU16 env (finishGrow env hnext hend)

/-- Function 65 at the image (`Table.Runtime.growOne_stackClaim`), with `memcpy` proved. -/
theorem growOne_stackClaim :
    GrowOneSpec env Layouts.StackClaim.byteAlign Layouts.StackClaim.byteSize (liftProg fns)
      Idx.Alloc.RawVec.RawVecTStackWeightEE.GrowOne Needs.Alloc.RawVec.RawVecTStackWeightEE.GrowOne :=
  Table.Runtime.growOne_stackClaim env (finishGrow env hnext hend)

/-- Function 147 at the image (`Table.Runtime.growOne_vecEVecE`), with `memcpy` proved. -/
theorem growOne_vecEVecE :
    GrowOneSpec env Layouts.VecEVecE.byteAlign Layouts.VecEVecE.byteSize (liftProg fns)
      Idx.Alloc.RawVec.RawVecTVecEVecEE.GrowOne Needs.Alloc.RawVec.RawVecTVecEVecEE.GrowOne :=
  Table.Runtime.growOne_vecEVecE env (finishGrow env hnext hend)

/-- Function 166 at the image (`Table.Runtime.growOne_vecUsizeE`), with `memcpy` proved. -/
theorem growOne_vecUsizeE :
    GrowOneSpec env Layouts.VecUsizeE.byteAlign Layouts.VecUsizeE.byteSize (liftProg fns)
      Idx.Alloc.RawVec.RawVecTVecUsizeEE.GrowOne Needs.Alloc.RawVec.RawVecTVecUsizeEE.GrowOne :=
  Table.Runtime.growOne_vecUsizeE env (finishGrow env hnext hend)

/-- Function 222 at the image (`Table.Runtime.growOne_u16`), with `memcpy` proved. -/
theorem growOne_u16 :
    GrowOneSpec env 2 2 (liftProg fns) Idx.Alloc.RawVec.RawVecU16.GrowOne Needs.Alloc.RawVec.RawVecU16.GrowOne :=
  Table.Runtime.growOne_u16 env (finishGrow env hnext hend)

/-- Function 125 at the image (`Table.Runtime.growOne_u64`), with `memcpy` proved. -/
theorem growOne_u64 :
    GrowOneSpec env 8 8 (liftProg fns) Idx.Alloc.RawVec.RawVecU64.GrowOne Needs.Alloc.RawVec.RawVecU64.GrowOne :=
  Table.Runtime.growOne_u64 env (finishGrow env hnext hend)

/-- Function 129 at the image (`Table.Runtime.growOne_usize`), with `memcpy` proved. -/
theorem growOne_usize :
    GrowOneSpec env 8 8 (liftProg fns) Idx.Alloc.RawVec.RawVecUsize.GrowOne Needs.Alloc.RawVec.RawVecUsize.GrowOne :=
  Table.Runtime.growOne_usize env (finishGrow env hnext hend)

/-- Function 201 at the image (`Table.Runtime.growOne_vecForm`), with `memcpy` proved. -/
theorem growOne_vecForm :
    GrowOneSpec env Layouts.Vec.byteAlign Layouts.Vec.byteSize (liftProg fns) Idx.Alloc.RawVec.RawVecVecForm.GrowOne
      Needs.Alloc.RawVec.RawVecVecForm.GrowOne :=
  Table.Runtime.growOne_vecForm env (finishGrow env hnext hend)

/-- Function 39 at the image (`Table.Runtime.doReserve`), with `memcpy` proved. -/
theorem doReserve :
    DoReserveSpec env (liftProg fns) Idx.Alloc.RawVec.RawVecInnerAny.Reserve.DoReserveAndHandleGlobal
      Needs.Alloc.RawVec.RawVecInnerAny.Reserve.DoReserveAndHandleGlobal :=
  Table.Runtime.doReserve env (finishGrow env hnext hend)

end

end Rv64mc.Table.RuntimeP8P1

/-- info: 'Rv64mc.Table.RuntimeP8P1.builtinMemcpy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.RuntimeP8P1.builtinMemcpy

/-- info: 'Rv64mc.Table.RuntimeP8P1.memcpy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.RuntimeP8P1.memcpy

/-- info: 'Rv64mc.Table.RuntimeP8P1.finishGrow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.RuntimeP8P1.finishGrow

/-- info: 'Rv64mc.Table.RuntimeP8P1.growAmortized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.RuntimeP8P1.growAmortized

/-- info: 'Rv64mc.Table.RuntimeP8P1.growOne_columnClaim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.RuntimeP8P1.growOne_columnClaim

/-- info: 'Rv64mc.Table.RuntimeP8P1.growOne_e' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.RuntimeP8P1.growOne_e

/-- info: 'Rv64mc.Table.RuntimeP8P1.growOne_foldRound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.RuntimeP8P1.growOne_foldRound

/-- info: 'Rv64mc.Table.RuntimeP8P1.growOne_gluedClaim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.RuntimeP8P1.growOne_gluedClaim

/-- info: 'Rv64mc.Table.RuntimeP8P1.growOne_k' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.RuntimeP8P1.growOne_k

/-- info: 'Rv64mc.Table.RuntimeP8P1.growOne_kVecU16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.RuntimeP8P1.growOne_kVecU16

/-- info: 'Rv64mc.Table.RuntimeP8P1.growOne_stackClaim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.RuntimeP8P1.growOne_stackClaim

/-- info: 'Rv64mc.Table.RuntimeP8P1.growOne_vecEVecE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.RuntimeP8P1.growOne_vecEVecE

/-- info: 'Rv64mc.Table.RuntimeP8P1.growOne_vecUsizeE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.RuntimeP8P1.growOne_vecUsizeE

/-- info: 'Rv64mc.Table.RuntimeP8P1.growOne_u16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.RuntimeP8P1.growOne_u16

/-- info: 'Rv64mc.Table.RuntimeP8P1.growOne_u64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.RuntimeP8P1.growOne_u64

/-- info: 'Rv64mc.Table.RuntimeP8P1.growOne_usize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.RuntimeP8P1.growOne_usize

/-- info: 'Rv64mc.Table.RuntimeP8P1.growOne_vecForm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.RuntimeP8P1.growOne_vecForm

/-- info: 'Rv64mc.Table.RuntimeP8P1.doReserve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.RuntimeP8P1.doReserve

/-- info: 'Rv64mc.Table.RuntimeP8P1.builtinMemset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.RuntimeP8P1.builtinMemset

/-- info: 'Rv64mc.Table.RuntimeP8P1.memset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.RuntimeP8P1.memset

/-- info: 'Rv64mc.Table.RuntimeP8P1.builtinMemmove' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.RuntimeP8P1.builtinMemmove

/-- info: 'Rv64mc.Table.RuntimeP8P1.memmove' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.RuntimeP8P1.memmove
