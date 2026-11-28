/-
  Rv64mc.Table.BoolB1d3

  `MainSpecB`'s second contracts of wave 8's track B1d, third batch, at the image (`liftProg Gen.fns`), each over
  every `env` with `NEXT`'s data reference (`hnext`), with its heap use (`HoldsT.within`, `...W`):

  * the doubling grows `group_by_word`'s heap accounting needs (`GroupByWordGrowB`): `growAmortizedD`,
    `doReserveD`, `growOneU16D`, `growOneKVecU16D`, each a B1a contract with the new capacity at least twice the old;
  * `groupByWordB`, `groupByWordW`: `group_by_word` with no abort under `Fits` of `2000 N + 25000` and a block of at
    most `2^14` words, every group's count at most `N` and every position below `N`.

  ## Main results

  * `growAmortizedD`, `growAmortizedDW`, `doReserveD`, `doReserveDW`, `growOneU16D`, `growOneU16DW`,
    `growOneKVecU16D`, `growOneKVecU16DW`, `groupByWordB`, `groupByWordW`
-/

import Rv64mc.Table.BoolB1a
import Rv64mc.Proof.Bytecode.GroupByWordGrowB
import Rv64mc.Proof.Bytecode.GroupByWordTotalB
import Rv64mc.Table.BoolB1d
import Rv64mc.Table.RuntimeT

namespace Rv64mc.Table.BoolB1d3

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Runtime Rv64mc.Proof.Bytecode

variable (env : Env)

section
variable (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
include hnext

theorem growAmortizedD :
    GroupByWordGrowB.GrowAmortizedSpecD env (liftProg fns) Idx.Alloc.RawVec.RawVecInner.GrowAmortized
      Needs.Alloc.RawVec.RawVecInner.GrowAmortized :=
  GroupByWordGrowB.gaTotal Alloc.RawVec.RawVecInner.GrowAmortized.tmpl_eq Alloc.RawVec.RawVecInner.GrowAmortized.wf
    (BoolB1a.finishGrowB env hnext)

theorem growAmortizedDW :
    HoldsT env (liftProg fns) Idx.Alloc.RawVec.RawVecInner.GrowAmortized Needs.Alloc.RawVec.RawVecInner.GrowAmortized
      (GrowAmortizedB.GrowPreB env)
      (fun regs m r' m' => GroupByWordGrowB.GrowPostD env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + GrowAmortizedB.gaBudget regs m) Spec.Runtime.GrowOut :=
  GroupByWordGrowB.gaWithin (growAmortizedD env hnext) fun hE => growAmortizedD (env.lowerHeap hE) hnext

theorem doReserveD :
    GroupByWordGrowB.DoReserveSpecD env (liftProg fns) Idx.Alloc.RawVec.RawVecInnerAny.Reserve.DoReserveAndHandleGlobal
      Needs.Alloc.RawVec.RawVecInnerAny.Reserve.DoReserveAndHandleGlobal :=
  GroupByWordGrowB.drTotal env _ _ Alloc.RawVec.RawVecInnerAny.Reserve.DoReserveAndHandleGlobal.link
    Alloc.RawVec.RawVecInnerAny.Reserve.DoReserveAndHandleGlobal.tmpl_eq
    Alloc.RawVec.RawVecInnerAny.Reserve.DoReserveAndHandleGlobal.wf (by decide) (growAmortizedD env hnext)
    (HoldsT.mono_need (RuntimeT.handleError env) (by decide))

theorem doReserveDW :
    HoldsT env (liftProg fns) Idx.Alloc.RawVec.RawVecInnerAny.Reserve.DoReserveAndHandleGlobal
      Needs.Alloc.RawVec.RawVecInnerAny.Reserve.DoReserveAndHandleGlobal (GrowAmortizedB.GrowPreB env)
      (fun regs m r' m' => GroupByWordGrowB.DoReservePostD env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + GrowAmortizedB.gaBudget regs m) Spec.Runtime.GrowOut :=
  GroupByWordGrowB.drWithin (doReserveD env hnext) fun hE => doReserveD (env.lowerHeap hE) hnext

theorem growOneU16D :
    GroupByWordGrowB.GrowOneSpecD env 2 2 (liftProg fns)
      Idx.Alloc.RawVec.RawVecU16.GrowOne Needs.Alloc.RawVec.RawVecU16.GrowOne :=
  GroupByWordGrowB.u16_total Alloc.RawVec.RawVecU16.GrowOne.link Alloc.RawVec.RawVecU16.GrowOne.tmpl_eq
    Alloc.RawVec.RawVecU16.GrowOne.wf (growAmortizedD env hnext)
    (HoldsT.mono_need (RuntimeT.handleError env) (by decide))

theorem growOneU16DW :
    HoldsT env (liftProg fns) Idx.Alloc.RawVec.RawVecU16.GrowOne Needs.Alloc.RawVec.RawVecU16.GrowOne
      (GrowOneB.GrowOnePreB env 2 2)
      (fun regs m r' m' => GroupByWordGrowB.GrowOnePostD env 2 regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + GrowOneB.growOneBudget 2 regs m) Spec.Runtime.GrowOut :=
  GroupByWordGrowB.goWithin (growOneU16D env hnext) fun hE => growOneU16D (env.lowerHeap hE) hnext

theorem growOneKVecU16D :
    GroupByWordGrowB.GrowOneSpecD env Layouts.KVecU16.byteAlign Layouts.KVecU16.byteSize (liftProg fns)
      Idx.Alloc.RawVec.RawVecTKVecU16E.GrowOne Needs.Alloc.RawVec.RawVecTKVecU16E.GrowOne :=
  GroupByWordGrowB.kVecU16_total Alloc.RawVec.RawVecTKVecU16E.GrowOne.link
    Alloc.RawVec.RawVecTKVecU16E.GrowOne.tmpl_eq Alloc.RawVec.RawVecTKVecU16E.GrowOne.wf (growAmortizedD env hnext)
    (HoldsT.mono_need (RuntimeT.handleError env) (by decide))

theorem growOneKVecU16DW :
    HoldsT env (liftProg fns) Idx.Alloc.RawVec.RawVecTKVecU16E.GrowOne Needs.Alloc.RawVec.RawVecTKVecU16E.GrowOne
      (GrowOneB.GrowOnePreB env Layouts.KVecU16.byteAlign Layouts.KVecU16.byteSize)
      (fun regs m r' m' => GroupByWordGrowB.GrowOnePostD env Layouts.KVecU16.byteSize regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + GrowOneB.growOneBudget Layouts.KVecU16.byteSize regs m)
      Spec.Runtime.GrowOut :=
  GroupByWordGrowB.goWithin (growOneKVecU16D env hnext) fun hE => growOneKVecU16D (env.lowerHeap hE) hnext

theorem groupByWordB :
    GroupByWordB.SpecB env (liftProg fns) Idx.Verifier.Bytecode.GroupByWord Needs.Verifier.Bytecode.GroupByWord :=
  GroupByWordB.total env _ _ Verifier.Bytecode.GroupByWord.link Verifier.Bytecode.GroupByWord.tmpl_eq
    Verifier.Bytecode.GroupByWord.wf (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (BoolB1a.allocW env hnext) (doReserveDW env hnext) (BoolB1d.countingSortPairsW env hnext)
    (growOneU16DW env hnext) (growOneKVecU16DW env hnext) (Table.RuntimeT.panicNounwindFmt env)
    (Table.RuntimeT.handleError env)

theorem groupByWordW :
    HoldsT env (liftProg fns) Idx.Verifier.Bytecode.GroupByWord Needs.Verifier.Bytecode.GroupByWord
      (GroupByWordB.PreB env)
      (fun r m r' m' => GroupByWordB.PostB env r m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + GroupByWordB.gbBudget r m) Spec.Runtime.SretVecOut :=
  HoldsT.within (Pre := GroupByWordB.PreB) (groupByWordB env hnext)
    (fun hE => groupByWordB (env.lowerHeap hE) hnext) fun _ _ _ _ _ h hE => GroupByWordB.preB_lower h hE

end

end Rv64mc.Table.BoolB1d3

/-- info: 'Rv64mc.Table.BoolB1d3.growAmortizedD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1d3.growAmortizedD

/-- info: 'Rv64mc.Table.BoolB1d3.growAmortizedDW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1d3.growAmortizedDW

/-- info: 'Rv64mc.Table.BoolB1d3.doReserveD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1d3.doReserveD

/-- info: 'Rv64mc.Table.BoolB1d3.doReserveDW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1d3.doReserveDW

/-- info: 'Rv64mc.Table.BoolB1d3.growOneU16D' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1d3.growOneU16D

/-- info: 'Rv64mc.Table.BoolB1d3.growOneU16DW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1d3.growOneU16DW

/-- info: 'Rv64mc.Table.BoolB1d3.growOneKVecU16D' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1d3.growOneKVecU16D

/-- info: 'Rv64mc.Table.BoolB1d3.growOneKVecU16DW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1d3.growOneKVecU16DW

/-- info: 'Rv64mc.Table.BoolB1d3.groupByWordB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1d3.groupByWordB

/-- info: 'Rv64mc.Table.BoolB1d3.groupByWordW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1d3.groupByWordW
