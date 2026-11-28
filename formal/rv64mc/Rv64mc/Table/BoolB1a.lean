/-
  Rv64mc.Table.BoolB1a

  `MainSpecB`'s second contracts of wave 8's track B1a at the image (`liftProg Gen.fns`), each over every `env` with
  `NEXT`'s data reference (`hnext`) and, where `E` arithmetic is reached, the `clmul` table (`hd`), environment facts
  that do not read the heap's end, so that `HoldsT.within` gives each one's heap use (`...W`):

  * the vector-growth chain with no abort: `finishGrowB` (`FinishGrowB`), `growAmortizedB` (`GrowAmortizedB`),
    `doReserveB` (`DoReserveB`), the seven `Vec<T>::reserve` (`reserveEB`, ..., `ReserveB.ReserveSpecB`), each with
    its `W` corollary (`reserve*W` are `ReserveB.ReserveSpecBW`);
  * the heap use of the callees `novel_basis` takes it from: `allocW` (`alloc` under `Fits`, at most its budget),
    `baseMulW` (`base_mul` keeps `NEXT`, `HoldsT.within`), `memcpyN` (`memcpy` keeps `NEXT`, from its contract,
    `MemcpyNextB.keepsNext`);
  * `novelBasisB`: `novel_basis` with no abort (`NovelBasisB.specB`, track B0's), and `novelBasisW` its heap use.

  ## Main results

  * `finishGrowB`, `finishGrowW`, `growAmortizedB`, `growAmortizedW`, `doReserveB`, `doReserveW`, `reserve*B`,
    `reserve*W`, `allocW`, `baseMulW`, `memcpyN`, `novelBasisB`, `novelBasisW`
-/

import Rv64mc.Table.BoolB0
import Rv64mc.Table.FieldT
import Rv64mc.Table.RuntimeT
import Rv64mc.Table.CopyUseT
import Rv64mc.Proof.Runtime.ReserveB
import Rv64mc.Proof.Runtime.MemcpyNextB
import Rv64mc.Proof.Whir.NovelBasisB
import Rv64mc.Gen.Link.Verifier.Whir

namespace Rv64mc.Table.BoolB1a

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Runtime Rv64mc.Proof.Whir

variable (env : Env)

theorem finishGrowB (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr) :
    FinishGrowB.FinishGrowSpecB env (liftProg fns) Idx.Alloc.RawVec.RawVecInner.FinishGrow
      Needs.Alloc.RawVec.RawVecInner.FinishGrow :=
  FinishGrowB.total env _ _ Alloc.RawVec.RawVecInner.FinishGrow.link Alloc.RawVec.RawVecInner.FinishGrow.tmpl_eq
    Alloc.RawVec.RawVecInner.FinishGrow.wf (by decide) (by decide) (BoolB0.allocB env hnext) (CopyUseT.memcpy env)

theorem finishGrowW (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr) :
    HoldsT env (liftProg fns) Idx.Alloc.RawVec.RawVecInner.FinishGrow Needs.Alloc.RawVec.RawVecInner.FinishGrow
      (FinishGrowB.FinishGrowPreB env)
      (fun regs m r' m' => FinishGrowB.FinishGrowPostB env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + FinishGrowB.fgBudget regs m) Spec.Runtime.FinishGrowOut :=
  FinishGrowB.within (finishGrowB env hnext) fun hE => finishGrowB (env.lowerHeap hE) hnext

theorem growAmortizedB (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr) :
    GrowAmortizedB.GrowAmortizedSpecB env (liftProg fns) Idx.Alloc.RawVec.RawVecInner.GrowAmortized
      Needs.Alloc.RawVec.RawVecInner.GrowAmortized :=
  GrowAmortizedB.total Alloc.RawVec.RawVecInner.GrowAmortized.tmpl_eq Alloc.RawVec.RawVecInner.GrowAmortized.wf
    (finishGrowB env hnext)

theorem growAmortizedW (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr) :
    HoldsT env (liftProg fns) Idx.Alloc.RawVec.RawVecInner.GrowAmortized Needs.Alloc.RawVec.RawVecInner.GrowAmortized
      (GrowAmortizedB.GrowPreB env)
      (fun regs m r' m' => GrowAmortizedB.GrowPostB env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + GrowAmortizedB.gaBudget regs m) Spec.Runtime.GrowOut :=
  GrowAmortizedB.within (growAmortizedB env hnext) fun hE => growAmortizedB (env.lowerHeap hE) hnext

theorem doReserveB (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr) :
    DoReserveB.DoReserveSpecB env (liftProg fns) Idx.Alloc.RawVec.RawVecInnerAny.Reserve.DoReserveAndHandleGlobal
      Needs.Alloc.RawVec.RawVecInnerAny.Reserve.DoReserveAndHandleGlobal :=
  DoReserveB.total env _ _ Alloc.RawVec.RawVecInnerAny.Reserve.DoReserveAndHandleGlobal.link
    Alloc.RawVec.RawVecInnerAny.Reserve.DoReserveAndHandleGlobal.tmpl_eq
    Alloc.RawVec.RawVecInnerAny.Reserve.DoReserveAndHandleGlobal.wf (by decide) (growAmortizedB env hnext)
    (HoldsT.mono_need (RuntimeT.handleError env) (by decide))

theorem doReserveW (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr) :
    HoldsT env (liftProg fns) Idx.Alloc.RawVec.RawVecInnerAny.Reserve.DoReserveAndHandleGlobal
      Needs.Alloc.RawVec.RawVecInnerAny.Reserve.DoReserveAndHandleGlobal (GrowAmortizedB.GrowPreB env)
      (fun regs m r' m' => DoReserveB.DoReservePostB env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + GrowAmortizedB.gaBudget regs m) Spec.Runtime.GrowOut :=
  DoReserveB.within (doReserveB env hnext) fun hE => doReserveB (env.lowerHeap hE) hnext

theorem reserveEB (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr) :
    ReserveB.ReserveSpecB env 8 16 (liftProg fns) Idx.Alloc.Vec.VecE.Reserve Needs.Alloc.Vec.VecE.Reserve :=
  ReserveB.e_total Alloc.Vec.VecE.Reserve.link Alloc.Vec.VecE.Reserve.tmpl_eq Alloc.Vec.VecE.Reserve.wf
    (doReserveB env hnext)

theorem reserveEW (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr) :
    ReserveB.ReserveSpecBW env 8 16 (liftProg fns) Idx.Alloc.Vec.VecE.Reserve Needs.Alloc.Vec.VecE.Reserve :=
  ReserveB.within (reserveEB env hnext) fun hE => reserveEB (env.lowerHeap hE) hnext

theorem reserveFormB (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr) :
    ReserveB.ReserveSpecB env 8 24 (liftProg fns) Idx.Alloc.Vec.VecForm.Reserve Needs.Alloc.Vec.VecForm.Reserve :=
  ReserveB.form_total Alloc.Vec.VecForm.Reserve.link Alloc.Vec.VecForm.Reserve.tmpl_eq Alloc.Vec.VecForm.Reserve.wf
    (doReserveB env hnext)

theorem reserveFormW (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr) :
    ReserveB.ReserveSpecBW env 8 24 (liftProg fns) Idx.Alloc.Vec.VecForm.Reserve Needs.Alloc.Vec.VecForm.Reserve :=
  ReserveB.within (reserveFormB env hnext) fun hE => reserveFormB (env.lowerHeap hE) hnext

theorem reserveOptionEB (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr) :
    ReserveB.ReserveSpecB env 8 24 (liftProg fns) Idx.Alloc.Vec.VecOptionE.Reserve Needs.Alloc.Vec.VecOptionE.Reserve :=
  ReserveB.optionE_total Alloc.Vec.VecOptionE.Reserve.link Alloc.Vec.VecOptionE.Reserve.tmpl_eq
    Alloc.Vec.VecOptionE.Reserve.wf
    (doReserveB env hnext)

theorem reserveOptionEW (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr) :
    ReserveB.ReserveSpecBW env 8 24 (liftProg fns) Idx.Alloc.Vec.VecOptionE.Reserve
      Needs.Alloc.Vec.VecOptionE.Reserve :=
  ReserveB.within (reserveOptionEB env hnext) fun hE => reserveOptionEB (env.lowerHeap hE) hnext

theorem reserveBusBlockB (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr) :
    ReserveB.ReserveSpecB env 8 48 (liftProg fns) Idx.Alloc.Vec.VecBusBlock.Reserve
      Needs.Alloc.Vec.VecBusBlock.Reserve :=
  ReserveB.busBlock_total Alloc.Vec.VecBusBlock.Reserve.link Alloc.Vec.VecBusBlock.Reserve.tmpl_eq
    Alloc.Vec.VecBusBlock.Reserve.wf
    (doReserveB env hnext)

theorem reserveBusBlockW (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr) :
    ReserveB.ReserveSpecBW env 8 48 (liftProg fns) Idx.Alloc.Vec.VecBusBlock.Reserve
      Needs.Alloc.Vec.VecBusBlock.Reserve :=
  ReserveB.within (reserveBusBlockB env hnext) fun hE => reserveBusBlockB (env.lowerHeap hE) hnext

theorem reserveKB (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr) :
    ReserveB.ReserveSpecB env 8 8 (liftProg fns) Idx.Alloc.Vec.VecK.Reserve Needs.Alloc.Vec.VecK.Reserve :=
  ReserveB.k_total Alloc.Vec.VecK.Reserve.link Alloc.Vec.VecK.Reserve.tmpl_eq Alloc.Vec.VecK.Reserve.wf
    (doReserveB env hnext)

theorem reserveKW (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr) :
    ReserveB.ReserveSpecBW env 8 8 (liftProg fns) Idx.Alloc.Vec.VecK.Reserve Needs.Alloc.Vec.VecK.Reserve :=
  ReserveB.within (reserveKB env hnext) fun hE => reserveKB (env.lowerHeap hE) hnext

theorem reserveU8B (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr) :
    ReserveB.ReserveSpecB env 1 1 (liftProg fns) Idx.Alloc.Vec.VecU8.Reserve Needs.Alloc.Vec.VecU8.Reserve :=
  ReserveB.u8_total Alloc.Vec.VecU8.Reserve.link Alloc.Vec.VecU8.Reserve.tmpl_eq Alloc.Vec.VecU8.Reserve.wf
    (doReserveB env hnext)

theorem reserveU8W (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr) :
    ReserveB.ReserveSpecBW env 1 1 (liftProg fns) Idx.Alloc.Vec.VecU8.Reserve Needs.Alloc.Vec.VecU8.Reserve :=
  ReserveB.within (reserveU8B env hnext) fun hE => reserveU8B (env.lowerHeap hE) hnext

theorem reserveUsizeB (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr) :
    ReserveB.ReserveSpecB env 8 8 (liftProg fns) Idx.Alloc.Vec.VecUsize.Reserve Needs.Alloc.Vec.VecUsize.Reserve :=
  ReserveB.usize_total Alloc.Vec.VecUsize.Reserve.link Alloc.Vec.VecUsize.Reserve.tmpl_eq Alloc.Vec.VecUsize.Reserve.wf
    (doReserveB env hnext)

theorem reserveUsizeW (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr) :
    ReserveB.ReserveSpecBW env 8 8 (liftProg fns) Idx.Alloc.Vec.VecUsize.Reserve Needs.Alloc.Vec.VecUsize.Reserve :=
  ReserveB.within (reserveUsizeB env hnext) fun hE => reserveUsizeB (env.lowerHeap hE) hnext

theorem allocW (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr) :
    HoldsT env (liftProg fns) Idx.VerifierRv64.Bump.AsGlobalAlloc.Alloc Needs.VerifierRv64.Bump.AsGlobalAlloc.Alloc
      (fun regs m => Spec.Runtime.AllocPre regs m ∧ Fits env AllocB.allocBudget regs m)
      (fun regs m r' m' => Spec.Runtime.AllocPost env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + AllocB.allocBudget regs m) :=
  HoldsT.within (Pre := fun e regs m => Spec.Runtime.AllocPre regs m ∧ Fits e AllocB.allocBudget regs m)
    (BoolB0.allocB env hnext) (fun hE => BoolB0.allocB (env.lowerHeap hE) hnext)
    fun _ _ _ _ _ ⟨⟨_, _, _, _, ⟨ha, hf⟩, _⟩, _⟩ hE => ⟨ha, by
      unfold Fits at hf ⊢
      rw [Env.lowerHeap_heapEnd (by omega)]
      exact Nat.le_of_eq hE⟩

theorem baseMulW (hd : FieldT.ClmulTable env) :
    HoldsT env (liftProg fns) Idx.Verifier.Field.BaseMul Needs.Verifier.Field.BaseMul (fun _ _ => True)
      (fun regs m r' m' => Spec.Field.BaseMul.Post regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + 0) :=
  HoldsT.within (Pre := fun _ _ _ => True) (B := fun _ _ => 0) (FieldT.baseMul env hd)
    (fun hE => FieldT.baseMul (env.lowerHeap hE) hd) fun _ _ _ _ _ _ _ => trivial

theorem memcpyN :
    HoldsT env (liftProg fns) Idx.Memcpy Needs.Memcpy (Spec.Runtime.CopyPreT false env)
      (fun regs m r' m' => Spec.Runtime.CopyPostT env regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + 0)
      Spec.Runtime.CopyOut :=
  MemcpyNextB.keepsNext (CopyUseT.memcpy env)

theorem novelBasisB (hd : FieldT.ClmulTable env)
    (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr) :
    NovelBasisB.specB env (liftProg fns) Idx.Verifier.Whir.NovelBasis Needs.Verifier.Whir.NovelBasis :=
  NovelBasisB.total env _ _ _ Verifier.Whir.NovelBasis.tmpl_eq Verifier.Whir.NovelBasis.wf
    (needR := Needs.Alloc.Vec.VecK.Reserve) (needA := Needs.VerifierRv64.Bump.AsGlobalAlloc.Alloc)
    (needH := Needs.Alloc.RawVec.HandleError) (needB := Needs.Verifier.Field.BaseMul) (needM := Needs.Memcpy)
    (needP := Needs.Core.Panicking.PanicNounwindFmt) (needQ := Needs.Core.Panicking.PanicFmt)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (reserveKW env hnext) (allocW env hnext) (RuntimeT.handleError env) (baseMulW env hd) (memcpyN env)
    (RuntimeT.panicNounwindFmt env) (RuntimeT.panicFmt env)

theorem novelBasisW (hd : FieldT.ClmulTable env)
    (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr) :
    HoldsT env (liftProg fns) Idx.Verifier.Whir.NovelBasis Needs.Verifier.Whir.NovelBasis (NovelBasisB.PreB env)
      (fun regs m r' m' => NovelBasisT.PostT env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + NovelBasisB.nbBudget regs m)
      (Spec.Whir.SretOut Layouts.Vec.byteSize) :=
  HoldsT.within (Pre := NovelBasisB.PreB) (novelBasisB env hd hnext)
    (fun hE => novelBasisB (env.lowerHeap hE) hd hnext) fun _ _ _ _ _ h hE => NovelBasisB.preB_lower h hE

end Rv64mc.Table.BoolB1a

/-- info: 'Rv64mc.Table.BoolB1a.finishGrowB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1a.finishGrowB

/-- info: 'Rv64mc.Table.BoolB1a.finishGrowW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1a.finishGrowW

/-- info: 'Rv64mc.Table.BoolB1a.growAmortizedB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1a.growAmortizedB

/-- info: 'Rv64mc.Table.BoolB1a.growAmortizedW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1a.growAmortizedW

/-- info: 'Rv64mc.Table.BoolB1a.doReserveB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1a.doReserveB

/-- info: 'Rv64mc.Table.BoolB1a.doReserveW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1a.doReserveW

/-- info: 'Rv64mc.Table.BoolB1a.reserveEB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1a.reserveEB

/-- info: 'Rv64mc.Table.BoolB1a.reserveEW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1a.reserveEW

/-- info: 'Rv64mc.Table.BoolB1a.reserveFormB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1a.reserveFormB

/-- info: 'Rv64mc.Table.BoolB1a.reserveFormW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1a.reserveFormW

/-- info: 'Rv64mc.Table.BoolB1a.reserveOptionEB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1a.reserveOptionEB

/-- info: 'Rv64mc.Table.BoolB1a.reserveOptionEW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1a.reserveOptionEW

/-- info: 'Rv64mc.Table.BoolB1a.reserveBusBlockB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1a.reserveBusBlockB

/-- info: 'Rv64mc.Table.BoolB1a.reserveBusBlockW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1a.reserveBusBlockW

/-- info: 'Rv64mc.Table.BoolB1a.reserveKB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1a.reserveKB

/-- info: 'Rv64mc.Table.BoolB1a.reserveKW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1a.reserveKW

/-- info: 'Rv64mc.Table.BoolB1a.reserveU8B' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1a.reserveU8B

/-- info: 'Rv64mc.Table.BoolB1a.reserveU8W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1a.reserveU8W

/-- info: 'Rv64mc.Table.BoolB1a.reserveUsizeB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1a.reserveUsizeB

/-- info: 'Rv64mc.Table.BoolB1a.reserveUsizeW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1a.reserveUsizeW

/-- info: 'Rv64mc.Table.BoolB1a.allocW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1a.allocW

/-- info: 'Rv64mc.Table.BoolB1a.baseMulW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1a.baseMulW

/-- info: 'Rv64mc.Table.BoolB1a.memcpyN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1a.memcpyN

/-- info: 'Rv64mc.Table.BoolB1a.novelBasisB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1a.novelBasisB

/-- info: 'Rv64mc.Table.BoolB1a.novelBasisW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1a.novelBasisW
