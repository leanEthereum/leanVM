/-
  Rv64mc.Table.BoolB2a

  `MainSpecB`'s second contracts of wave 8's track B2a (WHIR and the ring switch) at the image, each over every `env`
  with environment facts that do not read the heap's end, with its `within` corollary:

  * `whirQueriesW`: `whir_queries`' total contract's heap use (`NEXT` kept; it has no stopping set).
  * `deriveConfigB`, `deriveConfigW`: `derive_config` with no abort, budget `dcBudget`.
  * `deriveConfigBF`, `deriveConfigBFW`: the same with its value (`Model.deriveConfigRust`, `DeriveConfigW.PostW`),
    at every heap end `e₀.lowerHeap h` below an `e₀` whose heap ends at `HEAP_END`.
  * `sampleQueriesB`, `sampleQueriesW`: `sample_queries` with no abort (a ground challenge may be waiting at entry),
    none left on `Ok` with `count ≥ 1`, budget `sqBudget`.
  * `memmoveW`, `spreadW`, `reduceW`: their total contracts' heap use (`NEXT` kept).
  * `subspaceRootsB`, `subspaceRootsW`: `subspace_roots` with no abort, budget `srBudget`.
  * `subspaceNewB`, `subspaceNewW`: `Subspace::new` with no abort, budget `snBudget`.
  * `subspaceAtB`, `subspaceAtW`: `Subspace::at` with no abort, budget `saBudget`.
  * `novelEvalB`, `novelEvalW`: `novel_eval` with no abort, budget `neBudget`.
  * `extRowB`, `extRowW`: `ext_row` with no abort, budget `erBudget`.
  * `ringWeightB`, `ringWeightW`: `ring_weight` with no abort, budget `rwBudget`.
  * `ringWeightEvaluateB`, `ringWeightEvaluateW`: `RingWeight::evaluate` with no abort, budget `rweBudget`.

  ## Main results

  * the theorems above
-/

import Rv64mc.Table.BoolB1a2
import Rv64mc.Table.WhirP8P3d
import Rv64mc.Proof.Whir.DeriveConfigB
import Rv64mc.Table.BoolB1c
import Rv64mc.Proof.Whir.SampleQueriesB
import Rv64mc.Proof.Whir.SubspaceRootsB
import Rv64mc.Table.MemT6a
import Rv64mc.Table.FieldT6d
import Rv64mc.Proof.Whir.SubspaceNewB
import Rv64mc.Proof.Whir.SubspaceAtB
import Rv64mc.Proof.Whir.NovelEvalB
import Rv64mc.Proof.Whir.ExtRowB
import Rv64mc.Proof.Whir.RingWeightEvaluateB
import Rv64mc.Table.CopyUseT
import Rv64mc.Table.SumT6f

namespace Rv64mc.Table.BoolB2a

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Whir Rv64mc.Proof.Runtime

variable (env : Env)

theorem whirQueriesW
    (hdata : DataRef.InData env (Verifier.Whir.WhirQueries.tables Verifier.Whir.WhirQueries.link)) :
    HoldsT env (liftProg fns) Idx.Verifier.Whir.WhirQueries Needs.Verifier.Whir.WhirQueries (fun _ _ => True)
      (fun r m r' m' => Spec.Whir.WhirQueries.Post env r m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + 0) :=
  HoldsT.within (Pre := fun _ _ _ => True) (B := fun _ _ => 0) (WhirT.whirQueries env hdata)
    (fun hE => WhirT.whirQueries (env.lowerHeap hE) hdata) fun _ _ _ _ _ _ _ => trivial

section
variable (hdata : DataRef.InData env (Verifier.Whir.WhirQueries.tables Verifier.Whir.WhirQueries.link))
  (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
include hdata hnext

theorem deriveConfigB :
    DeriveConfigB.specB env (liftProg fns) Idx.Verifier.Whir.DeriveConfig Needs.Verifier.Whir.DeriveConfig :=
  DeriveConfigB.total env _ _ _ Verifier.Whir.DeriveConfig.tmpl_eq Verifier.Whir.DeriveConfig.wf
    (needQ := Needs.Verifier.Whir.WhirQueries) (needA := Needs.VerifierRv64.Bump.AsGlobalAlloc.Alloc)
    (needG := Needs.Alloc.RawVec.RawVecUsize.GrowOne) (needP := Needs.Core.Panicking.PanicNounwindFmt)
    (by decide) (by decide) (by decide) (by decide) (whirQueriesW env hdata) (BoolB1a.allocW env hnext)
    (BoolB1a2.growOneUsizeW env hnext) (RuntimeT.panicNounwindFmt env)

theorem deriveConfigW :
    HoldsT env (liftProg fns) Idx.Verifier.Whir.DeriveConfig Needs.Verifier.Whir.DeriveConfig
      (DeriveConfigB.PreB env) (fun regs m r' m' => DeriveConfigT.PostT env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + DeriveConfigB.dcBudget)
      (Spec.Whir.SretOut Layouts.ResultWhirConfig.byteSize) :=
  DeriveConfigB.within (deriveConfigB env hdata hnext) fun hE => deriveConfigB (env.lowerHeap hE) hdata hnext

end

theorem deriveConfigBF (e₀ : Env) (h : Word)
    (hdata : DataRef.InData e₀ (Verifier.Whir.WhirQueries.tables Verifier.Whir.WhirQueries.link))
    (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = e₀.nextAddr)
    (hend : e₀.heapEnd = 0x78000000#64) :
    DeriveConfigB.SpecBF (e₀.lowerHeap h) (liftProg fns) Idx.Verifier.Whir.DeriveConfig
      Needs.Verifier.Whir.DeriveConfig :=
  DeriveConfigB.combine (deriveConfigB (e₀.lowerHeap h) hdata hnext) (WhirP8P3d.deriveConfigF e₀ hdata hnext hend)
    (by rw [hend]; decide)

theorem deriveConfigBFW (e₀ : Env) (h : Word)
    (hdata : DataRef.InData e₀ (Verifier.Whir.WhirQueries.tables Verifier.Whir.WhirQueries.link))
    (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = e₀.nextAddr)
    (hend : e₀.heapEnd = 0x78000000#64) :
    HoldsT (e₀.lowerHeap h) (liftProg fns) Idx.Verifier.Whir.DeriveConfig Needs.Verifier.Whir.DeriveConfig
      (DeriveConfigB.PreB (e₀.lowerHeap h))
      (fun regs m r' m' => DeriveConfigW.PostW (e₀.lowerHeap h) regs m r' m' ∧
        ((e₀.lowerHeap h).next m').toNat ≤ ((e₀.lowerHeap h).next m).toNat + DeriveConfigB.dcBudget)
      (Spec.Whir.SretOut Layouts.ResultWhirConfig.byteSize) :=
  DeriveConfigB.withinF (deriveConfigBF e₀ h hdata hnext hend) fun _ => deriveConfigB _ hdata hnext

theorem sampleQueriesB (hd : HashT.KeccakTables env)
    (hdat : DataRef.InData env (SampleQueriesT.tables Verifier.Whir.SampleQueries.link))
    (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr) :
    SampleQueriesB.specB env (liftProg fns) Idx.Verifier.Whir.SampleQueries Needs.Verifier.Whir.SampleQueries :=
  SampleQueriesB.total env _ _ _ Verifier.Whir.SampleQueries.tmpl_eq Verifier.Whir.SampleQueries.wf hdat
    (needS := Needs.Verifier.Transcript.Sponge.Sample) (needA := Needs.VerifierRv64.Bump.AsGlobalAlloc.Alloc)
    (needH := Needs.Alloc.RawVec.HandleError) (by decide) (by decide) (by decide)
    (BoolB1c.sampleB env hd) (BoolB0.allocB env hnext) (RuntimeT.handleError env)

theorem sampleQueriesW (hd : HashT.KeccakTables env)
    (hdat : DataRef.InData env (SampleQueriesT.tables Verifier.Whir.SampleQueries.link))
    (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr) :
    HoldsT env (liftProg fns) Idx.Verifier.Whir.SampleQueries Needs.Verifier.Whir.SampleQueries
      (SampleQueriesB.PreBP env) (fun regs m r' m' => SampleQueriesB.PostB env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + SampleQueriesB.sqBudget regs m)
      (Spec.Whir.Transcript.TOut Layouts.ResultVecU64.byteSize) :=
  SampleQueriesB.within (sampleQueriesB env hd hdat hnext) fun hE =>
    sampleQueriesB (env.lowerHeap hE) hd hdat hnext

theorem memmoveW :
    SubspaceRootsB.MoveB env (liftProg fns) Idx.Memmove Needs.Memmove :=
  HoldsT.within (B := fun _ _ => 0)
    (Pre := fun e regs m => Spec.Runtime.CopyPreT true e regs m ∧
      ((regs .x12).toNat = 0 ∨ WinB.Placed e m (regs .x10) (regs .x12).toNat))
    ((MemT6a.memmoveWrapT env).contract.mono (fun _ _ _ _ ⟨⟨h1, h2, h3, h4, ⟨hp, _⟩, h5⟩, hw⟩ =>
      ⟨⟨h1, h2, h3, h4, hp, h5⟩, hw⟩) (fun _ _ _ _ _ _ _ h => h) fun _ _ _ _ _ _ _ h => h)
    (fun hE => (MemT6a.memmoveWrapT (env.lowerHeap hE)).contract.mono
      (fun _ _ _ _ ⟨⟨h1, h2, h3, h4, ⟨hp, _⟩, h5⟩, hw⟩ => ⟨⟨h1, h2, h3, h4, hp, h5⟩, hw⟩)
      (fun _ _ _ _ _ _ _ h => h) fun _ _ _ _ _ _ _ h => h)
    fun _ _ _ _ _ ⟨⟨_, _, _, hn, ⟨hc, hpl⟩, _⟩, _⟩ hE =>
      ⟨WinB.CopyPreT.lower hc hpl hn (by omega), hpl.imp_right fun h => h⟩

theorem spreadW :
    SubspaceRootsB.ZeroB env (liftProg fns) Idx.Verifier.Field.Spread Needs.Verifier.Field.Spread
      Spec.Field.Spread.Post :=
  HoldsT.within (Pre := fun _ _ _ => True) (B := fun _ _ => 0) (FieldT.spread env)
    (fun hE => FieldT.spread (env.lowerHeap hE)) fun _ _ _ _ _ _ _ => trivial

theorem reduceW :
    SubspaceRootsB.ZeroB env (liftProg fns) Idx.Verifier.Field.Reduce Needs.Verifier.Field.Reduce
      Spec.Field.Reduce.Post :=
  HoldsT.within (Pre := fun _ _ _ => True) (B := fun _ _ => 0) (FieldT.reduce env)
    (fun hE => FieldT.reduce (env.lowerHeap hE)) fun _ _ _ _ _ _ _ => trivial

theorem subspaceRootsB (hd : FieldT.ClmulTable env)
    (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr) :
    SubspaceRootsB.specB env (liftProg fns) Idx.Verifier.Whir.SubspaceRoots Needs.Verifier.Whir.SubspaceRoots :=
  SubspaceRootsB.total env _ _ _ Verifier.Whir.SubspaceRoots.tmpl_eq Verifier.Whir.SubspaceRoots.wf
    (needR := Needs.Alloc.Vec.VecK.Reserve) (needA := Needs.VerifierRv64.Bump.AsGlobalAlloc.Alloc)
    (needH := Needs.Alloc.RawVec.HandleError) (needB := Needs.Verifier.Field.BaseMul)
    (needS := Needs.Verifier.Field.Spread) (needD := Needs.Verifier.Field.Reduce) (needM := Needs.Memmove)
    (needG := Needs.Alloc.RawVec.RawVecK.GrowOne) (needP := Needs.Core.Panicking.PanicNounwindFmt)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (BoolB1a.reserveKW env hnext) (BoolB1a.allocW env hnext) (RuntimeT.handleError env)
    (BoolB1a.baseMulW env hd) (spreadW env) (reduceW env) (memmoveW env)
    (BoolB1a2.growOneKW env hnext) (RuntimeT.panicNounwindFmt env)

theorem subspaceRootsW (hd : FieldT.ClmulTable env)
    (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr) :
    HoldsT env (liftProg fns) Idx.Verifier.Whir.SubspaceRoots Needs.Verifier.Whir.SubspaceRoots
      (SubspaceRootsB.PreB env) (fun regs m r' m' => SubspaceRootsT.PostT env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + SubspaceRootsB.srBudget regs m)
      (Spec.Whir.SretOut Layouts.Vec.byteSize) :=
  SubspaceRootsB.within (subspaceRootsB env hd hnext) fun hE => subspaceRootsB (env.lowerHeap hE) hd hnext

theorem subspaceNewB (hd : FieldT.ClmulTable env)
    (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr) :
    SubspaceNewB.specB env (liftProg fns) Idx.Verifier.Whir.Subspace.New Needs.Verifier.Whir.Subspace.New :=
  SubspaceNewB.total env _ _ _ Verifier.Whir.Subspace.New.tmpl_eq Verifier.Whir.Subspace.New.wf
    (needS := Needs.Verifier.Whir.SubspaceRoots) (needA := Needs.VerifierRv64.Bump.AsGlobalAlloc.Alloc)
    (needH := Needs.Alloc.RawVec.HandleError) (needR := Needs.Alloc.Vec.VecK.Reserve)
    (needI := Needs.Verifier.Field.K.Inv)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (subspaceRootsW env hd hnext) (BoolB1a.allocW env hnext) (RuntimeT.handleError env)
    (BoolB1a.reserveKW env hnext) (FieldT6d.kInv env hd)

theorem subspaceNewW (hd : FieldT.ClmulTable env)
    (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr) :
    HoldsT env (liftProg fns) Idx.Verifier.Whir.Subspace.New Needs.Verifier.Whir.Subspace.New
      (SubspaceNewB.PreB env) (fun regs m r' m' => SubspaceNewT.PostT env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + SubspaceNewB.snBudget regs m)
      (Spec.Whir.SretOut Layouts.Subspace.byteSize) :=
  SubspaceNewB.within (subspaceNewB env hd hnext) fun hE => subspaceNewB (env.lowerHeap hE) hd hnext

theorem subspaceAtB (hd : FieldT.ClmulTable env)
    (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr) :
    SubspaceAtB.specB env (liftProg fns) Idx.Verifier.Whir.Subspace.At Needs.Verifier.Whir.Subspace.At :=
  SubspaceAtB.total env _ _ _ Verifier.Whir.Subspace.At.tmpl_eq Verifier.Whir.Subspace.At.wf
    (needB := Needs.Verifier.Field.BaseMul) (needS := Needs.Verifier.Field.Spread)
    (needR := Needs.Verifier.Field.Reduce) (needA := Needs.VerifierRv64.Bump.AsGlobalAlloc.Alloc)
    (needH := Needs.Alloc.RawVec.HandleError) (by decide) (by decide) (by decide) (by decide) (by decide)
    (FieldT.baseMul env hd) (FieldT.spread env) (FieldT.reduce env) (BoolB1a.allocW env hnext)
    (RuntimeT.handleError env)

theorem subspaceAtW (hd : FieldT.ClmulTable env)
    (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr) :
    HoldsT env (liftProg fns) Idx.Verifier.Whir.Subspace.At Needs.Verifier.Whir.Subspace.At
      (SubspaceAtB.PreB env) (fun regs m r' m' => SubspaceAtT.PostT env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + SubspaceAtB.saBudget regs m)
      (Spec.Whir.SretOut Layouts.Vec.byteSize) :=
  SubspaceAtB.within (subspaceAtB env hd hnext) fun hE => subspaceAtB (env.lowerHeap hE) hd hnext

theorem novelEvalB (hd : FieldT.ClmulTable env)
    (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr) :
    NovelEvalB.specB env (liftProg fns) Idx.Verifier.Whir.NovelEval Needs.Verifier.Whir.NovelEval :=
  NovelEvalB.total env _ _ _ Verifier.Whir.NovelEval.tmpl_eq Verifier.Whir.NovelEval.wf (by decide) (by decide)
    (BoolB1a.novelBasisW env hd hnext) (SumT6f.eSumNovel env hd)

theorem novelEvalW (hd : FieldT.ClmulTable env)
    (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr) :
    HoldsT env (liftProg fns) Idx.Verifier.Whir.NovelEval Needs.Verifier.Whir.NovelEval (NovelEvalB.PreB env)
      (fun regs m _ m' => True ∧ (env.next m').toNat ≤ (env.next m).toNat + NovelEvalB.neBudget regs m) :=
  NovelEvalB.within (novelEvalB env hd hnext) fun hE => novelEvalB (env.lowerHeap hE) hd hnext

theorem extRowB (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr) :
    ExtRowB.specB env (liftProg fns) Idx.Verifier.Whir.ExtRow Needs.Verifier.Whir.ExtRow :=
  ExtRowB.total env _ _ _ Verifier.Whir.ExtRow.tmpl_eq Verifier.Whir.ExtRow.wf
    (needR := Needs.Alloc.Vec.VecE.Reserve) (needA := Needs.VerifierRv64.Bump.AsGlobalAlloc.Alloc)
    (needH := Needs.Alloc.RawVec.HandleError) (by decide) (by decide) (by decide)
    (BoolB1a.reserveEW env hnext) (BoolB1a.allocW env hnext) (RuntimeT.handleError env)

theorem extRowW (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr) :
    HoldsT env (liftProg fns) Idx.Verifier.Whir.ExtRow Needs.Verifier.Whir.ExtRow (ExtRowB.PreB env)
      (fun regs m r' m' => ExtRowT.PostT env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + ExtRowB.erBudget regs m)
      (Spec.Whir.SretOut Layouts.Vec.byteSize) :=
  ExtRowB.within (extRowB env hnext) fun hE => extRowB (env.lowerHeap hE) hnext

theorem ringWeightB (hd : FieldT.ClmulTable env)
    (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr) :
    RingWeightB.specB env (liftProg fns) Idx.Verifier.RingSwitch.RingWeight Needs.Verifier.RingSwitch.RingWeight :=
  RingWeightB.total env _ _ _ Verifier.RingSwitch.RingWeight.tmpl_eq Verifier.RingSwitch.RingWeight.wf (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (BoolB1a.allocW env hnext)
    (RuntimeT.handleError env) (CopyUseT.memcpy env) (FieldT.eMul env hd) (FieldT.eSquare env)
    (RuntimeT.assertFailedUsizeUsize env)

theorem ringWeightW (hd : FieldT.ClmulTable env)
    (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr) :
    HoldsT env (liftProg fns) Idx.Verifier.RingSwitch.RingWeight Needs.Verifier.RingSwitch.RingWeight
      (RingWeightB.PreB env)
      (fun regs m _ m' => True ∧ (env.next m').toNat ≤ (env.next m).toNat + RingWeightB.rwBudget regs m) :=
  RingWeightB.within (ringWeightB env hd hnext) fun hE => ringWeightB (env.lowerHeap hE) hd hnext

theorem ringWeightEvaluateB (hd : FieldT.ClmulTable env)
    (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr) :
    RingWeightEvaluateB.specB env (liftProg fns) Idx.Verifier.RingSwitch.RingWeight.Evaluate
      Needs.Verifier.RingSwitch.RingWeight.Evaluate :=
  RingWeightEvaluateB.total env _ _ _ Verifier.RingSwitch.RingWeight.Evaluate.tmpl_eq
    Verifier.RingSwitch.RingWeight.Evaluate.wf (by decide) (ringWeightB env hd hnext)

theorem ringWeightEvaluateW (hd : FieldT.ClmulTable env)
    (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr) :
    HoldsT env (liftProg fns) Idx.Verifier.RingSwitch.RingWeight.Evaluate
      Needs.Verifier.RingSwitch.RingWeight.Evaluate (RingWeightEvaluateB.PreB env)
      (fun regs m _ m' => True ∧ (env.next m').toNat ≤ (env.next m).toNat + RingWeightEvaluateB.rweBudget regs m) :=
  RingWeightEvaluateB.within (ringWeightEvaluateB env hd hnext) fun hE =>
    ringWeightEvaluateB (env.lowerHeap hE) hd hnext

end Rv64mc.Table.BoolB2a

/-- info: 'Rv64mc.Table.BoolB2a.whirQueriesW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB2a.whirQueriesW

/-- info: 'Rv64mc.Table.BoolB2a.deriveConfigB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB2a.deriveConfigB

/-- info: 'Rv64mc.Table.BoolB2a.deriveConfigW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB2a.deriveConfigW

/-- info: 'Rv64mc.Table.BoolB2a.deriveConfigBF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB2a.deriveConfigBF

/-- info: 'Rv64mc.Table.BoolB2a.deriveConfigBFW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB2a.deriveConfigBFW

/-- info: 'Rv64mc.Table.BoolB2a.sampleQueriesB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB2a.sampleQueriesB

/-- info: 'Rv64mc.Table.BoolB2a.sampleQueriesW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB2a.sampleQueriesW

/-- info: 'Rv64mc.Table.BoolB2a.memmoveW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB2a.memmoveW

/-- info: 'Rv64mc.Table.BoolB2a.spreadW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB2a.spreadW

/-- info: 'Rv64mc.Table.BoolB2a.reduceW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB2a.reduceW

/-- info: 'Rv64mc.Table.BoolB2a.subspaceRootsB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB2a.subspaceRootsB

/-- info: 'Rv64mc.Table.BoolB2a.subspaceRootsW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB2a.subspaceRootsW

/-- info: 'Rv64mc.Table.BoolB2a.subspaceNewB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB2a.subspaceNewB

/-- info: 'Rv64mc.Table.BoolB2a.subspaceNewW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB2a.subspaceNewW

/-- info: 'Rv64mc.Table.BoolB2a.subspaceAtB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB2a.subspaceAtB

/-- info: 'Rv64mc.Table.BoolB2a.subspaceAtW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB2a.subspaceAtW

/-- info: 'Rv64mc.Table.BoolB2a.novelEvalB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB2a.novelEvalB

/-- info: 'Rv64mc.Table.BoolB2a.novelEvalW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB2a.novelEvalW

/-- info: 'Rv64mc.Table.BoolB2a.extRowB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB2a.extRowB

/-- info: 'Rv64mc.Table.BoolB2a.extRowW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB2a.extRowW

/-- info: 'Rv64mc.Table.BoolB2a.ringWeightB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB2a.ringWeightB

/-- info: 'Rv64mc.Table.BoolB2a.ringWeightW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB2a.ringWeightW

/-- info: 'Rv64mc.Table.BoolB2a.ringWeightEvaluateB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB2a.ringWeightEvaluateB

/-- info: 'Rv64mc.Table.BoolB2a.ringWeightEvaluateW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB2a.ringWeightEvaluateW
