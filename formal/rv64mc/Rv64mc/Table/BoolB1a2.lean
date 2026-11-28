/-
  Rv64mc.Table.BoolB1a2

  Wave 8's track B1a, second batch, at the image (`liftProg Gen.fns`), over `NEXT`'s data reference (`hnext`) alone,
  each with its heap use (`HoldsT.within`, `...W`):

  * `tryAllocateInRv64B`, `tryAllocateInB`: both `try_allocate_in`s with no abort and `Ok`
    (`TryAllocateInB.TryAllocRv64SpecB`, `TryAllocSpecZB`, the zeroed bytes included);
  * the thirteen `RawVec<T>::grow_one` with no abort (`GrowOneB.GrowOneSpecB`, `growOne*B`, `growOne*W`), over
    `BoolB1a.growAmortizedB`.

  ## Main results

  * `tryAllocateInRv64B`, `tryAllocateInRv64W`, `tryAllocateInB`, `tryAllocateInW`, `growOne*B`, `growOne*W`
-/

import Rv64mc.Table.BoolB1a
import Rv64mc.Table.VecT
import Rv64mc.Proof.Runtime.TryAllocateInB
import Rv64mc.Proof.Runtime.GrowOneB

namespace Rv64mc.Table.BoolB1a2

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Runtime

variable (env : Env)

theorem tryAllocateInRv64B (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr) :
    TryAllocateInB.TryAllocRv64SpecB env (liftProg fns) Idx.Alloc.RawVec.RawVecInner.TryAllocateInInVerifierRv64
      Needs.Alloc.RawVec.RawVecInner.TryAllocateInInVerifierRv64 :=
  TryAllocateInB.rv64_total env _ _ Alloc.RawVec.RawVecInner.TryAllocateInInVerifierRv64.link
    Alloc.RawVec.RawVecInner.TryAllocateInInVerifierRv64.tmpl_eq Alloc.RawVec.RawVecInner.TryAllocateInInVerifierRv64.wf
    (by decide) (BoolB0.allocB env hnext)

theorem tryAllocateInRv64W (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr) :
    HoldsT env (liftProg fns) Idx.Alloc.RawVec.RawVecInner.TryAllocateInInVerifierRv64
      Needs.Alloc.RawVec.RawVecInner.TryAllocateInInVerifierRv64 (TryAllocateInB.TryAllocRv64PreB env)
      (fun regs m r' m' => ((Spec.Runtime.TryAllocRv64Post env regs m r' m' ∧
        TryAllocateInT.OkBuf env (regs .x13).toNat regs m') ∧
        m'.getMem (Spec.Runtime.taTagAt (regs .x10)) = 0#64) ∧
        (env.next m').toNat ≤ (env.next m).toNat + TryAllocateInB.taBudgetRv64 regs m) Spec.Runtime.TryAllocOut :=
  TryAllocateInB.rv64_within (tryAllocateInRv64B env hnext) fun hE => tryAllocateInRv64B (env.lowerHeap hE) hnext

theorem tryAllocateInB (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr) :
    TryAllocateInB.TryAllocSpecZB env (liftProg fns) Idx.Alloc.RawVec.RawVecInner.TryAllocateInInVerifier
      Needs.Alloc.RawVec.RawVecInner.TryAllocateInInVerifier :=
  TryAllocateInB.total env _ _ Alloc.RawVec.RawVecInner.TryAllocateInInVerifier.link
    Alloc.RawVec.RawVecInner.TryAllocateInInVerifier.tmpl_eq Alloc.RawVec.RawVecInner.TryAllocateInInVerifier.wf
    (by decide) (by decide) (BoolB0.allocB env hnext) (VecT.memset env)

theorem tryAllocateInW (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr) :
    HoldsT env (liftProg fns) Idx.Alloc.RawVec.RawVecInner.TryAllocateInInVerifier
      Needs.Alloc.RawVec.RawVecInner.TryAllocateInInVerifier (TryAllocateInB.TryAllocPreB env)
      (fun regs m r' m' => ((Spec.Runtime.TryAllocPost env regs m r' m' ∧
        TryAllocateInT.TryAllocSafePost env regs m r' m' ∧ TryAllocateInT.OkBuf env (regs .x14).toNat regs m') ∧
        m'.getMem (Spec.Runtime.taTagAt (regs .x10)) = 0#64) ∧
        (env.next m').toNat ≤ (env.next m).toNat + TryAllocateInB.taBudget regs m) Spec.Runtime.TryAllocOut :=
  TryAllocateInB.within (tryAllocateInB env hnext) fun hE => tryAllocateInB (env.lowerHeap hE) hnext

theorem growOneColumnClaimB (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr) :
    GrowOneB.GrowOneSpecB env Layouts.ColumnClaim.byteAlign Layouts.ColumnClaim.byteSize (liftProg fns)
      Idx.Alloc.RawVec.RawVecColumnClaim.GrowOne Needs.Alloc.RawVec.RawVecColumnClaim.GrowOne :=
  GrowOneB.columnClaim_total Alloc.RawVec.RawVecColumnClaim.GrowOne.link Alloc.RawVec.RawVecColumnClaim.GrowOne.tmpl_eq
    Alloc.RawVec.RawVecColumnClaim.GrowOne.wf (BoolB1a.growAmortizedB env hnext)
    (HoldsT.mono_need (RuntimeT.handleError env) (by decide))

theorem growOneColumnClaimW (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr) :
    HoldsT env (liftProg fns) Idx.Alloc.RawVec.RawVecColumnClaim.GrowOne Needs.Alloc.RawVec.RawVecColumnClaim.GrowOne
      (GrowOneB.GrowOnePreB env Layouts.ColumnClaim.byteAlign Layouts.ColumnClaim.byteSize)
      (fun regs m r' m' => GrowOneB.GrowOnePostB env Layouts.ColumnClaim.byteSize regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + GrowOneB.growOneBudget Layouts.ColumnClaim.byteSize regs m)
      Spec.Runtime.GrowOut :=
  GrowOneB.within (growOneColumnClaimB env hnext) fun hE => growOneColumnClaimB (env.lowerHeap hE) hnext

theorem growOneEB (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr) :
    GrowOneB.GrowOneSpecB env Layouts.E.byteAlign Layouts.E.byteSize (liftProg fns)
      Idx.Alloc.RawVec.RawVecE.GrowOne Needs.Alloc.RawVec.RawVecE.GrowOne :=
  GrowOneB.e_total Alloc.RawVec.RawVecE.GrowOne.link Alloc.RawVec.RawVecE.GrowOne.tmpl_eq
    Alloc.RawVec.RawVecE.GrowOne.wf (BoolB1a.growAmortizedB env hnext)
    (HoldsT.mono_need (RuntimeT.handleError env) (by decide))

theorem growOneEW (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr) :
    HoldsT env (liftProg fns) Idx.Alloc.RawVec.RawVecE.GrowOne Needs.Alloc.RawVec.RawVecE.GrowOne
      (GrowOneB.GrowOnePreB env Layouts.E.byteAlign Layouts.E.byteSize)
      (fun regs m r' m' => GrowOneB.GrowOnePostB env Layouts.E.byteSize regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + GrowOneB.growOneBudget Layouts.E.byteSize regs m)
      Spec.Runtime.GrowOut :=
  GrowOneB.within (growOneEB env hnext) fun hE => growOneEB (env.lowerHeap hE) hnext

theorem growOneFoldRoundB (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr) :
    GrowOneB.GrowOneSpecB env Layouts.FoldRound.byteAlign Layouts.FoldRound.byteSize (liftProg fns)
      Idx.Alloc.RawVec.RawVecFoldRound.GrowOne Needs.Alloc.RawVec.RawVecFoldRound.GrowOne :=
  GrowOneB.foldRound_total Alloc.RawVec.RawVecFoldRound.GrowOne.link Alloc.RawVec.RawVecFoldRound.GrowOne.tmpl_eq
    Alloc.RawVec.RawVecFoldRound.GrowOne.wf (BoolB1a.growAmortizedB env hnext)
    (HoldsT.mono_need (RuntimeT.handleError env) (by decide))

theorem growOneFoldRoundW (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr) :
    HoldsT env (liftProg fns) Idx.Alloc.RawVec.RawVecFoldRound.GrowOne Needs.Alloc.RawVec.RawVecFoldRound.GrowOne
      (GrowOneB.GrowOnePreB env Layouts.FoldRound.byteAlign Layouts.FoldRound.byteSize)
      (fun regs m r' m' => GrowOneB.GrowOnePostB env Layouts.FoldRound.byteSize regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + GrowOneB.growOneBudget Layouts.FoldRound.byteSize regs m)
      Spec.Runtime.GrowOut :=
  GrowOneB.within (growOneFoldRoundB env hnext) fun hE => growOneFoldRoundB (env.lowerHeap hE) hnext

theorem growOneGluedClaimB (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr) :
    GrowOneB.GrowOneSpecB env Layouts.GluedClaim.byteAlign Layouts.GluedClaim.byteSize (liftProg fns)
      Idx.Alloc.RawVec.RawVecGluedClaim.GrowOne Needs.Alloc.RawVec.RawVecGluedClaim.GrowOne :=
  GrowOneB.gluedClaim_total Alloc.RawVec.RawVecGluedClaim.GrowOne.link Alloc.RawVec.RawVecGluedClaim.GrowOne.tmpl_eq
    Alloc.RawVec.RawVecGluedClaim.GrowOne.wf (BoolB1a.growAmortizedB env hnext)
    (HoldsT.mono_need (RuntimeT.handleError env) (by decide))

theorem growOneGluedClaimW (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr) :
    HoldsT env (liftProg fns) Idx.Alloc.RawVec.RawVecGluedClaim.GrowOne Needs.Alloc.RawVec.RawVecGluedClaim.GrowOne
      (GrowOneB.GrowOnePreB env Layouts.GluedClaim.byteAlign Layouts.GluedClaim.byteSize)
      (fun regs m r' m' => GrowOneB.GrowOnePostB env Layouts.GluedClaim.byteSize regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + GrowOneB.growOneBudget Layouts.GluedClaim.byteSize regs m)
      Spec.Runtime.GrowOut :=
  GrowOneB.within (growOneGluedClaimB env hnext) fun hE => growOneGluedClaimB (env.lowerHeap hE) hnext

theorem growOneKB (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr) :
    GrowOneB.GrowOneSpecB env Layouts.K.byteAlign Layouts.K.byteSize (liftProg fns)
      Idx.Alloc.RawVec.RawVecK.GrowOne Needs.Alloc.RawVec.RawVecK.GrowOne :=
  GrowOneB.k_total Alloc.RawVec.RawVecK.GrowOne.link Alloc.RawVec.RawVecK.GrowOne.tmpl_eq
    Alloc.RawVec.RawVecK.GrowOne.wf (BoolB1a.growAmortizedB env hnext)
    (HoldsT.mono_need (RuntimeT.handleError env) (by decide))

theorem growOneKW (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr) :
    HoldsT env (liftProg fns) Idx.Alloc.RawVec.RawVecK.GrowOne Needs.Alloc.RawVec.RawVecK.GrowOne
      (GrowOneB.GrowOnePreB env Layouts.K.byteAlign Layouts.K.byteSize)
      (fun regs m r' m' => GrowOneB.GrowOnePostB env Layouts.K.byteSize regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + GrowOneB.growOneBudget Layouts.K.byteSize regs m)
      Spec.Runtime.GrowOut :=
  GrowOneB.within (growOneKB env hnext) fun hE => growOneKB (env.lowerHeap hE) hnext

theorem growOneKVecU16B (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr) :
    GrowOneB.GrowOneSpecB env Layouts.KVecU16.byteAlign Layouts.KVecU16.byteSize (liftProg fns)
      Idx.Alloc.RawVec.RawVecTKVecU16E.GrowOne Needs.Alloc.RawVec.RawVecTKVecU16E.GrowOne :=
  GrowOneB.kVecU16_total Alloc.RawVec.RawVecTKVecU16E.GrowOne.link Alloc.RawVec.RawVecTKVecU16E.GrowOne.tmpl_eq
    Alloc.RawVec.RawVecTKVecU16E.GrowOne.wf (BoolB1a.growAmortizedB env hnext)
    (HoldsT.mono_need (RuntimeT.handleError env) (by decide))

theorem growOneKVecU16W (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr) :
    HoldsT env (liftProg fns) Idx.Alloc.RawVec.RawVecTKVecU16E.GrowOne Needs.Alloc.RawVec.RawVecTKVecU16E.GrowOne
      (GrowOneB.GrowOnePreB env Layouts.KVecU16.byteAlign Layouts.KVecU16.byteSize)
      (fun regs m r' m' => GrowOneB.GrowOnePostB env Layouts.KVecU16.byteSize regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + GrowOneB.growOneBudget Layouts.KVecU16.byteSize regs m)
      Spec.Runtime.GrowOut :=
  GrowOneB.within (growOneKVecU16B env hnext) fun hE => growOneKVecU16B (env.lowerHeap hE) hnext

theorem growOneStackClaimB (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr) :
    GrowOneB.GrowOneSpecB env Layouts.StackClaim.byteAlign Layouts.StackClaim.byteSize (liftProg fns)
      Idx.Alloc.RawVec.RawVecTStackWeightEE.GrowOne Needs.Alloc.RawVec.RawVecTStackWeightEE.GrowOne :=
  GrowOneB.stackClaim_total Alloc.RawVec.RawVecTStackWeightEE.GrowOne.link
    Alloc.RawVec.RawVecTStackWeightEE.GrowOne.tmpl_eq
    Alloc.RawVec.RawVecTStackWeightEE.GrowOne.wf (BoolB1a.growAmortizedB env hnext)
    (HoldsT.mono_need (RuntimeT.handleError env) (by decide))

theorem growOneStackClaimW (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr) :
    HoldsT env (liftProg fns) Idx.Alloc.RawVec.RawVecTStackWeightEE.GrowOne
      Needs.Alloc.RawVec.RawVecTStackWeightEE.GrowOne
      (GrowOneB.GrowOnePreB env Layouts.StackClaim.byteAlign Layouts.StackClaim.byteSize)
      (fun regs m r' m' => GrowOneB.GrowOnePostB env Layouts.StackClaim.byteSize regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + GrowOneB.growOneBudget Layouts.StackClaim.byteSize regs m)
      Spec.Runtime.GrowOut :=
  GrowOneB.within (growOneStackClaimB env hnext) fun hE => growOneStackClaimB (env.lowerHeap hE) hnext

theorem growOneVecEVecEB (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr) :
    GrowOneB.GrowOneSpecB env Layouts.VecEVecE.byteAlign Layouts.VecEVecE.byteSize (liftProg fns)
      Idx.Alloc.RawVec.RawVecTVecEVecEE.GrowOne Needs.Alloc.RawVec.RawVecTVecEVecEE.GrowOne :=
  GrowOneB.vecEVecE_total Alloc.RawVec.RawVecTVecEVecEE.GrowOne.link Alloc.RawVec.RawVecTVecEVecEE.GrowOne.tmpl_eq
    Alloc.RawVec.RawVecTVecEVecEE.GrowOne.wf (BoolB1a.growAmortizedB env hnext)
    (HoldsT.mono_need (RuntimeT.handleError env) (by decide))

theorem growOneVecEVecEW (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr) :
    HoldsT env (liftProg fns) Idx.Alloc.RawVec.RawVecTVecEVecEE.GrowOne Needs.Alloc.RawVec.RawVecTVecEVecEE.GrowOne
      (GrowOneB.GrowOnePreB env Layouts.VecEVecE.byteAlign Layouts.VecEVecE.byteSize)
      (fun regs m r' m' => GrowOneB.GrowOnePostB env Layouts.VecEVecE.byteSize regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + GrowOneB.growOneBudget Layouts.VecEVecE.byteSize regs m)
      Spec.Runtime.GrowOut :=
  GrowOneB.within (growOneVecEVecEB env hnext) fun hE => growOneVecEVecEB (env.lowerHeap hE) hnext

theorem growOneVecUsizeEB (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr) :
    GrowOneB.GrowOneSpecB env Layouts.VecUsizeE.byteAlign Layouts.VecUsizeE.byteSize (liftProg fns)
      Idx.Alloc.RawVec.RawVecTVecUsizeEE.GrowOne Needs.Alloc.RawVec.RawVecTVecUsizeEE.GrowOne :=
  GrowOneB.vecUsizeE_total Alloc.RawVec.RawVecTVecUsizeEE.GrowOne.link Alloc.RawVec.RawVecTVecUsizeEE.GrowOne.tmpl_eq
    Alloc.RawVec.RawVecTVecUsizeEE.GrowOne.wf (BoolB1a.growAmortizedB env hnext)
    (HoldsT.mono_need (RuntimeT.handleError env) (by decide))

theorem growOneVecUsizeEW (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr) :
    HoldsT env (liftProg fns) Idx.Alloc.RawVec.RawVecTVecUsizeEE.GrowOne Needs.Alloc.RawVec.RawVecTVecUsizeEE.GrowOne
      (GrowOneB.GrowOnePreB env Layouts.VecUsizeE.byteAlign Layouts.VecUsizeE.byteSize)
      (fun regs m r' m' => GrowOneB.GrowOnePostB env Layouts.VecUsizeE.byteSize regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + GrowOneB.growOneBudget Layouts.VecUsizeE.byteSize regs m)
      Spec.Runtime.GrowOut :=
  GrowOneB.within (growOneVecUsizeEB env hnext) fun hE => growOneVecUsizeEB (env.lowerHeap hE) hnext

theorem growOneU16B (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr) :
    GrowOneB.GrowOneSpecB env 2 2 (liftProg fns)
      Idx.Alloc.RawVec.RawVecU16.GrowOne Needs.Alloc.RawVec.RawVecU16.GrowOne :=
  GrowOneB.u16_total Alloc.RawVec.RawVecU16.GrowOne.link Alloc.RawVec.RawVecU16.GrowOne.tmpl_eq
    Alloc.RawVec.RawVecU16.GrowOne.wf (BoolB1a.growAmortizedB env hnext)
    (HoldsT.mono_need (RuntimeT.handleError env) (by decide))

theorem growOneU16W (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr) :
    HoldsT env (liftProg fns) Idx.Alloc.RawVec.RawVecU16.GrowOne Needs.Alloc.RawVec.RawVecU16.GrowOne
      (GrowOneB.GrowOnePreB env 2 2)
      (fun regs m r' m' => GrowOneB.GrowOnePostB env 2 regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + GrowOneB.growOneBudget 2 regs m)
      Spec.Runtime.GrowOut :=
  GrowOneB.within (growOneU16B env hnext) fun hE => growOneU16B (env.lowerHeap hE) hnext

theorem growOneU64B (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr) :
    GrowOneB.GrowOneSpecB env 8 8 (liftProg fns)
      Idx.Alloc.RawVec.RawVecU64.GrowOne Needs.Alloc.RawVec.RawVecU64.GrowOne :=
  GrowOneB.u64_total Alloc.RawVec.RawVecU64.GrowOne.link Alloc.RawVec.RawVecU64.GrowOne.tmpl_eq
    Alloc.RawVec.RawVecU64.GrowOne.wf (BoolB1a.growAmortizedB env hnext)
    (HoldsT.mono_need (RuntimeT.handleError env) (by decide))

theorem growOneU64W (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr) :
    HoldsT env (liftProg fns) Idx.Alloc.RawVec.RawVecU64.GrowOne Needs.Alloc.RawVec.RawVecU64.GrowOne
      (GrowOneB.GrowOnePreB env 8 8)
      (fun regs m r' m' => GrowOneB.GrowOnePostB env 8 regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + GrowOneB.growOneBudget 8 regs m)
      Spec.Runtime.GrowOut :=
  GrowOneB.within (growOneU64B env hnext) fun hE => growOneU64B (env.lowerHeap hE) hnext

theorem growOneUsizeB (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr) :
    GrowOneB.GrowOneSpecB env 8 8 (liftProg fns)
      Idx.Alloc.RawVec.RawVecUsize.GrowOne Needs.Alloc.RawVec.RawVecUsize.GrowOne :=
  GrowOneB.usize_total Alloc.RawVec.RawVecUsize.GrowOne.link Alloc.RawVec.RawVecUsize.GrowOne.tmpl_eq
    Alloc.RawVec.RawVecUsize.GrowOne.wf (BoolB1a.growAmortizedB env hnext)
    (HoldsT.mono_need (RuntimeT.handleError env) (by decide))

theorem growOneUsizeW (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr) :
    HoldsT env (liftProg fns) Idx.Alloc.RawVec.RawVecUsize.GrowOne Needs.Alloc.RawVec.RawVecUsize.GrowOne
      (GrowOneB.GrowOnePreB env 8 8)
      (fun regs m r' m' => GrowOneB.GrowOnePostB env 8 regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + GrowOneB.growOneBudget 8 regs m)
      Spec.Runtime.GrowOut :=
  GrowOneB.within (growOneUsizeB env hnext) fun hE => growOneUsizeB (env.lowerHeap hE) hnext

theorem growOneVecFormB (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr) :
    GrowOneB.GrowOneSpecB env Layouts.Vec.byteAlign Layouts.Vec.byteSize (liftProg fns)
      Idx.Alloc.RawVec.RawVecVecForm.GrowOne Needs.Alloc.RawVec.RawVecVecForm.GrowOne :=
  GrowOneB.vecForm_total Alloc.RawVec.RawVecVecForm.GrowOne.link Alloc.RawVec.RawVecVecForm.GrowOne.tmpl_eq
    Alloc.RawVec.RawVecVecForm.GrowOne.wf (BoolB1a.growAmortizedB env hnext)
    (HoldsT.mono_need (RuntimeT.handleError env) (by decide))

theorem growOneVecFormW (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr) :
    HoldsT env (liftProg fns) Idx.Alloc.RawVec.RawVecVecForm.GrowOne Needs.Alloc.RawVec.RawVecVecForm.GrowOne
      (GrowOneB.GrowOnePreB env Layouts.Vec.byteAlign Layouts.Vec.byteSize)
      (fun regs m r' m' => GrowOneB.GrowOnePostB env Layouts.Vec.byteSize regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + GrowOneB.growOneBudget Layouts.Vec.byteSize regs m)
      Spec.Runtime.GrowOut :=
  GrowOneB.within (growOneVecFormB env hnext) fun hE => growOneVecFormB (env.lowerHeap hE) hnext

end Rv64mc.Table.BoolB1a2

/-- info: 'Rv64mc.Table.BoolB1a2.tryAllocateInRv64B' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1a2.tryAllocateInRv64B

/-- info: 'Rv64mc.Table.BoolB1a2.tryAllocateInRv64W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1a2.tryAllocateInRv64W

/-- info: 'Rv64mc.Table.BoolB1a2.tryAllocateInB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1a2.tryAllocateInB

/-- info: 'Rv64mc.Table.BoolB1a2.tryAllocateInW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1a2.tryAllocateInW

/-- info: 'Rv64mc.Table.BoolB1a2.growOneColumnClaimB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1a2.growOneColumnClaimB

/-- info: 'Rv64mc.Table.BoolB1a2.growOneColumnClaimW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1a2.growOneColumnClaimW

/-- info: 'Rv64mc.Table.BoolB1a2.growOneEB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1a2.growOneEB

/-- info: 'Rv64mc.Table.BoolB1a2.growOneEW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1a2.growOneEW

/-- info: 'Rv64mc.Table.BoolB1a2.growOneFoldRoundB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1a2.growOneFoldRoundB

/-- info: 'Rv64mc.Table.BoolB1a2.growOneFoldRoundW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1a2.growOneFoldRoundW

/-- info: 'Rv64mc.Table.BoolB1a2.growOneGluedClaimB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1a2.growOneGluedClaimB

/-- info: 'Rv64mc.Table.BoolB1a2.growOneGluedClaimW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1a2.growOneGluedClaimW

/-- info: 'Rv64mc.Table.BoolB1a2.growOneKB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1a2.growOneKB

/-- info: 'Rv64mc.Table.BoolB1a2.growOneKW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1a2.growOneKW

/-- info: 'Rv64mc.Table.BoolB1a2.growOneKVecU16B' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1a2.growOneKVecU16B

/-- info: 'Rv64mc.Table.BoolB1a2.growOneKVecU16W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1a2.growOneKVecU16W

/-- info: 'Rv64mc.Table.BoolB1a2.growOneStackClaimB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1a2.growOneStackClaimB

/-- info: 'Rv64mc.Table.BoolB1a2.growOneStackClaimW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1a2.growOneStackClaimW

/-- info: 'Rv64mc.Table.BoolB1a2.growOneVecEVecEB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1a2.growOneVecEVecEB

/-- info: 'Rv64mc.Table.BoolB1a2.growOneVecEVecEW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1a2.growOneVecEVecEW

/-- info: 'Rv64mc.Table.BoolB1a2.growOneVecUsizeEB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1a2.growOneVecUsizeEB

/-- info: 'Rv64mc.Table.BoolB1a2.growOneVecUsizeEW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1a2.growOneVecUsizeEW

/-- info: 'Rv64mc.Table.BoolB1a2.growOneU16B' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1a2.growOneU16B

/-- info: 'Rv64mc.Table.BoolB1a2.growOneU16W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1a2.growOneU16W

/-- info: 'Rv64mc.Table.BoolB1a2.growOneU64B' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1a2.growOneU64B

/-- info: 'Rv64mc.Table.BoolB1a2.growOneU64W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1a2.growOneU64W

/-- info: 'Rv64mc.Table.BoolB1a2.growOneUsizeB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1a2.growOneUsizeB

/-- info: 'Rv64mc.Table.BoolB1a2.growOneUsizeW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1a2.growOneUsizeW

/-- info: 'Rv64mc.Table.BoolB1a2.growOneVecFormB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1a2.growOneVecFormB

/-- info: 'Rv64mc.Table.BoolB1a2.growOneVecFormW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1a2.growOneVecFormW
