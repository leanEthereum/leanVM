/-
  Rv64mc.Proof.Alloc.ImageM

  **The allocator's contracts at the faithful image from `memcpy`'s alone**: `alloc_image` with its `HaltH` and
  `AbortsH` hypotheses discharged at the image (`Alloc/Halt.lean`), so the only machine hypothesis left is `MemcpyH`.
  `capacity_overflow` aborts at every stack, so the grows' bound on its need drops out (taken at `0`).

  ## Main results

  * `alloc_image_m`
-/

import Rv64mc.Proof.Alloc.Image
import Rv64mc.Proof.Alloc.Halt

namespace Rv64mc.Proof.Alloc

open MachineChecked.RiscV.Lift Rv64mc.Proof.Alloc.Hyps
open Rv64mc.Proof.Alloc.AllocateFirstFit (AffSpecT)
open Rv64mc.Proof.Alloc.Deallocate (DeallocSpecTC)
open Rv64mc.Proof.BytecodeNew (MemcpyH)

/-- **Every allocator contract holds at the faithful image**, from `memcpy`'s contract alone: `alloc_image`'s
conclusion, with `halt` and `capacity_overflow` proved to abort at the image. -/
theorem alloc_image_m (env : EnvH) {needM : Nat}
    (hM : MemcpyH env (liftProg Gen.fns) Gen.Idx.Memcpy needM) :
    AffSpecT env (liftProg Gen.fns) Gen.Idx.LinkedListAllocator.Hole.HoleList.AllocateFirstFit ∧
    (∀ need, 80 ≤ need →
      DeallocSpecTC env (liftProg Gen.fns) Gen.Idx.LinkedListAllocator.Hole.HoleList.Deallocate need) ∧
    (∀ need, 48 ≤ need → RustAllocSpecT env (liftProg Gen.fns) Gen.Idx.Rustc.RustAlloc need) ∧
    (∀ need, 96 + needM ≤ need → 176 ≤ need →
      FinishGrowSpecT env (liftProg Gen.fns) Gen.Idx.Alloc.RawVec.RawVecInner.FinishGrow need) ∧
    (∀ need, 144 + needM ≤ need → 224 ≤ need →
      GrowOneSpecT env 2 2 (liftProg Gen.fns) Gen.Idx.Alloc.RawVec.RawVecU16.GrowOne need ∧
      GrowOneSpecT env 8 8 (liftProg Gen.fns) Gen.Idx.Alloc.RawVec.RawVecK.GrowOne need ∧
      GrowOneSpecT env 8 16 (liftProg Gen.fns) Gen.Idx.Alloc.RawVec.RawVecE.GrowOne need ∧
      GrowOneSpecT env 8 24 (liftProg Gen.fns) Gen.Idx.Alloc.RawVec.RawVecVecForm.GrowOne need ∧
      GrowOneSpecT env 8 32 (liftProg Gen.fns) Gen.Idx.Alloc.RawVec.RawVecFoldRound.GrowOne need ∧
      GrowOneSpecT env 8 40 (liftProg Gen.fns) Gen.Idx.Alloc.RawVec.RawVecTVecUsizeEE.GrowOne need ∧
      GrowOneSpecT env 8 48 (liftProg Gen.fns) Gen.Idx.Alloc.RawVec.RawVecColumnClaim.GrowOne need ∧
      GrowOneSpecT env 8 80 (liftProg Gen.fns) Gen.Idx.Alloc.RawVec.RawVecGluedClaim.GrowOne need ∧
      DoReserveSpecT env (liftProg Gen.fns) Gen.Idx.Alloc.RawVec.RawVecInnerAny.Reserve.DoReserveAndHandleGlobal
        need) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ :=
    alloc_image env hM (Halt.halt_image env) (Halt.capacity_overflow_image env 0)
  exact ⟨h1, h2, h3, h4, fun need ha hb => h5 need ha hb (by omega)⟩

end Rv64mc.Proof.Alloc

/-- info: 'Rv64mc.Proof.Alloc.alloc_image_m' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Alloc.alloc_image_m
