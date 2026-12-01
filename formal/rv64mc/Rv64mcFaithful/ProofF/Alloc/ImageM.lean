/-
  Rv64mcFaithful.ProofF.Alloc.ImageM

  **The allocator's contracts at the faithful image from `memcpy`'s alone**: `alloc_image` with its `HaltH` and
  `AbortsH` hypotheses discharged at the image (`Alloc/Halt.lean`), so the only machine hypothesis left is `MemcpyH`.
  `capacity_overflow` aborts at every stack, so the grows' bound on its need drops out (taken at `0`).

  ## Main results

  * `alloc_image_m`
-/

import Rv64mcFaithful.ProofF.Alloc.Image
import Rv64mcFaithful.ProofF.Alloc.Halt

namespace Rv64mc.ProofF.Alloc

open MachineChecked.RiscV.Lift Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT)
open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC)
open Rv64mc.ProofF.BytecodeNew (MemcpyH)

/-- **Every allocator contract holds at the faithful image**, from `memcpy`'s contract alone: `alloc_image`'s
conclusion, with `halt` and `capacity_overflow` proved to abort at the image. -/
theorem alloc_image_m (env : EnvH) {needM : Nat}
    (hM : MemcpyH env (liftProg GenF.fns) GenF.Idx.Memcpy needM) :
    AffSpecT env (liftProg GenF.fns) GenF.Idx.LinkedListAllocator.Hole.HoleList.AllocateFirstFit ∧
    (∀ need, 80 ≤ need →
      DeallocSpecTC env (liftProg GenF.fns) GenF.Idx.LinkedListAllocator.Hole.HoleList.Deallocate need) ∧
    (∀ need, 48 ≤ need → RustAllocSpecT env (liftProg GenF.fns) GenF.Idx.Rustc.RustAlloc need) ∧
    (∀ need, 96 + needM ≤ need → 176 ≤ need →
      FinishGrowSpecT env (liftProg GenF.fns) GenF.Idx.Alloc.RawVec.RawVecInner.FinishGrow need) ∧
    (∀ need, 144 + needM ≤ need → 224 ≤ need →
      GrowOneSpecT env 2 2 (liftProg GenF.fns) GenF.Idx.Alloc.RawVec.RawVecU16.GrowOne need ∧
      GrowOneSpecT env 8 8 (liftProg GenF.fns) GenF.Idx.Alloc.RawVec.RawVecK.GrowOne need ∧
      GrowOneSpecT env 8 16 (liftProg GenF.fns) GenF.Idx.Alloc.RawVec.RawVecE.GrowOne need ∧
      GrowOneSpecT env 8 24 (liftProg GenF.fns) GenF.Idx.Alloc.RawVec.RawVecVecForm.GrowOne need ∧
      GrowOneSpecT env 8 32 (liftProg GenF.fns) GenF.Idx.Alloc.RawVec.RawVecFoldRound.GrowOne need ∧
      GrowOneSpecT env 8 40 (liftProg GenF.fns) GenF.Idx.Alloc.RawVec.RawVecTVecUsizeEE.GrowOne need ∧
      GrowOneSpecT env 8 48 (liftProg GenF.fns) GenF.Idx.Alloc.RawVec.RawVecColumnClaim.GrowOne need ∧
      GrowOneSpecT env 8 80 (liftProg GenF.fns) GenF.Idx.Alloc.RawVec.RawVecGluedClaim.GrowOne need ∧
      DoReserveSpecT env (liftProg GenF.fns) GenF.Idx.Alloc.RawVec.RawVecInnerAny.Reserve.DoReserveAndHandleGlobal
        need) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ :=
    alloc_image env hM (Halt.halt_image env) (Halt.capacity_overflow_image env 0)
  exact ⟨h1, h2, h3, h4, fun need ha hb => h5 need ha hb (by omega)⟩

end Rv64mc.ProofF.Alloc

/-- info: 'Rv64mc.ProofF.Alloc.alloc_image_m' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Alloc.alloc_image_m
