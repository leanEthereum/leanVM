/-
  Rv64mc.Proof.Alloc.Image

  **The allocator's contracts at the faithful image** (batch P1, track B): every allocator contract the pilot and
  `Bytecode::new` take as a hypothesis holds of the image, from three contracts of code outside the allocator only.

  * proved with no hypothesis: `allocate_first_fit` (`AffSpecT`), `HoleList::deallocate` (`DeallocSpecTC`);
  * from `halt`'s contract: `__rust_alloc` (`RustAllocSpecT`);
  * from `memcpy`'s and `halt`'s: `finish_grow` (`FinishGrowSpecT`);
  * from those and `capacity_overflow`'s (`AbortsH`, through `handle_error`): the eight `grow_one`s
    (`GrowOneSpecT`) and `do_reserve_and_handle` (`DoReserveSpecT`).

  The remaining hypotheses are exactly `MemcpyH` (at `memcpy`), `HaltH` (at `halt`) and `AbortsH` (at
  `capacity_overflow`), each fuzzed against the image's machine code (`campaign/faithful/contract-fuzz/`). Each
  contract holds at every stack need above its frame and its callees'.

  ## Main results

  * `alloc_image`
-/

import Rv64mc.Proof.Alloc.RustAlloc
import Rv64mc.Proof.Alloc.FinishGrow
import Rv64mc.Proof.Alloc.GrowOne
import Rv64mc.Proof.Alloc.DoReserve

namespace Rv64mc.Proof.Alloc

open MachineChecked.RiscV.Lift Rv64mc.Proof.Alloc.Hyps
open Rv64mc.Proof.Alloc.AllocateFirstFit (AffSpecT)
open Rv64mc.Proof.Alloc.Deallocate (DeallocSpecTC)
open Rv64mc.Proof.BytecodeNew (MemcpyH)

/-- **Every allocator contract holds at the faithful image**, on the image's allocator, from `memcpy`'s, `halt`'s and
`capacity_overflow`'s contracts: `allocate_first_fit`, `deallocate` (80 bytes of stack), `__rust_alloc` (48),
`finish_grow` (96 above `memcpy`'s and `deallocate`'s), each `grow_one` and `do_reserve_and_handle` (48 above
`finish_grow`'s and `capacity_overflow`'s). -/
theorem alloc_image (env : EnvH) {needM needC : Nat}
    (hM : MemcpyH env (liftProg Gen.fns) Gen.Idx.Memcpy needM)
    (hH : HaltH env (liftProg Gen.fns) Gen.Idx.VerifierRv64.Halt)
    (hC : AbortsH env (liftProg Gen.fns) Gen.Idx.Alloc.RawVec.CapacityOverflow needC) :
    AffSpecT env (liftProg Gen.fns) Gen.Idx.LinkedListAllocator.Hole.HoleList.AllocateFirstFit ∧
    (∀ need, 80 ≤ need →
      DeallocSpecTC env (liftProg Gen.fns) Gen.Idx.LinkedListAllocator.Hole.HoleList.Deallocate need) ∧
    (∀ need, 48 ≤ need → RustAllocSpecT env (liftProg Gen.fns) Gen.Idx.Rustc.RustAlloc need) ∧
    (∀ need, 96 + needM ≤ need → 176 ≤ need →
      FinishGrowSpecT env (liftProg Gen.fns) Gen.Idx.Alloc.RawVec.RawVecInner.FinishGrow need) ∧
    (∀ need, 144 + needM ≤ need → 224 ≤ need → 48 + needC ≤ need →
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
  have hE := HandleError.total_image env hC
  refine ⟨AllocateFirstFit.total_image env, fun need hn => Deallocate.total_image env hn,
    fun need hn => RustAlloc.total_image env hn hH, fun need h1 h2 => FinishGrow.total_image env h1 h2 hM hH,
    fun need h1 h2 h3 => ?_⟩
  have hF := FinishGrow.total_image (need := need - 48) env (by omega) (by omega) hM hH
  have hF' : 48 + (need - 48) ≤ need := by omega
  exact ⟨GrowOne.total_image_u16 env hF' h3 hF hE, GrowOne.total_image_k env hF' h3 hF hE,
    GrowOne.total_image_e env hF' h3 hF hE, GrowOne.total_image_vecForm env hF' h3 hF hE,
    GrowOne.total_image_foldRound env hF' h3 hF hE, GrowOne.total_image_tVecUsizeEE env hF' h3 hF hE,
    GrowOne.total_image_columnClaim env hF' h3 hF hE, GrowOne.total_image_gluedClaim env hF' h3 hF hE,
    DoReserve.total_image env hF' h3 hF hE⟩

end Rv64mc.Proof.Alloc

/-- info: 'Rv64mc.Proof.Alloc.alloc_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Alloc.alloc_image
