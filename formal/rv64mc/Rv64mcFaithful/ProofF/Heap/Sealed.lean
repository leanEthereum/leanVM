/-
  Rv64mcFaithful.ProofF.Heap.Sealed

  **Reading lemmas for the allocator's exact posts.** Each exact callee post is a `match` (or an `if`) on the
  model's step: `AffPost` on `firstFit`, `RustAllocPost` on `galloc`, `FinishGrowPost` on `GrowOvf` then `fgStep`,
  `GrowPost` on `growStep`, `DeallocPost` on `HoleList.deallocate`. A continuation that knows the model's result
  reads the post through the lemma of that case instead of unfolding the `match`: `…_some` (the model succeeds) and
  `…_none` (it fails, where the post is `False` or the `Err` branch's). The posts themselves are unchanged.

  ## Main results

  * `affPost_some`, `affPost_none`
  * `rustAllocPost_some`, `rustAllocPost_none`
  * `finishGrowPost_ovf`, `finishGrowPost_some`, `finishGrowPost_none`
  * `growPost_some`, `growPost_none`
  * `deallocPost_some`, `deallocPost_none`
-/

import Rv64mcFaithful.ProofF.Alloc.DeallocateDefs

namespace Rv64mc.ProofF.Heap

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffPost)
open Rv64mc.ProofF.Alloc.Hyps

variable {env : EnvH} {regs r' : Reg → Word} {m m' : MachineState}

/-! ## `allocate_first_fit` -/

theorem affPost_some {hs hs' : List Hole} {p : Nat}
    (h : firstFit hs (alignSize (regs .x13).toNat) (regs .x12).toNat = some (p, hs')) :
    AffPost hs regs m r' m' ↔
      memNat m' (regs .x10).toNat = p ∧ memNat m' ((regs .x10).toNat + 8) = (regs .x12).toNat ∧
        memNat m' ((regs .x10).toNat + 16) = alignSize (regs .x13).toNat ∧
        HolesAt (memNat m') 0 8 ((regs .x11).toNat + 8) hs' := by
  unfold AffPost; rw [h]

theorem affPost_none {hs : List Hole} (h : firstFit hs (alignSize (regs .x13).toNat) (regs .x12).toNat = none) :
    AffPost hs regs m r' m' ↔
      memNat m' ((regs .x10).toNat + 8) = 0 ∧ HolesAt (memNat m') 0 8 ((regs .x11).toNat + 8) hs := by
  unfold AffPost; rw [h]

/-! ## `__rust_alloc` -/

theorem rustAllocPost_some {g g' : LHeap} {p : Nat} (h : galloc g (regs .x10).toNat (regs .x11).toNat = some (p, g')) :
    RustAllocPost env g regs m r' m' ↔ (r' .x10).toNat = p ∧ AllocMem env.alloc m' g' := by
  unfold RustAllocPost; rw [h]

theorem rustAllocPost_none {g : LHeap} (h : galloc g (regs .x10).toNat (regs .x11).toNat = none) :
    RustAllocPost env g regs m r' m' ↔ False := by
  unfold RustAllocPost; rw [h]

/-! ## `finish_grow` -/

theorem finishGrowPost_ovf {g : LHeap} (h : GrowOvf (regs .x13).toNat (regs .x14).toNat (regs .x15).toNat) :
    FinishGrowPost env g regs m r' m' ↔
      memNat m' (regs .x10).toNat = 1 ∧ memNat m' ((regs .x10).toNat + 8) = 0 ∧ AllocMem env.alloc m' g := by
  unfold FinishGrowPost; simp only [h, ↓reduceIte]

theorem finishGrowPost_some {g g' : LHeap} {q : Nat}
    (ho : ¬ GrowOvf (regs .x13).toNat (regs .x14).toNat (regs .x15).toNat) (h : fgStep g regs = some (q, g')) :
    FinishGrowPost env g regs m r' m' ↔
      memNat m' (regs .x10).toNat = 0 ∧ memNat m' ((regs .x10).toNat + 8) = q ∧
        memNat m' ((regs .x10).toNat + 16) = (regs .x15).toNat * (regs .x13).toNat ∧ AllocMem env.alloc m' g' ∧
        Copied m m' (regs .x12).toNat q ((regs .x15).toNat * (regs .x11).toNat) := by
  unfold FinishGrowPost; simp only [ho, ↓reduceIte, h]

theorem finishGrowPost_none {g : LHeap} (ho : ¬ GrowOvf (regs .x13).toNat (regs .x14).toNat (regs .x15).toNat)
    (h : fgStep g regs = none) : FinishGrowPost env g regs m r' m' ↔ False := by
  unfold FinishGrowPost; simp only [ho, ↓reduceIte, h]

/-! ## A grow -/

theorem growPost_some {al sz nc q : Nat} {g g' : LHeap}
    (h : growStep g (hdrCap regs m) (hdrPtr regs m) nc al sz = some (q, g')) :
    GrowPost env al sz nc g regs m r' m' ↔
      ¬ GrowOvf nc al sz ∧ memNat m' (regs .x10).toNat = nc ∧ memNat m' ((regs .x10).toNat + 8) = q ∧
        AllocMem env.alloc m' g' ∧ Copied m m' (hdrPtr regs m) q (sz * hdrCap regs m) := by
  unfold GrowPost; rw [h]

theorem growPost_none {al sz nc : Nat} {g : LHeap} (h : growStep g (hdrCap regs m) (hdrPtr regs m) nc al sz = none) :
    GrowPost env al sz nc g regs m r' m' ↔ False := by
  unfold GrowPost; rw [h]; simp

/-! ## `deallocate` -/

theorem deallocPost_some {l l' : HoleList}
    (h : l.deallocate (regs .x11).toNat (alignSize (regs .x13).toNat) = some l') :
    DeallocPost l regs m r' m' ↔
      HolesAt (memNat m') 0 8 ((regs .x10).toNat + 8) l'.holes ∧ r' .x10 = regs .x12 ∧
        (r' .x11).toNat = alignSize (regs .x13).toNat := by
  unfold DeallocPost; rw [h]

theorem deallocPost_none {l : HoleList} (h : l.deallocate (regs .x11).toNat (alignSize (regs .x13).toNat) = none) :
    DeallocPost l regs m r' m' ↔ False := by
  unfold DeallocPost; rw [h]

/-! ## Axioms -/

/-- info: 'Rv64mc.ProofF.Heap.growPost_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms growPost_none

/-- info: 'Rv64mc.ProofF.Heap.finishGrowPost_some' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms finishGrowPost_some

end Rv64mc.ProofF.Heap
