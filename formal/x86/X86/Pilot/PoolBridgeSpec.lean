module

public import X86.Pilot.PoolBridgeKit

/-!
# `DispatchSpec` from the pool's contract

`dispatchSpec_of_poolK`: `PoolContractK Dp` (the end statement's `PoolContract` with the two facts it misses, see
`PoolBridgeKit`) gives `DispatchKit.DispatchSpec D` for every `D ≥ Dp`, by instantiating it with `P := Pre D F` and
`TQ m m2 := ∃ m1, TaskEntry Dp m m1 ∧ TaskOut F m 0 n m1 m2`: the single run over `0..n` is the join over the
one-range tiling (`Joined.one`).

`spec_of_pool`: the end statement's `PoolContract Dp` itself gives `DispatchKit.Post` without `Kept` (`Saved`'s
middle clause), the one fact it lacks for non-allocating families.
-/

namespace X86.Pilot.PoolBridge

open X86 X86.Sym X86.Pilot.DispatchKit
open X86.End (dispatchLabel stackWin TaskEntry)

@[expose] public section

variable [XHost] {Dp D : Nat}

/-- The task's run over `0..n` from the dispatch entry `m`, as `PoolContract`'s `TQ`. -/
def RunQ (F : Family) (m m2 : MachineData) : Prop :=
  ∃ m1, TaskEntry Dp m m1 ∧ TaskOut F m 0 (nOf m) m1 m2

/-- `Pre` gives the task's contract from every entry `PoolContract` may use. -/
theorem task_of_pre (hD : Dp ≤ D) {F : Family} {m : MachineData} (hm : Pre D F m) (hn : reg m .rdi ≠ 0)
    {E : MachineData → Prop} (hE : ∀ m1, E m1 → TaskEntry Dp m m1) :
    Spec (Int64.ofBitVec (reg m .rsi)) E (fun _ m2 ↦ RunQ (Dp := Dp) F m m2) := fun m1 he ↦
  Eventually.mono (hm.tasks 0 (nOf m) (nOf_pos hn) (Nat.le_refl _) m1
    (taskIn_of_entry hD hm.stack hm.apart (hE m1 he))) fun _ ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, m1, hE m1 he, h3⟩

/-- `PoolPost` over the run gives the join and the frame. -/
theorem joined_frame (hD : Dp ≤ D) {F : Family} {m m' : MachineData} (hm : Pre D F m)
    (hq : PoolPost Dp (RunQ (Dp := Dp) F) m m') :
    Joined F m m' ∧ SameOutside m.dmem m'.dmem (fun p ↦ F.out m 0 (nOf m) p ∨ Win D F m p) := by
  have hst := hm.stack
  have hS := hst.1
  have h8 := hst.2.1
  by_cases h0 : reg m .rdi = 0
  · refine ⟨Joined.zero (nOf_zero h0), (hq.1 h0).mono fun p hp ↦ .inr ?_⟩
    have := (inWin (by omega) (by omega)).mp hp
    exact (inWin hS (by omega)).mpr ⟨by omega, by omega⟩
  · obtain ⟨m2, ⟨m1, he, hout⟩, hag⟩ := hq.2.1 h0
    obtain ⟨hlo, hhi⟩ := entry_bounds (by omega) hst he
    refine ⟨Joined.one (nOf_pos h0) (taskIn_of_entry hD hst hm.apart he) hout fun p hp ↦ hag p fun hin ↦ ?_,
      frame_of_run hD hst he hout.2.1 hag⟩
    have := (inWin (by omega) (by omega)).mp hin
    exact hm.apart p ((inWin hS (by omega)).mpr ⟨by omega, by omega⟩) (.inr hp)

/-- **`DispatchSpec` from the pool's contract with the missing facts**, for any `D` at least the pool's stack. -/
theorem dispatchSpec_of_poolK (hpool : PoolContractK Dp) (hD : Dp ≤ D) : DispatchSpec D := fun F ↦
  Spec.post (hpool (Pre D F) (RunQ (Dp := Dp) F) (fun _ hm ↦ ⟨StackOk.le hm.stack (by omega), hm.df⟩)
    fun _ hm hn ↦ task_of_pre hD hm hn fun _ he ↦ he.toEntry) fun m m' hm ⟨hq, hwk⟩ ↦ by
    obtain ⟨hj, hf⟩ := joined_frame hD hm hq
    refine ⟨hj, hf, hq.2.2.1, ?_, hq.2.2.2⟩
    by_cases h0 : reg m .rdi = 0
    · exact kept_zero (hq.1 h0) hwk
    · obtain ⟨m2, ⟨m1, he, hout⟩, hag⟩ := hq.2.1 h0
      exact kept_of_run hD hm.stack he hout.2.2.2.1 hag hwk

/-- **What the end statement's `PoolContract` gives**: `DispatchKit.Post` but `Kept`. -/
theorem spec_of_pool (hpool : X86.End.PoolContract Dp) (hD : Dp ≤ D) (F : Family) :
    Spec (Labels.label dispatchLabel) (Pre D F) (fun m m' ↦ Joined F m m' ∧
      SameOutside m.dmem m'.dmem (fun p ↦ F.out m 0 (nOf m) p ∨ Win D F m p) ∧
      (∀ r, calleeSaved r = true → m'.regs.get64 r = m.regs.get64 r) ∧ m'.df = m.df) :=
  Spec.post (hpool (Pre D F) (RunQ (Dp := Dp) F) (fun _ hm ↦ ⟨StackOk.le hm.stack (by omega), hm.df⟩)
    fun _ hm hn ↦ task_of_pre hD hm hn fun _ he ↦ he) fun _ _ hm hq ↦
    ⟨(joined_frame hD hm hq).1, (joined_frame hD hm hq).2, hq.2.2.1, hq.2.2.2⟩

/-- **The program theorems' hypothesis at the end statement's pool stack**, from the contract with the missing
facts. -/
theorem dispatchSpec_poolStackBytes (hpool : PoolContractK X86.End.poolStackBytes) :
    DispatchSpec X86.End.poolStackBytes :=
  dispatchSpec_of_poolK hpool (Nat.le_refl _)

end

end X86.Pilot.PoolBridge
