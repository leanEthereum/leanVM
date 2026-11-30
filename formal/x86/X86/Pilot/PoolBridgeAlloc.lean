module

public import X86.Pilot.PoolBridgeKit

/-!
# `ADispatchSpec` from the pool's contract

`adispatchSpec_of_poolK`: `PoolContractK Dp` gives `DispatchAlloc.ADispatchSpec D` for every `D ≥ Dp`, with
`TQ m m2 := ∃ m1, TaskEntryK Dp m m1 ∧ TaskOutA F m 0 n m1 m2`. The registry lies outside the window (`APre.winReg`),
so `live` is the same at the dispatch entry, the task's entry, its return and `dispatch`'s return; the task's new bytes
are not data memory at its entry, so (with `TaskEntryK.kept`) they lie outside the window and were not data memory at
the dispatch entry.
-/

namespace X86.Pilot.PoolBridge

open X86 X86.Sym X86.AllocModel X86.Pilot.DispatchKit X86.Pilot.DispatchAlloc
open X86.End (dispatchLabel stackWin TaskEntry)

@[expose] public section

variable [XHost] [AllocModel] {Dp D : Nat}

/-- The allocating task's run over `0..n` from the dispatch entry `m`, as `PoolContract`'s `TQ`. -/
def RunQA (F : Family) (m m2 : MachineData) : Prop :=
  ∃ m1, TaskEntryK Dp m m1 ∧ TaskOutA F m 0 (nOf m) m1 m2

/-- The registry lies outside the window. -/
theorem reg_out {F : Family} {m : MachineData} (hm : APre D F m) {i : Nat} (hi : i < size) :
    ¬ ((rspOf m).toNat - (D + F.S) ≤ (base + BitVec.ofNat 64 i).toNat ∧
      (base + BitVec.ofNat 64 i).toNat < (rspOf m).toNat + 8) := by
  have hS := hm.stack.1
  have hb : NoWrap base size := base_nw
  have hw := hm.winReg
  unfold Apart NoWrap at *
  unfold stackWin at hw
  rw [toNat_below hS] at hw
  rw [toNat_add_ofNat _ _ (by omega)]
  omega

/-- Memories that agree outside a part of the window have the same registry. -/
theorem live_eq {F : Family} {m : MachineData} (hm : APre D F m) {d d' : DataMem}
    (h : ∀ p, ¬ ((rspOf m).toNat - (D + F.S) ≤ p.toNat ∧ p.toNat < (rspOf m).toNat + 8) → d'.get? p = d.get? p) :
    live d' = live d :=
  live_congr fun _ hi ↦ h _ (reg_out hm hi)

/-- `APre` gives the task's contract from every entry `PoolContractK` may use. -/
theorem taskA_of_pre (hD : Dp ≤ D) {F : Family} {m : MachineData} (hm : APre D F m) (hn : reg m .rdi ≠ 0) :
    Spec (Int64.ofBitVec (reg m .rsi)) (TaskEntryK Dp m) (fun _ m2 ↦ RunQA (Dp := Dp) F m m2) := fun m1 he ↦ by
  have hst := hm.stack
  have hS := hst.1
  have h8 := hst.2.1
  obtain ⟨hlo, hhi⟩ := entry_bounds (by omega) hst he.toEntry
  have hin := taskIn_of_entry hD hst hm.apart he.toEntry
  have hl : live m1.dmem = live m.dmem := live_eq hm fun p hp ↦ entry_mem (by omega) hst he.toEntry (by omega)
  have hS1 : F.S ≤ (rspOf m1).toNat := by omega
  have hra : Apart (stackWin F.S m1) (F.S + 8) base size := by
    have hw := hm.winReg
    unfold Apart stackWin at *
    rw [toNat_below hS] at hw
    rw [toNat_below hS1]
    omega
  exact Eventually.mono (hm.tasks 0 (nOf m) (nOf_pos hn) (Nat.le_refl _) m1 ⟨hin, hra, fun q _ ↦ congrFun hl q⟩)
    fun _ ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, m1, he, h3⟩

/-- **`ADispatchSpec` from the pool's contract with the missing facts**, for any `D` at least the pool's stack. -/
theorem adispatchSpec_of_poolK (hpool : PoolContractK Dp) (hD : Dp ≤ D) : ADispatchSpec D := fun F ↦
  Spec.post (hpool (APre D F) (RunQA (Dp := Dp) F) (fun _ hm ↦ ⟨StackOk.le hm.stack (by omega), hm.df⟩)
    fun _ hm hn ↦ taskA_of_pre hD hm hn) fun m m' hm ⟨hq, hwk⟩ ↦ by
    have hst := hm.stack
    have hS := hst.1
    have h8 := hst.2.1
    have hWin : ∀ p, ¬ ((rspOf m).toNat - (D + F.S) ≤ p.toNat ∧ p.toNat < (rspOf m).toNat + 8) →
        ¬ InRange (stackWin Dp m) Dp p := fun p hp hin ↦ by
      have := (inWin (by omega) (by omega)).mp hin
      omega
    by_cases h0 : reg m .rdi = 0
    · have hz := hq.1 h0
      have hl : live m'.dmem = live m.dmem := live_eq hm fun p hp ↦ hz p (hWin p hp)
      refine ⟨AJoined.zero (nOf_zero h0), hz.mono fun p hp ↦ .inr (.inl ?_), fun q _ ↦ congrFun hl q,
        hq.2.2.1, kept_zero hz hwk, hq.2.2.2⟩
      have := (inWin (by omega) (by omega)).mp hp
      exact (inWin hS (by omega)).mpr ⟨by omega, by omega⟩
    · obtain ⟨m2, ⟨m1, he, hpost, hw, hrk, hsv⟩, hag⟩ := hq.2.1 h0
      obtain ⟨hlo, hhi⟩ := entry_bounds (by omega) hst he.toEntry
      have hS1 : F.S ≤ (rspOf m1).toNat := by omega
      have hl1 : live m1.dmem = live m.dmem := live_eq hm fun p hp ↦ entry_mem (by omega) hst he.toEntry (by omega)
      have hl' : live m'.dmem = live m2.dmem := live_eq hm fun p hp ↦ hag p (hWin p hp)
      have hin := taskIn_of_entry hD hst hm.apart he.toEntry
      -- a byte not data memory at the task's entry lies below the window
      have hnew : ∀ p, m1.dmem.get? p = none →
          ¬ ((rspOf m).toNat - Dp ≤ p.toNat ∧ p.toNat < (rspOf m).toNat) := fun p hp hp' ↦ by
        have hs : (m.dmem.get? p).isSome := stack_at hst (by omega) (by omega)
        have := he.kept p hs
        rw [hp] at this
        exact absurd this (by decide)
      refine ⟨?_, fun p hp ↦ ?_, fun q hq' ↦ ?_, hq.2.2.1, ?_, hq.2.2.2⟩
      · refine AJoined.one (nOf_pos h0) ⟨hin, ?_, fun q _ ↦ congrFun hl1 q⟩ ⟨hpost, hw, hrk, hsv⟩
          (fun p hp ↦ hag p fun hin' ↦ ?_) fun p hp ↦ ?_
        · have hw' := hm.winReg
          unfold Apart stackWin at *
          rw [toNat_below hS] at hw'
          rw [toNat_below hS1]
          omega
        · have := (inWin (by omega) (by omega)).mp hin'
          exact hm.apart p ((inWin hS (by omega)).mpr ⟨by omega, by omega⟩) (.inr hp)
        · have hn := hnew p hp.1
          refine ⟨hag p fun h ↦ hn ?_, ?_, congrFun hl' p⟩
          · have := (inWin (by omega) (by omega)).mp h
            omega
          · rw [← entry_mem (by omega) hst he.toEntry (by omega)]
            exact hp.1
      · have hW : ¬ ((rspOf m).toNat - (D + F.S) ≤ p.toNat ∧ p.toNat < (rspOf m).toNat) :=
          fun h ↦ hp (.inr (.inl ((inWin hS (by omega)).mpr ⟨h.1, by omega⟩)))
        have he1 := entry_mem (by omega) hst he.toEntry (p := p) (by omega)
        rw [hag p fun h ↦ hW (by have := (inWin (by omega) (by omega)).mp h; omega), hw p fun h ↦ ?_, he1]
        rcases h with h | h | h | h
        · exact hp (.inl h)
        · exact hW (by have := (inWin hS1 (by omega)).mp h; omega)
        · exact hp (.inr (.inr (.inl h)))
        · rw [he1] at h
          exact hp (.inr (.inr (.inr h)))
      · rw [hl', hrk q (he.kept q hq'), hl1]
      · exact kept_of_run hD hst he.toEntry hsv.2.1 hag hwk

/-- **The allocating variant at the end statement's pool stack**, from the contract with the missing facts. -/
theorem adispatchSpec_poolStackBytes (hpool : PoolContractK X86.End.poolStackBytes) :
    ADispatchSpec X86.End.poolStackBytes :=
  adispatchSpec_of_poolK hpool (Nat.le_refl _)

end

end X86.Pilot.PoolBridge
