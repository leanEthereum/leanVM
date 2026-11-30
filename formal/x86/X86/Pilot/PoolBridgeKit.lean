module

public import X86.Cfg.EndStatement
public import X86.Pilot.DispatchAlloc

/-!
# From the end statement's pool contract to `DispatchSpec`: the contract with the two missing facts, and the geometry

`End.PoolContract Dp` runs the task once, `call(data, 0, n_tasks)`, entered at most `Dp` bytes below `dispatch`'s RSP
(`TaskEntry`), and keeps memory outside the `Dp`-byte window as the task left it. Instantiated with `P := Pre D F` and
`TQ m m2 := ∃ m1, TaskEntry Dp m m1 ∧ TaskOut F m 0 n m1 m2`, it gives `DispatchKit.Post` when `Dp ≤ D` (the task's
stack then lies in `Pre`'s `D + S` bytes), except for two facts it does not state:

* `Saved`'s `Kept` on the window: `PoolContract` says nothing of the window's bytes at the return, so they may stop
  being data memory. The fix is `WinKept` in the conclusion.
* For allocating families (`ADispatchSpec`), the dispatcher's frame bytes above the task's return address
  (`[rsp m1 + 8, rsp m)`) data memory at the task's entry: else the task may allocate there, breaking `RegKept` and
  `TileRun.fresh`. The fix is `Kept m.dmem m1.dmem` in the task's entry (`TaskEntryK`).

`PoolContractK` is `PoolContract` with both. This module holds it and the arithmetic: the task's entry is a
`TaskIn` (`taskIn_of_entry`), its writes and the dispatcher's lie in `Win` (`frame_of_run`), and data memory is kept
(`kept_of_run`).
-/

namespace X86.Pilot.PoolBridge

open X86 X86.Sym X86.Pilot.DispatchKit
open X86.End (dispatchLabel stackWin TaskEntry)

@[expose] public section

/-! ## The contract with the missing facts -/

/-- `TaskEntry`, the dispatch entry's data memory still data memory at the task's entry. -/
structure TaskEntryK (D : Nat) (m m1 : MachineData) : Prop where
  toEntry : TaskEntry D m m1
  kept : Kept m.dmem m1.dmem

/-- `PoolContract`'s conclusion at `dispatch`'s return, verbatim. -/
def PoolPost (D : Nat) (TQ : MachineData → MachineData → Prop) (m m' : MachineData) : Prop :=
  (reg m .rdi = 0 → SameOutside m.dmem m'.dmem (InRange (stackWin D m) D)) ∧
  (reg m .rdi ≠ 0 → ∃ m2, TQ m m2 ∧ ∀ p, ¬ InRange (stackWin D m) D p → m'.dmem.get? p = m2.dmem.get? p) ∧
  (∀ r, calleeSaved r = true → m'.regs.get64 r = m.regs.get64 r) ∧ m'.df = m.df

/-- The window's data memory is still data memory at the return. -/
def WinKept (D : Nat) (m m' : MachineData) : Prop :=
  ∀ p, InRange (stackWin D m) D p → (m.dmem.get? p).isSome → (m'.dmem.get? p).isSome

variable [XHost]

/-- **`PoolContract` with the two missing facts**: the task entered with the dispatch entry's data memory kept
(`TaskEntryK`), the window's data memory kept at the return (`WinKept`). -/
def PoolContractK (D : Nat) : Prop :=
  ∀ (P : MachineData → Prop) (TQ : MachineData → MachineData → Prop),
    (∀ m, P m → StackOk m D ∧ m.df = false) →
    (∀ m, P m → reg m .rdi ≠ 0 → Spec (Int64.ofBitVec (reg m .rsi)) (TaskEntryK D m) (fun _ m2 ↦ TQ m m2)) →
    Spec (Labels.label dispatchLabel) P (fun m m' ↦ PoolPost D TQ m m' ∧ WinKept D m m')

omit [XHost]

/-! ## Geometry -/

/-- A stack window as an interval of addresses. -/
theorem inWin {S n : Nat} {m : MachineData} {p : BitVec 64} (hk : S ≤ (rspOf m).toNat)
    (hn : (rspOf m).toNat - S + n ≤ 2 ^ 64) :
    InRange (stackWin S m) n p ↔ (rspOf m).toNat - S ≤ p.toNat ∧ p.toNat < (rspOf m).toNat - S + n := by
  unfold stackWin
  rw [inRange_iff (by rw [toNat_below hk]; exact hn), toNat_below hk]

/-- A byte inside a mapped range is data memory. -/
theorem mapped_at {d : DataMem} {a q : BitVec 64} {n : Nat} (h : Mapped d a n) (h1 : a.toNat ≤ q.toNat)
    (h2 : q.toNat < a.toNat + n) : (d.get? q).isSome := by
  have hq := q.isLt
  have e : a + BitVec.ofNat 64 (q.toNat - a.toNat) = q :=
    BitVec.eq_of_toNat_eq (by rw [toNat_add_ofNat _ _ (by omega)]; omega)
  rw [← e]
  exact h _ (by omega)

/-- A byte of the stack of `m` is data memory. -/
theorem stack_at {m : MachineData} {S : Nat} (h : StackOk m S) {q : BitVec 64}
    (h1 : (rspOf m).toNat - S ≤ q.toNat) (h2 : q.toNat < (rspOf m).toNat + 8) : (m.dmem.get? q).isSome := by
  obtain ⟨hS, -, hm⟩ := h
  exact mapped_at hm (by rw [toNat_below hS]; exact h1) (by rw [toNat_below hS]; omega)

/-- Less stack. -/
theorem StackOk.le {m : MachineData} {S k : Nat} (h : StackOk m S) (hk : k ≤ S) : StackOk m k := by
  have h' := h
  obtain ⟨hS, h8, -⟩ := h
  refine ⟨by omega, h8, fun i hi ↦ stack_at h' ?_ ?_⟩
  · rw [toNat_add_ofNat _ _ (by rw [toNat_below (by omega)]; omega), toNat_below (by omega)]
    omega
  · rw [toNat_add_ofNat _ _ (by rw [toNat_below (by omega)]; omega), toNat_below (by omega)]
    omega

/-- The task's entry RSP lies in the window, its return address below the dispatcher's. -/
theorem entry_bounds {Dp N : Nat} {m m1 : MachineData} (hN : Dp ≤ N) (hst : StackOk m N)
    (he : TaskEntry Dp m m1) :
    (rspOf m).toNat - Dp ≤ (rspOf m1).toNat ∧ (rspOf m1).toNat + 8 ≤ (rspOf m).toNat := by
  have h := he.below
  have hS := hst.1
  unfold stackWin at h
  rw [toNat_below (by omega)] at h
  exact h

/-- Outside the dispatcher's part of the window, the task's entry is the dispatch entry. -/
theorem entry_mem {Dp N : Nat} {m m1 : MachineData} (hN : Dp ≤ N) (hst : StackOk m N) (he : TaskEntry Dp m m1)
    {p : BitVec 64} (hp : ¬ ((rspOf m1).toNat ≤ p.toNat ∧ p.toNat < (rspOf m).toNat)) :
    m1.dmem.get? p = m.dmem.get? p := by
  have hb := entry_bounds hN hst he
  exact he.mem p fun h ↦ hp (by have := (inRange_iff (by omega)).mp h; omega)

/-- The task's return-address bytes are data memory at its entry. -/
theorem entry_ret {Dp N : Nat} {m m1 : MachineData} (hN : Dp ≤ N) (hst : StackOk m N) (he : TaskEntry Dp m m1)
    {q : BitVec 64} (h1 : (rspOf m1).toNat ≤ q.toNat) (h2 : q.toNat < (rspOf m1).toNat + 8) :
    (m1.dmem.get? q).isSome := by
  have hb := entry_bounds hN hst he
  have hS := hst.1
  have hs := he.stack
  unfold stackWin at hs
  rw [toNat_below (by omega)] at hs
  exact stack_at hs (by omega) h2

/-! ## The task's entry -/

variable {Dp D : Nat} {F : Family} {m m1 m2 m' : MachineData}

/-- **The task's entry is a `TaskIn`** over the whole range, when the dispatcher's window fits in `D`. -/
theorem taskIn_of_entry (hD : Dp ≤ D) (hst : StackOk m (D + F.S))
    (hap : ∀ p, InRange (stackWin (D + F.S) m) (D + F.S + 8) p → ¬ (F.ro m p ∨ F.out m 0 (nOf m) p))
    (he : TaskEntry Dp m m1) : TaskIn F m 0 (nOf m) m1 := by
  have hN : Dp ≤ D + F.S := by omega
  obtain ⟨hlo, hhi⟩ := entry_bounds hN hst he
  have hS := hst.1
  have h8 := hst.2.1
  have hS1 : F.S ≤ (rspOf m1).toNat := by omega
  have hfoot : ∀ p, (F.ro m p ∨ F.out m 0 (nOf m) p) →
      ¬ ((rspOf m).toNat - (D + F.S) ≤ p.toNat ∧ p.toNat < (rspOf m).toNat + 8) :=
    fun p hf hin ↦ hap p ((inWin hS (by omega)).mpr ⟨hin.1, by omega⟩) hf
  refine ⟨he.data, by rw [he.start]; rfl, by rw [he.stop, nOf, BitVec.ofNat_toNat, BitVec.setWidth_eq],
    ⟨hS1, by omega, fun i hi ↦ ?_⟩, he.align, he.df,
    fun p hf ↦ entry_mem hN hst he fun h ↦ hfoot p hf ⟨by omega, by omega⟩,
    fun p hp hf ↦ hfoot p hf (by have := (inWin hS1 (by omega)).mp hp; omega)⟩
  have hq : (rspOf m1 - BitVec.ofNat 64 F.S + BitVec.ofNat 64 i).toNat = (rspOf m1).toNat - F.S + i := by
    rw [toNat_add_ofNat _ _ (by rw [toNat_below hS1]; omega), toNat_below hS1]
  by_cases hi' : i < F.S
  · rw [entry_mem hN hst he (by omega)]
    exact stack_at hst (by omega) (by omega)
  · exact entry_ret hN hst he (by omega) (by omega)

/-! ## The frame and data memory at the return -/

/-- **The frame**: the task's writes, the dispatcher's part of the window and the window lie in `out ∪ Win`. -/
theorem frame_of_run (hD : Dp ≤ D) (hst : StackOk m (D + F.S)) (he : TaskEntry Dp m m1)
    (hw : SameOutside m1.dmem m2.dmem (TaskW F m 0 (nOf m) m1))
    (hag : ∀ p, ¬ InRange (stackWin Dp m) Dp p → m'.dmem.get? p = m2.dmem.get? p) :
    SameOutside m.dmem m'.dmem (fun p ↦ F.out m 0 (nOf m) p ∨ Win D F m p) := by
  have hN : Dp ≤ D + F.S := by omega
  obtain ⟨hlo, hhi⟩ := entry_bounds hN hst he
  have hS := hst.1
  have h8 := hst.2.1
  have hS1 : F.S ≤ (rspOf m1).toNat := by omega
  intro p hp
  have hW : ¬ ((rspOf m).toNat - (D + F.S) ≤ p.toNat ∧ p.toNat < (rspOf m).toNat) :=
    fun h ↦ hp (.inr ((inWin hS (by omega)).mpr ⟨h.1, by omega⟩))
  rw [hag p fun h ↦ hW (by have := (inWin (by omega) (by omega)).mp h; omega),
    hw p fun h ↦ h.elim (fun h ↦ hp (.inl h)) fun h ↦ hW (by have := (inWin hS1 (by omega)).mp h; omega),
    entry_mem hN hst he (by omega)]

/-- **Data memory kept**, the task having entered and returned. -/
theorem kept_of_run (hD : Dp ≤ D) (hst : StackOk m (D + F.S)) (he : TaskEntry Dp m m1)
    (hk : Kept m1.dmem m2.dmem)
    (hag : ∀ p, ¬ InRange (stackWin Dp m) Dp p → m'.dmem.get? p = m2.dmem.get? p) (hwk : WinKept Dp m m') :
    Kept m.dmem m'.dmem := by
  have hN : Dp ≤ D + F.S := by omega
  obtain ⟨hlo, hhi⟩ := entry_bounds hN hst he
  have hS := hst.1
  have h8 := hst.2.1
  intro p hp
  by_cases hin : InRange (stackWin Dp m) Dp p
  · exact hwk p hin hp
  · have hn : ¬ ((rspOf m).toNat - Dp ≤ p.toNat ∧ p.toNat < (rspOf m).toNat - Dp + Dp) :=
      fun h ↦ hin ((inWin (by omega) (by omega)).mpr h)
    rw [hag p hin]
    refine hk p ?_
    rw [entry_mem hN hst he (by omega)]
    exact hp

/-- **Data memory kept** with no task. -/
theorem kept_zero (hz : SameOutside m.dmem m'.dmem (InRange (stackWin Dp m) Dp)) (hwk : WinKept Dp m m') :
    Kept m.dmem m'.dmem := fun p hp ↦ by
  by_cases hin : InRange (stackWin Dp m) Dp p
  · exact hwk p hin hp
  · rw [hz p hin]
    exact hp

/-- `rdi ≠ 0`: some task. -/
theorem nOf_pos (h : reg m .rdi ≠ 0) : 0 < nOf m :=
  Nat.pos_of_ne_zero fun h0 ↦ h (BitVec.eq_of_toNat_eq h0)

/-- `rdi = 0`: no task. -/
theorem nOf_zero (h : reg m .rdi = 0) : nOf m = 0 := by
  unfold nOf
  rw [h]
  rfl

end

end X86.Pilot.PoolBridge
