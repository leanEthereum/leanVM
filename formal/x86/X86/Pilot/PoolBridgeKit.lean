module

public import X86.Cfg.EndStatement
public import X86.Pilot.DispatchAlloc

/-!
# Stack windows: geometry

A stack window as an interval of addresses (`inWin`), a byte of a mapped range or of the stack data memory
(`mapped_at`, `stack_at`), less stack (`StackOk.le`), and `dispatch`'s task count as zero or not (`nOf_pos`,
`nOf_zero`).
-/

namespace X86.Pilot.PoolBridge

open X86 X86.Sym X86.Pilot.DispatchKit
open X86.End (stackWin)

@[expose] public section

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

variable {m : MachineData}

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
