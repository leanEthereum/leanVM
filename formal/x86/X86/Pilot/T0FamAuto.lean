module

public import X86.Pilot.T0FamKit
public import X86.Auto.PoolTask

/-!
# Per-family facts for thread 0's dispatch bridge: the standard slots families

The wrappers' families (`Auto.slotsF`, the task's own contract `Auto.slotsT`) read the closure's `cb + 8` bytes
(the output pointer is its last word) and, for `slotsF`, what its per-slot item `Rd` reads (`hRd`).
-/

namespace X86.Pilot.T0FamAuto

open Std X86 X86.End X86.Pilot.DispatchKit X86.Pilot.PoolEnd X86.Pilot.T0Bridge X86.Pilot.T0FamKit X86.Auto

@[expose] public section

/-- **`slotsT` reads its closure.** -/
theorem reads_slotsT (S es cb : Nat) (ro : List (BitVec 64 × Nat)) (TQ : MachineData → MachineData → Prop)
    (hcb : cb + 8 ≤ 2 ^ 64) : Reads (slotsT S es cb ro TQ) fun m p ↦ InRange (dataOf m) (cb + 8) p := by
  intro c d d' h
  have eo : word d' (dataOf { c with dmem := d } + BitVec.ofNat 64 cb) =
      word d (dataOf { c with dmem := d } + BitVec.ofNat 64 cb) := wag (o := cb) hcb (by omega) h
  refine ⟨?_, ?_, rfl⟩
  · funext q
    simp only [dataOf_upd c d d', slotsT]
  · funext s e q
    simp only [dataOf_upd c d d', nOf_upd c d d', slotsT, eo]

theorem stack_slotsT (S es cb : Nat) (ro : List (BitVec 64 × Nat)) (TQ : MachineData → MachineData → Prop)
    (h : S + 88 ≤ poolStackBytes) : (slotsT S es cb ro TQ).S + 88 ≤ poolStackBytes := h

/-- **`slotsF` reads its closure and what its items read.** -/
theorem reads_slotsF (S es cb : Nat) (ro : List (BitVec 64 × Nat))
    (Rd : MachineData → Nat → DataMem → BitVec 64 → Prop)
    (K : MachineData → BitVec 64 → Prop)
    (hRd : ∀ (c : MachineData) (d d' : DataMem), (∀ p, K { c with dmem := d } p → d'.get? p = d.get? p) →
      Rd { c with dmem := d' } = Rd { c with dmem := d })
    (hcb : cb + 8 ≤ 2 ^ 64) :
    Reads (slotsF S es cb ro Rd) fun m p ↦ InRange (dataOf m) (cb + 8) p ∨ K m p := by
  intro c d d' h
  have hC : ∀ p, InRange (dataOf { c with dmem := d }) (cb + 8) p → d'.get? p = d.get? p :=
    fun p hp ↦ h p (.inl hp)
  have eo : word d' (dataOf { c with dmem := d } + BitVec.ofNat 64 cb) =
      word d (dataOf { c with dmem := d } + BitVec.ofNat 64 cb) := wag (o := cb) hcb (by omega) hC
  have eR := hRd c d d' fun p hp ↦ h p (.inr hp)
  refine ⟨?_, ?_, ?_⟩
  · funext q
    simp only [dataOf_upd c d d', slotsF]
  · funext s e q
    simp only [dataOf_upd c d d', nOf_upd c d d', slotsF, eo]
  · funext s e a b
    simp only [dataOf_upd c d d', slotsF, eo, eR]

theorem stack_slotsF (S es cb : Nat) (ro : List (BitVec 64 × Nat))
    (Rd : MachineData → Nat → DataMem → BitVec 64 → Prop)
    (h : S + 88 ≤ poolStackBytes) : (slotsF S es cb ro Rd).S + 88 ≤ poolStackBytes := h

end

end X86.Pilot.T0FamAuto
