module

public import X86.Pilot.T0FamKit
public import X86.Pilot.FoldDispFam
public import X86.Pilot.EqTabFam2
public import X86.Pilot.FoldReduceFam

/-!
# Per-family facts for thread 0's dispatch bridge, 1

`Lanes::fold` (`FoldDispFam.famB`, `New_call_33`), `eq_table` (`EqTabFam.famB`, `New_call_38`) and the grinding
family (`FoldReduce.famG`): `Reads`, the task's entry, the stack within a worker's, the empty dispatch's outputs.
-/

namespace X86.Pilot.T0Fam1

open Std X86 X86.End X86.Pilot.DispatchKit X86.Pilot.PoolEnd X86.Pilot.T0Bridge X86.Pilot.T0FamKit

@[expose] public section

variable [XHostV]

/-! ## `Lanes::fold` -/

section

open X86.Pilot.FoldDispFam X86.Pilot.FoldDispVal

/-- **`Lanes::fold`'s family reads its closure and the lane buffer's header.** -/
theorem reads_foldB :
    Reads famB fun m p ↦ InRange (dataOf m) 40 p ∨ InRange (cw m 8) 32 p := by
  intro c d d' h
  have hC : ∀ p, InRange (dataOf { c with dmem := d }) 40 p → d'.get? p = d.get? p := fun p hp ↦ h p (.inl hp)
  have e8 : cw { c with dmem := d' } 8 = cw { c with dmem := d } 8 := wag (o := 8) (by decide) (by decide) hC
  have e0 : cw { c with dmem := d' } 0 = cw { c with dmem := d } 0 := wag (o := 0) (by decide) (by decide) hC
  have e16 : cw { c with dmem := d' } 16 = cw { c with dmem := d } 16 := wag (o := 16) (by decide) (by decide) hC
  have e24 : cw { c with dmem := d' } 24 = cw { c with dmem := d } 24 := wag (o := 24) (by decide) (by decide) hC
  have e32 : cw { c with dmem := d' } 32 = cw { c with dmem := d } 32 := wag (o := 32) (by decide) (by decide) hC
  have hL : ∀ o, o + 8 ≤ 32 → lwQ { c with dmem := d' } o = lwQ { c with dmem := d } o := fun o ho ↦ by
    unfold lwQ lnQ
    rw [e8]
    exact wag (a := cw { c with dmem := d } 8) (o := o) (by decide) ho fun p hp ↦ h p (.inr hp)
  have l0 := hL 0 (by decide)
  have l8 := hL 8 (by decide)
  have l16 := hL 16 (by decide)
  have l24 := hL 24 (by decide)
  refine ⟨?_, ?_, rfl⟩
  · show inp _ = inp _
    unfold inp spQ lnQ alQ beQ vPv vNv stkv
    rw [e0, e8, e16, e24, l0, l8, l16, l24]
    rfl
  · show (fun s e p ↦ e ≤ nOf _ ∧ InRange (rowQ _ s) (128 * (e - s)) p) = fun s e p ↦ _
    unfold rowQ outQ
    rw [e32]
    rfl

theorem taskEntry_fold (h : Host.prog = X86.Code.prog) :
    TaskEntry (Host.addrOf X86.Code.F.New_call_e2812849.offset) :=
  ⟨_, _, _, X86.Code.F.New_call_e2812849.placed h, rfl, rfl, by decide, by decide⟩

theorem stack_foldB : famB.S + 88 ≤ poolStackBytes := by
  show 1376 + 88 ≤ poolStackBytes
  decide

theorem ro0_foldB (m : MachineData) : nOf m = 0 → ∀ p, famB.out m 0 0 p → ¬ famB.ro m p := fun _ p ho ↦ by
  obtain ⟨-, h2⟩ := ho
  exact absurd h2 no0

end

/-! ## `eq_table` -/

section

open X86.Pilot.EqTabFam

/-- **`eq_table`'s family reads its closure and the two headers.** -/
theorem reads_eqtB :
    Reads famB fun m p ↦ InRange (dataOf m) 24 p ∨ InRange (aH m) 24 p ∨ InRange (bH m) 24 p := by
  intro c d d' h
  have hC : ∀ p, InRange (dataOf { c with dmem := d }) 24 p → d'.get? p = d.get? p := fun p hp ↦ h p (.inl hp)
  have e0 : aH { c with dmem := d' } = aH { c with dmem := d } := wag (o := 0) (by decide) (by decide) hC
  have e8 : bH { c with dmem := d' } = bH { c with dmem := d } := wag (o := 8) (by decide) (by decide) hC
  have e16 : outP { c with dmem := d' } = outP { c with dmem := d } := wag (o := 16) (by decide) (by decide) hC
  have hA : ∀ p, InRange (aH { c with dmem := d }) 24 p → d'.get? p = d.get? p := fun p hp ↦ h p (.inr (.inl hp))
  have hB : ∀ p, InRange (bH { c with dmem := d }) 24 p → d'.get? p = d.get? p := fun p hp ↦ h p (.inr (.inr hp))
  have eaP : aP { c with dmem := d' } = aP { c with dmem := d } := by
    unfold aP; rw [e0]; exact wag (o := 8) (by decide) (by decide) hA
  have eaL : aLen { c with dmem := d' } = aLen { c with dmem := d } := by
    unfold aLen; rw [e0, wag (o := 16) (by decide) (by decide) hA]
  have ebP : bP { c with dmem := d' } = bP { c with dmem := d } := by
    unfold bP; rw [e8]; exact wag (o := 8) (by decide) (by decide) hB
  have ebL : bLen { c with dmem := d' } = bLen { c with dmem := d } := by
    unfold bLen; rw [e8, wag (o := 16) (by decide) (by decide) hB]
  refine ⟨?_, ?_, rfl⟩
  · show inp _ = inp _
    unfold inp
    rw [e0, e8, eaP, eaL, ebP, ebL]
    rfl
  · show (fun s e p ↦ e ≤ nOf _ ∧ InRange (rowA _ s) (16 * (e - s)) p) = fun s e p ↦ _
    unfold rowA
    rw [e16]
    rfl

theorem taskEntry_eqtB (h : Host.prog = X86.Code.prog) :
    TaskEntry (Host.addrOf X86.Code.F.New_call_4da59e2b.offset) :=
  ⟨_, _, _, X86.Code.F.New_call_4da59e2b.placed h, rfl, rfl, by decide, by decide⟩

theorem stack_eqtB : famB.S + 88 ≤ poolStackBytes := by
  show 16 + 88 ≤ poolStackBytes
  decide

theorem ro0_eqtB (m : MachineData) : nOf m = 0 → ∀ p, famB.out m 0 0 p → ¬ famB.ro m p := fun _ p ho ↦ by
  obtain ⟨-, h2⟩ := ho
  exact absurd h2 no0

end

/-! ## The grinding family -/

section

open X86.Pilot.FoldReduce

/-- **The grinding family reads its closure, the captures' chain and the blocks.** -/
theorem reads_famG :
    Reads famG fun m p ↦ InRange (dataOf m) 40 p ∨ InRange (r1Q m) 8 p ∨ InRange (p1Q m) 16 p ∨
      InRange (bcQ m) 32 p := by
  intro c d d' h
  have hC : ∀ p, InRange (dataOf { c with dmem := d }) 40 p → d'.get? p = d.get? p := fun p hp ↦ h p (.inl hp)
  have e8 : nPQ { c with dmem := d' } = nPQ { c with dmem := d } := wag (o := 8) (by decide) (by decide) hC
  have e16 : bPQ { c with dmem := d' } = bPQ { c with dmem := d } := wag (o := 16) (by decide) (by decide) hC
  have e24 : r1Q { c with dmem := d' } = r1Q { c with dmem := d } := wag (o := 24) (by decide) (by decide) hC
  have e32 : outQ { c with dmem := d' } = outQ { c with dmem := d } := wag (o := 32) (by decide) (by decide) hC
  have h1 : ∀ p, InRange (r1Q { c with dmem := d }) 8 p → d'.get? p = d.get? p := fun p hp ↦ h p (.inr (.inl hp))
  have h2 : ∀ p, InRange (p1Q { c with dmem := d }) 16 p → d'.get? p = d.get? p :=
    fun p hp ↦ h p (.inr (.inr (.inl hp)))
  have h3 : ∀ p, InRange (bcQ { c with dmem := d }) 32 p → d'.get? p = d.get? p :=
    fun p hp ↦ h p (.inr (.inr (.inr hp)))
  have ep1 : p1Q { c with dmem := d' } = p1Q { c with dmem := d } := by
    unfold p1Q; rw [e24]; exact wag0 (by decide) (by decide) h1
  have ebc : bcQ { c with dmem := d' } = bcQ { c with dmem := d } := by
    unfold bcQ; rw [ep1]; exact wag0 (by decide) (by decide) h2
  have ew : wPQ { c with dmem := d' } = wPQ { c with dmem := d } := by
    unfold wPQ; rw [ep1]; exact wag (o := 8) (by decide) (by decide) h2
  have etp : tplQ { c with dmem := d' } = tplQ { c with dmem := d } := by
    unfold tplQ; rw [ebc]; exact wag0 (by decide) (by decide) h3
  have eln : lanePQ { c with dmem := d' } = lanePQ { c with dmem := d } := by
    unfold lanePQ; rw [ebc]; exact wag (o := 8) (by decide) (by decide) h3
  have efr : fromPQ { c with dmem := d' } = fromPQ { c with dmem := d } := by
    unfold fromPQ; rw [ebc]; exact wag (o := 16) (by decide) (by decide) h3
  have ebt : bitsPQ { c with dmem := d' } = bitsPQ { c with dmem := d } := by
    unfold bitsPQ; rw [ebc]; exact wag (o := 24) (by decide) (by decide) h3
  refine ⟨?_, ?_, rfl⟩
  · show (fun q ↦ ∃ x ∈ insQ _, InRange x.1 x.2 q) = fun q ↦ _
    simp only [insQ, e8, e16, e24, ep1, ebc, ew, etp, eln, efr, ebt]
    rfl
  · show (fun s e q ↦ e ≤ nOf _ ∧ InRange (slotR _ s e).1 (slotR _ s e).2 q) = fun s e q ↦ _
    simp only [slotR, e32]
    rfl

theorem taskEntry_famG (h : Host.prog = X86.Code.prog) :
    TaskEntry (Host.addrOf X86.Code.F.New_call_6d209e4f.offset) :=
  ⟨_, _, _, X86.Code.F.New_call_6d209e4f.placed h, rfl, rfl, by decide, by decide⟩

theorem stack_famG : famG.S + 88 ≤ poolStackBytes := by
  show 2928 + 88 ≤ poolStackBytes
  decide

theorem ro0_famG (m : MachineData) : nOf m = 0 → ∀ p, famG.out m 0 0 p → ¬ famG.ro m p := fun _ p ho ↦ by
  obtain ⟨-, h2⟩ := ho
  exact absurd h2 (by simp only [slotR, Nat.sub_self, Nat.mul_zero]; exact not_inRange_zero)

end

end

end X86.Pilot.T0Fam1
