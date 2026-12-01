module

public import X86.Pilot.T0FamKit
public import X86.Pilot.ConstraintsProveFoldFam
public import X86.Pilot.ADFam0
public import X86.Pilot.LayoutBuildKiFam
public import X86.Pilot.LayoutBuildKoFam
public import X86.Pilot.TWPModel
public import X86.Pilot.WhirCommitPDFam

/-!
# Per-family facts for thread 0's dispatch bridge, 3

`ConstraintsProveFoldFam.fsF` (`New_call_f5c4ae36`), `ADFam.fam` (`New_call_69122d05`), `LayoutBuild.kiF`
(`New_call_8c44fde2`), `LayoutBuild.koF` (`New_call_b9e235f4`), `TWP.fam` (`New_call_2f8a699f`), `WFam.fam`
(`New_call_9b5348ec`): `Reads`, the task's entry, the stack within a worker's, the empty dispatch's outputs. The
families fixed by their parameters read nothing of the entry's memory (`K` empty).
-/

namespace X86.Pilot.T0Fam3

open Std X86 X86.End X86.Pilot.DispatchKit X86.Pilot.PoolEnd X86.Pilot.T0Bridge X86.Pilot.T0FamKit

@[expose] public section

/-! ## `FoldStateTask`'s family (`fsF`) -/

section

open X86.Pilot.ConstraintsProveFoldFam

/-- **`fsF` reads its 56-byte closure.** -/
theorem reads_fsF [XHostV] : Reads fsF fun m p ↦ InRange (dataOf m) 56 p := by
  intro c d d' h
  have hC : ∀ p, InRange (dataOf { c with dmem := d }) 56 p → d'.get? p = d.get? p := h
  have e0 : cw { c with dmem := d' } 0 = cw { c with dmem := d } 0 := wag (o := 0) (by decide) (by decide) hC
  have e8 : cw { c with dmem := d' } 8 = cw { c with dmem := d } 8 := wag (o := 8) (by decide) (by decide) hC
  have e16 : cw { c with dmem := d' } 16 = cw { c with dmem := d } 16 := wag (o := 16) (by decide) (by decide) hC
  have e24 : cw { c with dmem := d' } 24 = cw { c with dmem := d } 24 := wag (o := 24) (by decide) (by decide) hC
  have e32 : cw { c with dmem := d' } 32 = cw { c with dmem := d } 32 := wag (o := 32) (by decide) (by decide) hC
  have e40 : cw { c with dmem := d' } 40 = cw { c with dmem := d } 40 := wag (o := 40) (by decide) (by decide) hC
  have e48 : cw { c with dmem := d' } 48 = cw { c with dmem := d } 48 := wag (o := 48) (by decide) (by decide) hC
  refine ⟨?_, ?_, ?_⟩
  · funext q
    simp only [dataOf_upd c d d', cl, fsF, insQ, hiQ, HQ, cpQ, rQ, e0, e8, e16, e24]
  · funext s e q
    simp only [fsF, outR, loQ, WQ, LQ, e32, e40, e48]
  · rfl

theorem taskEntry_fsF [XHostV] (h : Host.prog = X86.Code.prog) :
    TaskEntry (Host.addrOf X86.Code.F.New_call_f5c4ae36.offset) :=
  ⟨_, _, _, X86.Code.F.New_call_f5c4ae36.placed h, rfl, rfl, by decide, by decide⟩

theorem stack_fsF [XHostV] : fsF.S + 88 ≤ poolStackBytes := by
  show 880 + 88 ≤ poolStackBytes
  decide

theorem ro0_fsF [XHostV] (m : MachineData) : nOf m = 0 → ∀ p, fsF.out m 0 0 p → ¬ fsF.ro m p := fun _ p ho ↦ by
  have h2 : InRange (outR m 0 0).1 (outR m 0 0).2 p := ho
  have e : (outR m 0 0).2 = 0 := by simp [outR]
  rw [e] at h2
  exact absurd h2 not_inRange_zero

end

/-! ## `dot_rows`' family (`ADFam.fam`) -/

section

open X86.Pilot.ADFam

/-- **`ADFam.fam` reads nothing of the entry's memory.** -/
theorem reads_adFam (a : Addr) (dv : Nat → BitVec 128) : Reads (fam a dv) fun _ _ ↦ False :=
  fun _ _ _ _ ↦ ⟨rfl, rfl, rfl⟩

theorem taskEntry_adFam [XHostV] (h : Host.prog = X86.Code.prog) :
    TaskEntry (Host.addrOf X86.Code.F.New_call_69122d05.offset) :=
  ⟨_, _, _, X86.Code.F.New_call_69122d05.placed h, rfl, rfl, by decide, by decide⟩

theorem stack_adFam (a : Addr) (dv : Nat → BitVec 128) : (fam a dv).S + 88 ≤ poolStackBytes := by
  show 200 + 88 ≤ poolStackBytes
  decide

theorem ro0_adFam (a : Addr) (dv : Nat → BitVec 128) (m : MachineData) :
    nOf m = 0 → ∀ p, (fam a dv).out m 0 0 p → ¬ (fam a dv).ro m p := fun _ _ ho ↦ absurd ho no0

end

/-! ## `Keccak` inputs (`LayoutBuild.kiF`) and outputs (`LayoutBuild.koF`) -/

section

open X86.Pilot.LayoutBuild

/-- **`kiF` reads nothing of the entry's memory.** -/
theorem reads_kiF [XHostV] (m : MachineData) (I : BitVec 64) : Reads (kiF m I) fun _ _ ↦ False :=
  fun _ _ _ _ ↦ ⟨rfl, rfl, rfl⟩

theorem taskEntry_kiF [XHostV] (h : Host.prog = X86.Code.prog) :
    TaskEntry (Host.addrOf X86.Code.F.New_call_8c44fde2.offset) :=
  ⟨_, _, _, X86.Code.F.New_call_8c44fde2.placed h, rfl, rfl, by decide, by decide⟩

theorem stack_kiF [XHostV] (m : MachineData) (I : BitVec 64) : (kiF m I).S + 88 ≤ poolStackBytes := by
  show 584 + 88 ≤ poolStackBytes
  decide

theorem ro0_kiF [XHostV] (m : MachineData) (I : BitVec 64) (m0 : MachineData) :
    nOf m0 = 0 → ∀ p, (kiF m I).out m0 0 0 p → ¬ (kiF m I).ro m0 p := fun _ p ho ↦ by
  obtain ⟨-, h2⟩ := ho
  exact absurd h2 no0

/-- **`koF` reads nothing of the entry's memory.** -/
theorem reads_koF [XHostV] (m : MachineData) (V : Vals) (O : BitVec 64) : Reads (koF m V O) fun _ _ ↦ False :=
  fun _ _ _ _ ↦ ⟨rfl, rfl, rfl⟩

theorem taskEntry_koF [XHostV] (h : Host.prog = X86.Code.prog) :
    TaskEntry (Host.addrOf X86.Code.F.New_call_b9e235f4.offset) :=
  ⟨_, _, _, X86.Code.F.New_call_b9e235f4.placed h, rfl, rfl, by decide, by decide⟩

theorem stack_koF [XHostV] (m : MachineData) (V : Vals) (O : BitVec 64) : (koF m V O).S + 88 ≤ poolStackBytes := by
  show 2160 + 88 ≤ poolStackBytes
  decide

end

end

end X86.Pilot.T0Fam3
