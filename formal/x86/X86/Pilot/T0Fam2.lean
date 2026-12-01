module

public import X86.Pilot.T0FamKit
public import X86.Pilot.LayoutBuildQfFam
public import X86.Pilot.LayoutBuildGpFam
public import X86.Pilot.WitPFill16
public import X86.Pilot.WhirCommitPBFam

/-!
# Per-family facts for thread 0's dispatch bridge, 2

The `filled` and `g_powers` families: `LayoutBuild.qfF` (`New_call_02b4ebba`), `LayoutBuild.gpF`
(`New_call_390ccfe5`), `WitPFill.fF` (`New_call_bc1a32db`) and `FillFam.fam` (`New_call_2d27f094`): `Reads`, the task's
entry, the stack within a worker's, the empty dispatch's outputs.
-/

namespace X86.Pilot.T0Fam2

open Std X86 X86.End X86.Pilot.DispatchKit X86.Pilot.PoolEnd X86.Pilot.T0Bridge X86.Pilot.T0FamKit

@[expose] public section

/-! ## `filled` with 8-byte slots (`LayoutBuild.qfF`) -/

section

open X86.Pilot.LayoutBuild

/-- **`qfF` reads its closure and the value.** -/
theorem reads_qfF : Reads qfF fun m p ↦ InRange (dataOf m) 16 p ∨ InRange (word m.dmem (dataOf m)) 8 p := by
  intro c d d' h
  have hC : ∀ p, InRange (dataOf { c with dmem := d }) 16 p → d'.get? p = d.get? p := fun p hp ↦ h p (.inl hp)
  have hV : ∀ p, InRange (word d (dataOf { c with dmem := d })) 8 p → d'.get? p = d.get? p :=
    fun p hp ↦ h p (.inr hp)
  have e0 : word d' (dataOf { c with dmem := d }) = word d (dataOf { c with dmem := d }) :=
    wag0 (by decide) (by decide) hC
  have e8 : word d' (dataOf { c with dmem := d } + BitVec.ofNat 64 8) =
      word d (dataOf { c with dmem := d } + BitVec.ofNat 64 8) := wag (o := 8) (by decide) (by decide) hC
  have f0 : word d' (word d (dataOf { c with dmem := d })) = word d (word d (dataOf { c with dmem := d })) :=
    wag0 (by decide) (by decide) hV
  refine ⟨?_, ?_, ?_⟩
  · funext q
    simp only [dataOf_upd c d d', qfF, qfRo, e0]
  · funext s e q
    simp only [dataOf_upd c d d', nOf_upd c d d', qfF, e8]
  · funext s e a b
    simp only [dataOf_upd c d d', qfF, e0, e8, f0]

theorem taskEntry_qfF [XHostV] (h : Host.prog = X86.Code.prog) :
    TaskEntry (Host.addrOf X86.Code.F.New_call_02b4ebba.offset) :=
  ⟨_, _, _, X86.Code.F.New_call_02b4ebba.placed h, rfl, rfl, by decide, by decide⟩

theorem stack_qfF : qfF.S + 88 ≤ poolStackBytes := by
  show 0 + 88 ≤ poolStackBytes
  decide

theorem ro0_qfF (m : MachineData) : nOf m = 0 → ∀ p, qfF.out m 0 0 p → ¬ qfF.ro m p := fun _ p ho ↦ by
  obtain ⟨-, h2⟩ := ho
  exact absurd h2 no0

end

/-! ## `g_powers` (`LayoutBuild.gpF`) -/

section

open X86.Pilot.LayoutBuild X86.Pilot.GPow X86.Pilot.GPowersTask

/-- **`gpF` reads its closure and `g_pow`'s tables.** -/
theorem reads_gpF [XHostV] :
    Reads gpF fun m p ↦ InRange (dataOf m) 8 p ∨ InRange loT 524288 p ∨ InRange hiT 524288 p ∨
      InRange mT 8 p := by
  intro c d d' h
  have hC : ∀ p, InRange (dataOf { c with dmem := d }) 8 p → d'.get? p = d.get? p := fun p hp ↦ h p (.inl hp)
  have e0 : word d' (dataOf { c with dmem := d }) = word d (dataOf { c with dmem := d }) :=
    wag0 (by decide) (by decide) hC
  have hg : ∀ x, gpowE { c with dmem := d' } (x % 2 ^ 32) = gpowE { c with dmem := d } (x % 2 ^ 32) := fun x ↦
    gpowE_congr (fun i hi ↦ by
      unfold gLo
      exact wag (a := loT) (o := 8 * i) (by decide) (by omega) fun p hp ↦ h p (.inr (.inl hp)))
      (fun i hi ↦ by
        unfold gHi
        exact wag (a := hiT) (o := 8 * i) (by decide) (by omega) fun p hp ↦ h p (.inr (.inr (.inl hp))))
      (Nat.mod_lt _ (by decide))
  refine ⟨?_, ?_, ?_⟩
  · funext q
    simp only [dataOf_upd c d d', gpF, gpRo]
  · funext s e q
    simp only [dataOf_upd c d d', nOf_upd c d d', gpF, e0]
  · funext s e a b
    simp only [dataOf_upd c d d', gpF, e0, hg]

theorem taskEntry_gpF [XHostV] (h : Host.prog = X86.Code.prog) :
    TaskEntry (Host.addrOf X86.Code.F.New_call_390ccfe5.offset) :=
  ⟨_, _, _, X86.Code.F.New_call_390ccfe5.placed h, rfl, rfl, by decide, by decide⟩

theorem stack_gpF [XHostV] : gpF.S + 88 ≤ poolStackBytes := by
  show 152 + 88 ≤ poolStackBytes
  decide

theorem ro0_gpF [XHostV] (m : MachineData) : nOf m = 0 → ∀ p, gpF.out m 0 0 p → ¬ gpF.ro m p := fun _ p ho ↦ by
  obtain ⟨-, h2⟩ := ho
  exact absurd h2 no0

end

/-! ## `filled` with 16-byte slots (`WitPFill.fF`) -/

section

open X86.Pilot.WitPFill

/-- **`fF` reads its closure and the value.** -/
theorem reads_fF : Reads fF fun m p ↦ InRange (dataOf m) 16 p ∨ InRange (word m.dmem (dataOf m)) 16 p := by
  intro c d d' h
  have hC : ∀ p, InRange (dataOf { c with dmem := d }) 16 p → d'.get? p = d.get? p := fun p hp ↦ h p (.inl hp)
  have hV : ∀ p, InRange (word d (dataOf { c with dmem := d })) 16 p → d'.get? p = d.get? p :=
    fun p hp ↦ h p (.inr hp)
  have e0 : word d' (dataOf { c with dmem := d }) = word d (dataOf { c with dmem := d }) :=
    wag0 (by decide) (by decide) hC
  have e8 : word d' (dataOf { c with dmem := d } + BitVec.ofNat 64 8) =
      word d (dataOf { c with dmem := d } + BitVec.ofNat 64 8) := wag (o := 8) (by decide) (by decide) hC
  have f0 : word d' (word d (dataOf { c with dmem := d })) = word d (word d (dataOf { c with dmem := d })) :=
    wag0 (by decide) (by decide) hV
  have f8 : word d' (word d (dataOf { c with dmem := d }) + BitVec.ofNat 64 8) =
      word d (word d (dataOf { c with dmem := d }) + BitVec.ofNat 64 8) :=
    wag (o := 8) (by decide) (by decide) hV
  refine ⟨?_, ?_, ?_⟩
  · funext q
    simp only [dataOf_upd c d d', fF, fRo, e0]
  · funext s e q
    simp only [dataOf_upd c d d', nOf_upd c d d', fF, e8]
  · funext s e a b
    simp only [dataOf_upd c d d', fF, e0, e8, f0, f8]

theorem taskEntry_fF [XHostV] (h : Host.prog = X86.Code.prog) :
    TaskEntry (Host.addrOf X86.Code.F.New_call_bc1a32db.offset) :=
  ⟨_, _, _, X86.Code.F.New_call_bc1a32db.placed h, rfl, rfl, by decide, by decide⟩

theorem stack_fF : fF.S + 88 ≤ poolStackBytes := by
  show 0 + 88 ≤ poolStackBytes
  decide

theorem ro0_fF (m : MachineData) : nOf m = 0 → ∀ p, fF.out m 0 0 p → ¬ fF.ro m p := fun _ p ho ↦ by
  obtain ⟨-, h2⟩ := ho
  exact absurd h2 no0

end

/-! ## `filled` with 32-byte slots (`FillFam.fam`) -/

section

open X86.Pilot.FillFam

/-- **`FillFam.fam` reads its closure and the value.** -/
theorem reads_fillFam : Reads fam fun m p ↦ InRange (dataOf m) 16 p ∨ InRange (vP m) 32 p := by
  intro c d d' h
  have hC : ∀ p, InRange (dataOf { c with dmem := d }) 16 p → d'.get? p = d.get? p := fun p hp ↦ h p (.inl hp)
  have eV : vP { c with dmem := d' } = vP { c with dmem := d } := wag0 (by decide) (by decide) hC
  have eL : lP { c with dmem := d' } = lP { c with dmem := d } := wag (o := 8) (by decide) (by decide) hC
  have hv : ∀ j < 4, word d' (vP { c with dmem := d } + BitVec.ofNat 64 (8 * j)) =
      word d (vP { c with dmem := d } + BitVec.ofNat 64 (8 * j)) := fun j hj ↦
    wag (o := 8 * j) (by decide) (by omega) fun p hp ↦ h p (.inr hp)
  refine ⟨?_, ?_, ?_⟩
  · funext q
    simp only [dataOf_upd c d d', fam, eV]
  · funext s e q
    simp only [nOf_upd c d d', fam, slotR, eL]
  · funext s e a b
    simp only [fam, eL, eV]
    exact propext ⟨fun H t h1 h2 j hj ↦ (H t h1 h2 j hj).trans (hv j hj),
      fun H t h1 h2 j hj ↦ (H t h1 h2 j hj).trans (hv j hj).symm⟩

theorem taskEntry_fillFam [XHostV] (h : Host.prog = X86.Code.prog) :
    TaskEntry (Host.addrOf X86.Code.F.New_call_2d27f094.offset) :=
  ⟨_, _, _, X86.Code.F.New_call_2d27f094.placed h, rfl, rfl, by decide, by decide⟩

theorem stack_fillFam : fam.S + 88 ≤ poolStackBytes := by
  show 0 + 88 ≤ poolStackBytes
  decide

theorem ro0_fillFam (m : MachineData) : nOf m = 0 → ∀ p, fam.out m 0 0 p → ¬ fam.ro m p := fun _ p ho ↦ by
  obtain ⟨-, h2⟩ := ho
  simp only [slotR, Nat.sub_self, Nat.mul_zero] at h2
  exact absurd h2 not_inRange_zero

end

end

end X86.Pilot.T0Fam2
