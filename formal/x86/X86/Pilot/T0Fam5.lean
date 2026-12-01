module

public import X86.Pilot.T0FamKit
public import X86.Pilot.WhirCommitPDMFam

/-!
# Per-family facts for thread 0's dispatch bridge, 5

`MFam.fam` (`hash_many_from_state_uninit`'s parents, `New_call_de135192`): `Reads` (the closure, the children
header, the children of every parent below `plA`, the zero state), the task's entry, the stack within a worker's,
the empty dispatch's outputs.
-/

namespace X86.Pilot.T0Fam5

open Std X86 X86.End X86.Pilot.DispatchKit X86.Pilot.PoolEnd X86.Pilot.T0Bridge X86.Pilot.T0FamKit

open X86.Pilot.HashMany (finalAt absorbAt padAt msgAt tailAt)
open X86.Pilot.KeccakF (lanesAt tbl)
open X86.Pilot.NC24Walks (zL)

@[expose] public section

/-- `hash_from_state` over 64 bytes reads the 200-byte state and the 64 bytes. -/
theorem finalAt_congr {d d' : DataMem} {s a : BitVec 64} (hs : ∀ p, InRange s 200 p → d'.get? p = d.get? p)
    (ha : ∀ p, InRange a 64 p → d'.get? p = d.get? p) : finalAt d' s a 64 = finalAt d s a 64 := by
  have h1 : lanesAt d' s = lanesAt d s := by
    unfold lanesAt
    congr 1
    funext j
    rw [wag (o := 8 * j.val) (by decide) (by have := j.isLt; omega) hs]
  have hp : ∀ i, padAt d' a 64 i = padAt d a 64 i := fun i ↦ by
    unfold padAt
    by_cases hi : i < 64 % 136
    · simp only [hi, ite_true]
      unfold msgAt
      rw [ha _ (by
        rw [show 136 * (64 / 136) = 0 from rfl, Nat.zero_add]
        exact X86.Conc.inRange_ofNat' (by omega) (by decide))]
    · simp only [hi, ite_false]
  have h2 : tailAt d' a 64 = tailAt d a 64 := by
    funext j
    unfold tailAt
    simp only [hp]
  unfold finalAt
  simp only [Nat.reduceDiv, absorbAt, h1, h2]

section

open X86.Pilot.MFam

/-- **`MFam.fam` reads its closure, the children's header, the children and the zero state.** -/
theorem reads_mfam [XHostV] :
    Reads fam fun m p ↦ InRange (dataOf m) 32 p ∨ InRange (hdA m) 24 p ∨
      (∃ u < plA m, InRange (cpA m + BitVec.ofNat 64 (64 * u)) 64 p) ∨ InRange (tbl zL) 200 p := by
  intro c d d' h
  have hC : ∀ p, InRange (dataOf { c with dmem := d }) 32 p → d'.get? p = d.get? p := fun p hp ↦ h p (.inl hp)
  have eh : hdA { c with dmem := d' } = hdA { c with dmem := d } := wag0 (by decide) (by decide) hC
  have ep : ppA { c with dmem := d' } = ppA { c with dmem := d } := wag (o := 8) (by decide) (by decide) hC
  have el : plA { c with dmem := d' } = plA { c with dmem := d } :=
    congrArg BitVec.toNat (wag (o := 24) (by decide) (by decide) hC)
  have hH : ∀ p, InRange (hdA { c with dmem := d }) 24 p → d'.get? p = d.get? p := fun p hp ↦ h p (.inr (.inl hp))
  have ec : cpA { c with dmem := d' } = cpA { c with dmem := d } := by
    unfold cpA; rw [eh]; exact wag (o := 8) (by decide) (by decide) hH
  have ecl : clA { c with dmem := d' } = clA { c with dmem := d } := by
    unfold clA; rw [eh]; exact congrArg BitVec.toNat (wag (o := 16) (by decide) (by decide) hH)
  have hz : ∀ p, InRange (tbl zL) 200 p → d'.get? p = d.get? p := fun p hp ↦ h p (.inr (.inr (.inr hp)))
  have hw : ∀ u < plA { c with dmem := d }, ∀ j, parW { c with dmem := d' } u j = parW { c with dmem := d } u j :=
    fun u hu j ↦ by
      unfold parW
      rw [ec, finalAt_congr hz fun p hp ↦ h p (.inr (.inr (.inl ⟨u, hu, hp⟩)))]
  refine ⟨?_, ?_, ?_⟩
  · funext q
    simp only [fam, dataOf_upd c d d', eh, ecl, ec]
  · funext s e q
    simp only [fam, outR, nOf_upd c d d', ep, el]
  · funext s e a b
    simp only [fam, ep, el]
    refine propext ⟨fun H u h1 h2 j hj ↦ ?_, fun H u h1 h2 j hj ↦ ?_⟩
    · exact (H u h1 h2 j hj).trans (hw u (by omega) j)
    · exact (H u h1 h2 j hj).trans (hw u (by omega) j).symm

theorem taskEntry_mfam [XHostV] (h : Host.prog = X86.Code.prog) :
    TaskEntry (Host.addrOf X86.Code.F.New_call_de135192.offset) :=
  ⟨_, _, _, X86.Code.F.New_call_de135192.placed h, rfl, rfl, by decide, by decide⟩

theorem stack_mfam [XHostV] : fam.S + 88 ≤ poolStackBytes := by
  show 3104 + 88 ≤ poolStackBytes
  decide

theorem ro0_mfam [XHostV] (m : MachineData) :
    DispatchKit.nOf m = 0 → ∀ p, fam.out m 0 0 p → ¬ fam.ro m p := fun _ p ho ↦ by
  obtain ⟨-, h2⟩ := ho
  unfold outR InRange at h2
  omega

end

end

end X86.Pilot.T0Fam5
