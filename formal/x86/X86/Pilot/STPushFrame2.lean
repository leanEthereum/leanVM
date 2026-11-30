module

public import X86.Pilot.STPushFrame

/-!
# `Hints::push`: the whole frame after a miss

`frameMiss`: the bytes a miss changes are the window, the hints' header, the old block, bytes of the grown block or
the name's copy or the stream's new block (each not data memory at the entry, or in the old block), the registry.
-/

namespace X86.Pilot.STPush

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit

@[expose] public section

variable [AllocModel]

theorem old_eq {m m1 : MachineData} (hpre : Pre m) (hA : AtCall m m1) {a : BitVec 64} :
    InRange (STStream.ptrM m1) (STStream.blkM m1) a ↔
      InRange (ptrAt m.dmem (reg m .rdi)) (blkAt m.dmem (reg m .rdi) 48) a := by
  unfold STStream.ptrM STStream.blkM STStream.vOf blkAt
  rw [hA.rdi, ptr1 hpre hA, cap1 hpre hA]

/-- **The frame after a miss**. -/
theorem frameMiss {m m1 mS m' : MachineData} (hpre : Pre m) (hA : AtCall m m1)
    (hsv : SavedOut m1 mS (InRange (STStream.ptrM m1) (STStream.blkM m1))) (hpp : STStream.PushPost m1 mS)
    {ws : List (BitVec 64)} (hvp : VPush (reg mS .rax) ws mS.dmem m'.dmem (InRange (W m) (stack + 328))) :
    SameOutside m.dmem m'.dmem (PFr m) := by
  obtain ⟨q, -, hq1, hV, hel, hnb, -, -, hfr, hrax⟩ := hpp
  have hv : STStream.vOf m1 = reg m .rdi := hA.rdi
  rw [hv] at hV hel hnb hrax
  have hL : lenAt mS.dmem (reg m .rdi) = STStream.lenM m1 + 1 := by
    have := congrArg List.length hel
    rw [elems_len, List.length_append, STStream.xsOf, elems_len] at this
    simpa using this
  rw [hL] at hel
  have hlast := elems_at hel (elems_len _ _ _ _)
  rw [STStream.elem6] at hlast
  simp only [List.cons.injEq] at hlast
  obtain ⟨-, -, -, w24, -, -, -⟩ := hlast
  have hle := hV.le
  rw [hL] at hle
  have hc : capAt mS.dmem (reg m .rdi) ≠ 0 := by omega
  obtain ⟨-, -, -, o4, -, -⟩ := hV.own hc
  have hcapOk := hV.capOk
  unfold NoWrap at o4
  have hkm1 : Kept m.dmem m1.dmem := hA.kept
  -- a byte of the grown block: not data memory at the entry, or in the old block
  have hno : ∀ a, InRange (ptrAt mS.dmem (reg m .rdi)) (capAt mS.dmem (reg m .rdi) * 48) a →
      m.dmem.get? a = none ∨ InRange (ptrAt m.dmem (reg m .rdi)) (blkAt m.dmem (reg m .rdi) 48) a := fun a h => by
    by_cases ho : InRange (STStream.ptrM m1) (STStream.blkM m1) a
    · exact .inr ((old_eq hpre hA).mp ho)
    · obtain ⟨j, hj, e⟩ := PushSiteKit.of_inRange h
      rw [e] at ho ⊢
      exact .inl (none_of_kept hkm1 (hnb j hj ho))
  have er : (reg mS .rax).toNat = (ptrAt mS.dmem (reg m .rdi)).toNat + (48 * STStream.lenM m1 + 24) := by
    rw [hrax]; exact toNat_add_ofNat _ _ (by omega)
  have hc0 : word mS.dmem (reg mS .rax) = 0 := by
    rw [hrax, show 48 * STStream.lenM m1 + 24 = 48 * STStream.lenM m1 + 24 from rfl, BitVec.ofNat_add,
      ← BitVec.add_assoc]
    exact w24
  have hblk0 : blkAt mS.dmem (reg mS .rax) 24 = 0 := by
    unfold blkAt capAt; rw [hc0]; rfl
  obtain ⟨-, -, -, hnb2, -, -, hf3⟩ := hvp
  rw [hblk0] at hnb2 hf3
  refine ((hA.fr.trans hfr).trans hf3).mono fun a h => ?_
  rcases h with (h | h) | h | h | h | h | h
  · exact .inl (B48_win hpre h)
  · unfold STStream.Fr at h
    rw [hv] at h
    rcases h with h | h | h | h | h | h
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (.inl ((old_eq hpre hA).mp h))))
    · rcases hno a h with h' | h'
      · exact .inr (.inl h')
      · exact .inr (.inr (.inr (.inl h')))
    · by_cases hn : STStream.nOf m1 = 0
      · rw [hn] at h; unfold InRange at h; omega
      · obtain ⟨j, hj, e⟩ := PushSiteKit.of_inRange h
        rw [e]
        exact .inr (.inl (none_of_kept hkm1 ((hq1 hn).1.2.1 j hj)))
    · exact .inr (.inr (.inr (.inr (.inr h))))
    · exact .inl (W1_win hpre hA h)
  · rcases hno a (by
      rw [inRange_iff (by omega_only [er, o4, hle])] at h
      rw [inRange_iff (by omega_only [o4])]
      omega_only [h, er, hle]) with h' | h'
    · exact .inr (.inl h')
    · exact .inr (.inr (.inr (.inl h')))
  · unfold InRange at h; omega
  · obtain ⟨j, hj, e⟩ := PushSiteKit.of_inRange h
    have hn := hnb2 j hj (fun h' => by unfold InRange at h'; omega)
    rw [e]
    rcases hm : m.dmem.get? (ptrAt m'.dmem (reg mS .rax) + BitVec.ofNat 64 j) with _ | x
    · exact .inr (.inl hm)
    · by_cases ho : InRange (STStream.ptrM m1) (STStream.blkM m1) (ptrAt m'.dmem (reg mS .rax) + BitVec.ofNat 64 j)
      · exact .inr (.inr (.inr (.inl ((old_eq hpre hA).mp ho))))
      · have := hsv.2.1 _ ho (hkm1 _ (by rw [hm]; rfl))
        rw [hn] at this
        exact absurd this (by decide)
  · exact .inr (.inr (.inr (.inr (.inr h))))
  · exact .inl h

/-- **`Hints::push`'s postcondition with its frame**. -/
def PostF (m m' : MachineData) : Prop := Post m m' ∧ SameOutside m.dmem m'.dmem (PFr m)

end

end X86.Pilot.STPush
