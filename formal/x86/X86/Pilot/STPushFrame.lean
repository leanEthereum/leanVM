module

public import X86.Pilot.STPushMiss

/-!
# `Hints::push`: the whole frame

`PFr`: every byte `Hints::push` may change: the stack window, bytes that were not data memory, the hints' header and
block, a stream's vector's block, the registry. `frameHit`, `frameMiss`: from `Hints::stream`'s frame and the push's.
-/

namespace X86.Pilot.STPush

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit

@[expose] public section

variable [AllocModel]

/-- The bytes `Hints::push` may change. -/
def PFr (m : MachineData) (a : BitVec 64) : Prop :=
  InRange (W m) (stack + 328) a ∨ m.dmem.get? a = none ∨ InRange (reg m .rdi) 24 a ∨
    InRange (ptrAt m.dmem (reg m .rdi)) (blkAt m.dmem (reg m .rdi) 48) a ∨
    (∃ i < lenAt m.dmem (reg m .rdi), InRange (ptrAt m.dmem (svA m.dmem (reg m .rdi) i))
      (blkAt m.dmem (svA m.dmem (reg m .rdi) i) 24) a) ∨ InRange base size a

omit [AllocModel] in
theorem none_of_kept {d d' : DataMem} (hk : Kept d d') {a : BitVec 64} (h : d'.get? a = none) : d.get? a = none := by
  rcases e : d.get? a with _ | x
  · rfl
  · have := hk a (by rw [e]; rfl)
    rw [h] at this
    exact absurd this (by decide)

theorem B48_win {m : MachineData} (hpre : Pre m) {a : BitVec 64} (h : InRange (B m) 48 a) :
    InRange (W m) (stack + 328) a := by
  obtain ⟨hB, hW, h0, w0, -, -⟩ := geo hpre
  rw [inRange_iff (by omega_only [hB, h0, w0])] at h
  rw [inRange_iff (by omega_only [w0])]
  omega_only [h, hB, hW, h0]

theorem W1_win {m m1 : MachineData} (hpre : Pre m) (hA : AtCall m m1) {a : BitVec 64}
    (h : InRange (STStream.W m1) (stack + 280) a) : InRange (W m) (stack + 328) a := by
  obtain ⟨hB, hW, h0, w0, -, -⟩ := geo hpre
  have hW1 := W1_nat hpre hA
  rw [inRange_iff (by omega_only [hW1, hB, h0])] at h
  rw [inRange_iff (by omega_only [w0])]
  omega_only [h, hW1, hB, hW, h0]

/-- **The frame after a hit**. -/
theorem frameHit {m m1 mS m' : MachineData} (hpre : Pre m) (hA : AtCall m m1)
    (hfr : SameOutside m1.dmem mS.dmem (InRange (STStream.W m1) (stack + 280))) (hk : Kept m1.dmem mS.dmem)
    {i : Nat} (hidx : STStream.idxOf m1 = some i)
    (hrax : reg mS .rax = STStream.ptrM m1 + BitVec.ofNat 64 (48 * i + 24)) {ws : List (BitVec 64)}
    (hvp : VPush (reg mS .rax) ws mS.dmem m'.dmem (InRange (W m) (stack + 328))) :
    SameOutside m.dmem m'.dmem (PFr m) := by
  obtain ⟨hB, hW, h0, w0, wG, b0⟩ := geo hpre
  have hW1 := W1_nat hpre hA
  have hi : i < lenAt m.dmem (reg m .rdi) := by
    have := List.mem_range.mp (List.mem_of_find?_eq_some hidx)
    unfold STStream.lenM STStream.vOf at this
    rwa [hA.rdi, len1 hpre hA] at this
  have hle := (hpre.st m1 hA).vec.le
  unfold STStream.vOf at hle
  rw [hA.rdi, cap1 hpre hA, len1 hpre hA] at hle
  have hc : capAt m.dmem (reg m .rdi) ≠ 0 := by omega
  obtain ⟨-, o4, -, bW⟩ := blkNums hpre hA hc
  have hr : reg mS .rax = svA m.dmem (reg m .rdi) i := by
    rw [hrax]
    unfold STStream.ptrM STStream.vOf svA
    rw [hA.rdi, ptr1 hpre hA]
  rw [hr] at hvp
  have hmS : ∀ a, Off m a → mS.dmem.get? a = m.dmem.get? a := fun a ha => by
    rw [hfr a fun h => ?_, hA.fr a (off_notB hpre ha)]
    unfold Off at ha
    rw [inRange_iff (by omega_only [hW1, hB, h0])] at h
    omega_only [h, ha, hW1, hB, hW, h0]
  have er : (svA m.dmem (reg m .rdi) i).toNat = (ptrAt m.dmem (reg m .rdi)).toNat + (48 * i + 24) :=
    toNat_add_ofNat _ _ (by omega)
  have hrw : ∀ o, o + 8 ≤ 24 → word mS.dmem (svA m.dmem (reg m .rdi) i + BitVec.ofNat 64 o) =
      word m.dmem (svA m.dmem (reg m .rdi) i + BitVec.ofNat 64 o) :=
    fun o ho => word_congr fun j hj => hmS _ (by
      unfold Off
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega_only [er, o4, hi, hle, ho, hj])]
      omega_only [er, bW, hi, hle, ho, hj])
  have hw0 : word mS.dmem (svA m.dmem (reg m .rdi) i) = word m.dmem (svA m.dmem (reg m .rdi) i) := by
    have := hrw 0 (by decide)
    simpa only [BitVec.add_zero] using this
  have hblk : blkAt mS.dmem (svA m.dmem (reg m .rdi) i) 24 = blkAt m.dmem (svA m.dmem (reg m .rdi) i) 24 := by
    unfold blkAt capAt; rw [hw0]
  have hptr : ptrAt mS.dmem (svA m.dmem (reg m .rdi) i) = ptrAt m.dmem (svA m.dmem (reg m .rdi) i) :=
    hrw 8 (by decide)
  have hkm : Kept m.dmem mS.dmem := hA.kept.trans hk
  obtain ⟨-, -, -, hnb, -, -, hf3⟩ := hvp
  refine ((hA.fr.trans hfr).trans hf3).mono fun a h => ?_
  rcases h with (h | h) | h | h | h | h | h
  · exact .inl (B48_win hpre h)
  · exact .inl (W1_win hpre hA h)
  · refine .inr (.inr (.inr (.inl ?_)))
    unfold blkAt
    simp only [hc, ↓reduceIte]
    rw [inRange_iff (by omega_only [er, o4, hi, hle])] at h
    rw [inRange_iff (by omega_only [o4])]
    omega_only [h, er, hi, hle]
  · rw [hblk, hptr] at h
    exact .inr (.inr (.inr (.inr (.inl ⟨i, hi, h⟩))))
  · by_cases ho : InRange (ptrAt mS.dmem (svA m.dmem (reg m .rdi) i))
      (blkAt mS.dmem (svA m.dmem (reg m .rdi) i) 24) a
    · rw [hblk, hptr] at ho
      exact .inr (.inr (.inr (.inr (.inl ⟨i, hi, ho⟩))))
    · obtain ⟨j, hj, e⟩ := PushSiteKit.of_inRange h
      rw [e] at ho ⊢
      exact .inr (.inl (none_of_kept hkm (hnb j hj ho)))
  · exact .inr (.inr (.inr (.inr (.inr h))))
  · exact .inl h

end

end X86.Pilot.STPush
