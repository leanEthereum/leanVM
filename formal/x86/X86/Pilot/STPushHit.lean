module

public import X86.Pilot.STPushCases

/-!
# `Hints::push`: a hit

`hitP`: when `Hints::stream` finds stream `i`, its vector `svA i` at directive 10, the precondition's facts on it
carried across the call (memory outside the window is the entry's).
-/

namespace X86.Pilot.STPush

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit

@[expose] public section

variable [AllocModel]

/-- The hints' block as numbers, apart from the window. -/
theorem blkNums {m m1 : MachineData} (hpre : Pre m) (hA : AtCall m m1) (hc : capAt m.dmem (reg m .rdi) ≠ 0) :
    Mapped m1.dmem (ptrAt m.dmem (reg m .rdi)) (capAt m.dmem (reg m .rdi) * 48) ∧
      (ptrAt m.dmem (reg m .rdi)).toNat + capAt m.dmem (reg m .rdi) * 48 ≤ 2 ^ 64 ∧
      ((ptrAt m.dmem (reg m .rdi)).toNat + capAt m.dmem (reg m .rdi) * 48 ≤ base.toNat ∨
        base.toNat + size ≤ (ptrAt m.dmem (reg m .rdi)).toNat) ∧
      ((ptrAt m.dmem (reg m .rdi)).toNat + capAt m.dmem (reg m .rdi) * 48 ≤ (W m).toNat ∨
        (W m).toNat + (stack + 336) ≤ (ptrAt m.dmem (reg m .rdi)).toNat) := by
  have own := (hpre.st m1 hA).vec.own
  unfold STStream.vOf at own
  rw [hA.rdi, cap1 hpre hA, ptr1 hpre hA] at own
  obtain ⟨-, -, o3, o4, o5, -⟩ := own hc
  have bW := hpre.bW hc
  unfold NoWrap at o4
  unfold Apart at o5 bW
  exact ⟨o3, o4, o5, bW⟩

/-- **A hit**: the facts at directive 10 for stream `i`'s vector. -/
theorem hitP {m m1 mS : MachineData} (hpre : Pre m) (hA : AtCall m m1)
    (hsv : SavedOut m1 mS (InRange (STStream.ptrM m1) (STStream.blkM m1)))
    (hfr : SameOutside m1.dmem mS.dmem (InRange (STStream.W m1) (stack + 280))) (hk : Kept m1.dmem mS.dmem)
    (hl : ∀ a, live mS.dmem a = live m1.dmem a) {i : Nat} (hidx : STStream.idxOf m1 = some i)
    (hrax : reg mS .rax = STStream.ptrM m1 + BitVec.ofNat 64 (48 * i + 24))
    (h14 : reg m1 .r14 = word m.dmem (eOf m)) (h15 : reg m1 .r15 = word m.dmem (eOf m + BitVec.ofNat 64 8))
    (h12 : reg m1 .r12 = word m.dmem (eOf m + BitVec.ofNat 64 16)) (hbp : reg m1 .rbp = reg m .rbp)
    (hsp : rspOf mS = rspOf m1 + 8#64) (hws : WordsAt m1.dmem (B m) (ws m)) :
    P m (reg mS .rax) mS := by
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
  obtain ⟨o3, o4, o5, bW⟩ := blkNums hpre hA hc
  have hr : reg mS .rax = svA m.dmem (reg m .rdi) i := by
    rw [hrax]
    unfold STStream.ptrM STStream.vOf svA
    rw [hA.rdi, ptr1 hpre hA]
  -- memory outside the window is the entry's
  have hmS : ∀ a, Off m a → mS.dmem.get? a = m.dmem.get? a := fun a ha => by
    rw [hfr a fun h => ?_, hA.fr a (off_notB hpre ha)]
    unfold Off at ha
    rw [inRange_iff (by omega_only [hW1, hB, h0])] at h
    omega_only [h, ha, hW1, hB, hW, h0]
  have hkm : Kept m.dmem mS.dmem := hA.kept.trans hk
  have hlm : ∀ a, live mS.dmem a = live m.dmem a := fun a => by
    rw [hl, MallocKit.live_eq hA.fr (fun t ht h => ?_) a]
    rw [inRange_iff (by omega_only [hB, h0, w0]), toNat_add_ofNat _ _ (by omega_only [b0, ht])] at h
    omega_only [h, wG, hB, hW, h0, ht]
  obtain ⟨hV0, hbW0, hfit0⟩ := hpre.sv i hi
  obtain ⟨r, hrdef⟩ : ∃ r, svA m.dmem (reg m .rdi) i = r := ⟨_, rfl⟩
  rw [hrdef] at hV0 hbW0 hfit0
  have er : r.toNat = (ptrAt m.dmem (reg m .rdi)).toNat + (48 * i + 24) := by
    rw [← hrdef]; exact toNat_add_ofNat _ _ (by omega)
  have hrw : ∀ o, o + 8 ≤ 24 → word mS.dmem (r + BitVec.ofNat 64 o) = word m.dmem (r + BitVec.ofNat 64 o) :=
    fun o ho => word_congr fun j hj => hmS _ (by
      unfold Off
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega_only [er, o4, hi, hle, ho, hj])]
      omega_only [er, bW, hi, hle, ho, hj])
  have hw0 : word mS.dmem r = word m.dmem r := by
    have := hrw 0 (by decide)
    simpa only [BitVec.add_zero] using this
  have hcap : capAt mS.dmem r = capAt m.dmem r := by unfold capAt; rw [hw0]
  have hptr : ptrAt mS.dmem r = ptrAt m.dmem r := hrw 8 (by decide)
  have hlen : lenAt mS.dmem r = lenAt m.dmem r := by unfold lenAt; rw [hrw 16 (by decide)]
  rw [hr, hrdef]
  refine P.mk' hpre hA (.inr hsv) h14 h15 h12 hbp hsp ?_ (winM hpre hA hsv) (hV0.keep hw0 hptr hlen hlm hkm)
    ((mapped_sub o3 (by unfold NoWrap; exact o4) (by omega_only [er]) (by omega_only [er, hi, hle])).of_kept hk)
    (by unfold NoWrap; omega_only [er, o4, hi, hle]) (by unfold Apart; omega_only [er, o5, hi, hle])
    (by unfold Apart; omega_only [er, bW, hi, hle]) (fun h => by rw [hcap, hptr]; exact hbW0 (by rwa [hcap] at h))
    (fun h => by rw [hcap]; exact hfit0 (by rwa [hcap, hlen] at h)) (hr.trans hrdef)
  exact hws.keep hfr (frame_out hpre fun a h1 h2 h => by
    rw [inRange_iff (by omega_only [hW1, hB, h0])] at h
    omega_only [h, h1, hW1, hB, h0])

end

end X86.Pilot.STPush
