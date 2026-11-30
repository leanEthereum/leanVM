module

public import X86.Pilot.FvPHdPost

/-!
# `leanvm_fv_prove`'s guest: from `Program::from`'s return to 556

`fz_lo`, `fz_in`: the window below the frame and the frame's written parts are `Fz`. `fz_from`: the walk's and
`Program::from`'s writes are within `Fz`.
-/

namespace X86.Pilot.FvPHd

open X86 X86.Sym X86.Code X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.DropKit X86.Pilot.DropCall X86.Pilot.FvPModel X86.Pilot.FvPDefs X86.Pilot.FvPCuts X86.Pilot.FvPOwn
open X86.Pilot.FvPOut X86.Pilot.FvPHdWalks X86.Pilot.FvPMem
open X86.Code.F.Leanvm_fv_prove (code jumps)

@[expose] public section

section
variable [XHost] [AllocModel] {k K Kn : Nat} {M : Ms} {m : MachineData}

/-- The window below the frame as `Fz`. -/
theorem fz_lo (hpre : Pre K Kn M m) {q : BitVec 64} (h1 : (rspOf m).toNat - (stack + K) ≤ q.toNat)
    (h2 : q.toNat < (rspOf m).toNat - 19656) : Fz K m q := by
  obtain ⟨n1, n2, n3, n4, n5, -⟩ := nums hpre
  exact .inl (by rw [inRange_iff (by unfold frame; rw [n4]; omega), n4]; unfold frame; omega)

/-- A frame range as `Fz`. -/
theorem fz_in (hpre : Pre K Kn M m) {o n : Nat} (ho : 1920 ≤ o ∧ o + n ≤ 2040 ∨ 6152 ≤ o ∧ o + n ≤ 6384 ∨
    11792 ≤ o ∧ o + n ≤ 12024) {q : BitVec 64} (h : InRange (fa m o) n q) : Fz K m q := by
  obtain ⟨n1, n2, n3, n4, n5, -⟩ := nums hpre
  have hf := FvPNode.fa_nat hpre (o := o) (by omega)
  have f1 := FvPNode.fa_nat hpre (o := 1920) (by omega)
  have f2 := FvPNode.fa_nat hpre (o := 6152) (by omega)
  have f3 := FvPNode.fa_nat hpre (o := 11792) (by omega)
  rw [inRange_iff (by rw [hf]; omega), hf] at h
  rcases ho with ho | ho | ho
  · exact .inr (.inl (by rw [inRange_iff (by rw [f1]; omega), f1]; omega))
  · exact .inr (.inr (.inr (.inl (by rw [inRange_iff (by rw [f2]; omega), f2]; omega))))
  · exact .inr (.inr (.inl (by rw [inRange_iff (by rw [f3]; omega), f3]; omega)))

/-- **The walk's and `Program::from`'s writes** are within `Fz`. -/
theorem fz_from (hpre : Pre K Kn M m) {d : DataMem} (hk : Kept m.dmem d) {mc d' : MachineData}
    (ha : AtFrom m d mc) (hso : SameOutside mc.dmem d'.dmem (fun q => InRange (IsaFrom.outOf mc) 160 q ∨
      InRange (IsaFrom.outOf mc + BitVec.ofNat 64 224) 4 q ∨ InRange (IsaFrom.K mc) (stack + 1800) q ∨
      InRange base size q ∨ mc.dmem.get? q = none)) : SameOutside d d'.dmem (Fz K m) := by
  obtain ⟨n1, n2, n3, n4, n5, -⟩ := nums hpre
  have hkl := hpre.kLo
  have hkn := hpre.kN
  unfold frame at hkl
  have h8 := FvPNode.g8_nat hpre
  have hkk := k_nat hpre ha.rsp
  refine (ha.wr.trans hso).mono fun q hq => ?_
  rcases hq with (h | h) | h | h | h | h | h
  · rw [inRange_iff (by rw [h8]; omega_only [n2, n3, hkl, hkn]), h8] at h
    exact fz_lo hpre (by omega_only [h, n2, hkl, hkn]) (by omega_only [h, n2, hkl, hkn])
  · exact fz_in hpre (o := 1920) (n := 120) (.inl ⟨Nat.le_refl _, Nat.le_refl _⟩) h
  · rw [show IsaFrom.outOf mc = fa m 11792 from ha.rdi] at h
    exact fz_in hpre (o := 11792) (n := 160) (.inr (.inr ⟨Nat.le_refl _, by decide⟩)) h
  · rw [show IsaFrom.outOf mc = fa m 11792 from ha.rdi, FvPNode.fa_add] at h
    exact fz_in hpre (o := 11792 + 224) (n := 4) (.inr (.inr ⟨by decide, by decide⟩)) h
  · rw [inRange_iff (by rw [hkk]; omega_only [n2, n3, hkl, hkn]), hkk] at h
    exact fz_lo hpre (by omega_only [h, n2, hkl, hkn]) (by omega_only [h, n2, hkl, hkn])
  · exact .inr (.inr (.inr (.inr (.inl h))))
  · exact .inr (.inr (.inr (.inr (.inr (ByteVecKit.none_of_kept (hk.trans ha.kept) h)))))

end

end

end X86.Pilot.FvPHd
