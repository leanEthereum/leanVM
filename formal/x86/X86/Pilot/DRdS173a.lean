module

public import X86.Pilot.DRdFoldKit2

/-!
# `round`: the challenge stored (173), before `fold(u)`

From `A173` the walk writes the return address, `challenges`' length word and its new slot (`WS`). `pre`: the frame,
`Dty`, the layout and `u`'s block as at the entry, at the call. `kr`: a range apart from the stack window, the
registry, `challenges`' header and block keeps its bytes through the walk and `fold`.
-/

namespace X86.Pilot.DRd.F2

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.SampleVecModel
open X86.Pilot.ADCallees.RoundAD (selfOf msOf csOf uOf mOf hdrs blks msg smp)

@[expose] public section

section
variable [XHostV] [AllocModel] {K : Nat} {m : MachineData}

/-- `challenges`' new slot, as a number. -/
def slotN (m : MachineData) (d : DataMem) : Nat := (ptrAt d (csOf m)).toNat + 16 * lenAt d (csOf m)

/-- What the walk from 173 writes. -/
def WS (m : MachineData) (d : DataMem) (q : BitVec 64) : Prop :=
  ((B m).toNat + 8 ≤ q.toNat ∧ q.toNat < (B m).toNat + 16) ∨
    ((csOf m).toNat + 16 ≤ q.toNat ∧ q.toNat < (csOf m).toNat + 24) ∨ (slotN m d ≤ q.toNat ∧ q.toNat < slotN m d + 16)

/-- A range apart from the stack window, the registry and `challenges`' header and block keeps its bytes. -/
theorem kr {d d2 : DataMem} {cp : BitVec 64} {cn : Nat} (hpre : Pre K m) (hcn : cp.toNat + cn ≤ 2 ^ 64)
    (kq : ∀ q, (d.get? q).isSome → ¬InRange base size q → ¬((W K m).toNat ≤ q.toNat ∧ q.toNat < (B m).toNat + 16) →
      ¬InRange (B m + BitVec.ofNat 64 80) 24 q → ¬InRange (csOf m) 24 q → ¬InRange cp cn q → d2.get? q = d.get? q)
    {a : BitVec 64} {n : Nat} (hn : NoWrap a n) (hm : Mapped d a n)
    (h5 : SepR (a, n) (W K m, stack + K + 8)) (h6 : SepR (a, n) (base, size)) (h2 : SepR (a, n) (csOf m, 24))
    (h10 : SepR (a, n) (cp, cn)) :
    ∀ i < n, d2.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i) := by
  intro i hi
  have hn0 : n ≠ 0 := by omega
  unfold NoWrap at hn
  have hq : (a + BitVec.ofNat 64 i).toNat = a.toNat + i := toNat_add_ofNat _ _ (by omega)
  obtain ⟨g1, g2, g3, g4, g5⟩ := geo hpre
  have b0 := base_nw (self := ‹AllocModel›)
  unfold NoWrap at b0
  have hcs := (hpre.rd.hMap (csOf m) (by simp [hdrs])).2
  unfold NoWrap at hcs
  have a5 := h5 hn0 (by show stack + K + 8 ≠ 0; omega)
  have a2 := h2 hn0 (by show (24 : Nat) ≠ 0; decide)
  unfold Apart at a5 a2
  dsimp only at a5 a2
  refine kq _ (hm i hi) (fun hb => ?_) (by rw [hq]; omega) ?_ (by rw [inRange_iff hcs, hq]; omega) (fun hc => ?_)
  · have hs0 : size ≠ 0 := by intro e; unfold InRange at hb; rw [e] at hb; omega
    have a6 := h6 hn0 hs0
    unfold Apart at a6
    dsimp only at a6
    rw [inRange_iff b0, hq] at hb
    omega
  · rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega), hq]
    omega
  · have hc0 : cn ≠ 0 := by intro e; unfold InRange at hc; rw [e] at hc; omega
    have a10 := h10 hn0 hc0
    unfold Apart at a10
    dsimp only at a10
    rw [inRange_iff hcn, hq] at hc
    omega

/-- The layout's ranges at 173 against the walk's writes, as numbers. -/
theorem nums {k : Nat} {st : MachineState} (hA : A173 k K m st) :
    let cp := ptrAt st.data.dmem (csOf m)
    let cn := capAt st.data.dmem (csOf m) * 16
    lenAt st.data.dmem (csOf m) + 1 ≤ capAt st.data.dmem (csOf m) ∧ cp.toNat + cn ≤ 2 ^ 64 ∧
      blkR st.data.dmem (csOf m) 16 = (cp, cn) ∧ Mapped st.data.dmem cp cn ∧
      Apart (csOf m) 24 (W K m) (stack + K + 8) ∧ Apart (W K m) (stack + K + 8) cp cn ∧ Apart (csOf m) 24 cp cn ∧
      (size ≠ 0 → Apart (csOf m) 24 base size ∧ Apart base size cp cn ∧
        Apart (W K m) (stack + K + 8) base size) := by
  intro cp cn
  have hL := hA.h2.lay
  have hr := hA.cs.room
  have hcb : blkR st.data.dmem (csOf m) 16 = (cp, cn) := by
    unfold blkR blkAt; rw [ite_eq_right (show ¬capAt st.data.dmem (csOf m) = 0 by omega)]
  have hbm := hL.map (blkR st.data.dmem (csOf m) 16) (by simp)
  rw [hcb] at hbm
  have hcn0 : cn ≠ 0 := by show capAt st.data.dmem (csOf m) * 16 ≠ 0; omega
  have hW0 : stack + K + 8 ≠ 0 := by omega
  have a25 := lap hL 2 5 (by decide) (by simp) rfl rfl
  have a510 := lap hL 5 10 (by decide) (by simp) rfl rfl
  have a210 := lap hL 2 10 (by decide) (by simp) rfl rfl
  have a26 := lap hL 2 6 (by decide) (by simp) rfl rfl
  have a610 := lap hL 6 10 (by decide) (by simp) rfl rfl
  have a56 := lap hL 5 6 (by decide) (by simp) rfl rfl
  rw [hcb] at a510 a210 a610
  have h24 : (24 : Nat) ≠ 0 := by decide
  exact ⟨hr, hbm.2, hcb, hbm.1, a25 h24 hW0, a510 hW0 hcn0, a210 h24 hcn0,
    fun hs => ⟨a26 h24 hs, a610 hs hcn0, a56 hW0 hs⟩⟩

end

end

end X86.Pilot.DRd.F2
