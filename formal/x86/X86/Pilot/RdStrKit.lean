module

public import X86.Pilot.PushLoopKit
public import X86.Pilot.GrowNNAmortized

/-!
# A push site through `grow_amortized`

`growPostA`: back from `grow_amortized` (`PostNN`, `Ok`) called on a vector's header at `v` (`self`'s 16 bytes, the
length at 16 outside them), as `PushKit.growPost` for `grow_one`: the header's capacity the new one, the length kept,
the block moved, the vector against a loop's entry carried (`VecRel.grow`), the growth's frame and `SavedOut`.
-/

namespace X86.Pilot.RdStrKit

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.GrowKit X86.Pilot.PushKit X86.Pilot.PushLoopKit

@[expose] public section

variable [AllocModel]

/-- **Back from `grow_amortized`** at a push site. -/
theorem growPostA {m m' : MachineData} {d0 : DataMem} {v p0 : BitVec 64} {e n0 : Nat}
    (hv : GrowAmortized.selfOf m = v) (he : GrowAmortized.elemOf m = e) (he0 : 0 < e)
    (hR : VecRel d0 m.dmem v e p0 n0) (hpre : GrowAmortized.PreNN m) (hvM : Mapped m.dmem v 24)
    (hvN : NoWrap v 24) (hvG : Apart v 24 base size) (hvW : Apart v 24 (GrowAmortized.W m) (stack + 208))
    (hq : GrowAmortized.PostNN m m') :
    VecRel d0 m'.dmem v e p0 n0 ∧ capAt m'.dmem v = GrowAmortized.newCap m ∧ lenAt m'.dmem v = lenAt m.dmem v ∧
      capAt m.dmem v < capAt m'.dmem v ∧
      Moved m.dmem m'.dmem (ptrAt m.dmem v) (capAt m.dmem v * e) (ptrAt m'.dmem v) (capAt m'.dmem v * e)
        (GrowAmortized.alignOf m) ∧
      SameOutside m.dmem m'.dmem (fun q => InRange v 16 q ∨ InRange (ptrAt m.dmem v) (capAt m.dmem v * e) q ∨
        InRange (ptrAt m'.dmem v) (capAt m'.dmem v * e) q ∨ InRange base size q ∨
        InRange (GrowAmortized.W m) (stack + 200) q) ∧
      SavedOut m m' (InRange (ptrAt m.dmem v) (capAt m.dmem v * e)) := by
  obtain ⟨⟨h1, -, h3⟩, hax⟩ := hq
  obtain ⟨-, hw, hM, hF⟩ := h1 hax
  have hc : GrowAmortized.capOf m = capAt m.dmem v := by unfold GrowAmortized.capOf capAt; rw [hv]
  have hp : GrowAmortized.ptrOf m = ptrAt m.dmem v := by unfold GrowAmortized.ptrOf ptrAt; rw [hv]
  have hos : GrowAmortized.osz m = capAt m.dmem v * e := by
    unfold GrowAmortized.osz; rw [hc, he]; split
    · next h0 => rw [h0, Nat.zero_mul]
    · rfl
  have hfit := hpre.fit
  have hal := hpre.pre.al2
  have hal1 : 1 ≤ GrowAmortized.alignOf m := by rw [hal]; exact Nat.one_le_two_pow
  rw [he] at hfit
  have hmn := GrowAmortized.minNZ_le (GrowAmortized.elemOf m)
  have hlt : capAt m.dmem v < GrowAmortized.newCap m := by
    unfold GrowAmortized.newCap; rw [hc]; omega
  have hle : GrowAmortized.newCap m ≤ GrowAmortized.newCap m * e := Nat.le_mul_of_pos_right _ he0
  have hcap : capAt m'.dmem v = GrowAmortized.newCap m := by
    unfold capAt
    rw [← hv, hw, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  rw [hp, hos, hv, he, ← hcap] at hM
  rw [hp, hos, hv, he, ← hcap] at hF
  rw [hp, hos] at h3
  have hvN' := hvN
  unfold NoWrap at hvN'
  have hold : ∀ i < 24, ¬InRange (ptrAt m.dmem v) (capAt m.dmem v * e) (v + BitVec.ofNat 64 i) := by
    intro i hi
    by_cases h0 : capAt m.dmem v = 0
    · rw [h0, Nat.zero_mul]; exact not_in0
    · obtain ⟨-, -, -, o4, -, o6⟩ := hR.vec.own h0
      exact not_inRange_of_apart o6.symm hvN o4 hi
  have hlen : lenAt m'.dmem v = lenAt m.dmem v := by
    unfold lenAt
    rw [hF.word fun i hi hq => ?_]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hq
    have b0 := base_nw (self := ‹AllocModel›)
    rcases hq with hq | hq | hq | hq | hq
    · rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)] at hq; omega
    · exact hold _ (by omega) hq
    · exact hM.not_new (hvM _ (by omega)) (hold _ (by omega)) hq
    · exact not_inRange_of_apart hvG hvN b0 (by omega) hq
    · exact not_inRange_of_apart (hvW.mono (Nat.le_refl _) (by omega)) hvN (hpre.pre.wNw.mono (by omega)) (by omega)
        hq
  have hpos : 0 < capAt m'.dmem v * e := Nat.mul_pos (by omega) he0
  have hV : VecAt m'.dmem v e := by
    refine ⟨by rw [hlen, hcap]; have := hR.vec.le; omega, by rw [hcap]; omega, fun _ => ?_⟩
    refine ⟨hM.1, hM.2.2.2.2.2.2.2.2.1, hM.2.2.1, hM.2.1, hM.2.2.2.1, ?_⟩
    exact apart_of_out hM.2.1 hpos (by decide) fun i hi => hM.not_new (hvM i hi) (hold i hi)
  exact ⟨hR.grow he0 hV (by rw [hcap]; exact hlt) hM h3.2.1, hcap, hlen, by rw [hcap]; exact hlt, hM, hF, h3⟩

end

end X86.Pilot.RdStrKit
