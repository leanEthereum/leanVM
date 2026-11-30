module

public import X86.Pilot.STETurnB6

/-!
# `Hints::extend`: room through writes into the window

`room_win`: room for the entries (`Room`) through writes into the window `X` that keep data memory and the registry.
-/

namespace X86.Pilot.STE

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ADCallees
  X86.Model X86.Pilot.STHPush X86.Pilot.STKAt

@[expose] public section

variable [AllocModel]

section
variable {y z : BitVec 64} {k : Nat} {d d1 d1' : DataMem} {X : BitVec 64 → Prop}

/-- **Room through writes into the window.** -/
theorem room_win (g : AG y z k d X) (hR : Room y k d d1 X) (hso : SameOutside d1 d1' X) (hk : Kept d1 d1') :
    Room y k d d1' X := by
  obtain ⟨rV, rL, rC, rE, rN, rLv, rSo, rKo⟩ := hR
  have yle := g.yv.le
  have oN := g.blkN
  -- what `X` misses: the header, the new block
  have yO : ∀ u < 24, ¬InRange (ptrAt d y) (blkAt d y 24) (y + BitVec.ofNat 64 u) := fun u hu hin => by
    have h0 : blkAt d y 24 ≠ 0 := by unfold InRange at hin; omega
    have hc : capAt d y ≠ 0 := fun h => h0 (by simp [blkAt, h])
    obtain ⟨-, -, -, o4, -, o6⟩ := g.yv.own hc
    simp only [blkAt, hc, ↓reduceIte] at hin
    exact not_both g.yN o4 o6.symm (inRange_self hu) hin
  have kh : ∀ u < 24, d1'.get? (y + BitVec.ofNat 64 u) = d1.get? (y + BitVec.ofNat 64 u) := fun u hu =>
    hso _ fun h => g.yX u hu h
  obtain ⟨cw, pw, lw⟩ := hdr_at (x := y) (x' := y) kh (Nat.le_refl _)
  have hcap : capAt d1' y = capAt d1 y := by unfold capAt; rw [cw]
  have nX : ∀ u < capAt d1 y * 24, ¬X (ptrAt d1 y + BitVec.ofNat 64 u) := fun u hu h => by
    have hd := g.Xd _ h
    by_cases ho : InRange (ptrAt d y) (blkAt d y 24) (ptrAt d1 y + BitVec.ofNat 64 u)
    · obtain ⟨v, hv, e⟩ := PushSiteKit.of_inRange ho
      rw [e] at h
      exact g.YX v (by simp only [blkR]; exact hv) h
    · rw [rN u hu ho] at hd
      exact absurd hd (by decide)
  have hl : ∀ a, live d1' a = live d1 a := fun a => by
    rw [live_congr fun i hi => hso _ fun h => g.XG _ h (inRange_self hi)]
  have hb : BK d1 d1' (blkR d1 y 24) := fun h0 => by
    have hc : capAt d1 y ≠ 0 := fun h => h0 (by simp [blkR, blkAt, h])
    rw [blk_of hc]
    exact ⟨fun u hu => hso _ (nX u hu), hl _⟩
  refine ⟨vec_keep rV (by decide) kh hb, by rw [lw, rL], by rw [hcap]; exact rC, fun u hu => ?_,
    by rw [hcap, pw]; exact rN, fun a ha hb' => by rw [hl]; exact rLv a ha (by rw [← hcap, ← pw]; exact hb'),
    fun q hq => ?_, fun q hq h => hk q (rKo q hq h)⟩
  · have hc : capAt d1 y ≠ 0 := by have := rV.le; rw [rL] at this; omega
    rw [pw, hso _ (nX u (by have := rV.le; rw [rL] at this; omega))]
    exact rE u hu
  · rw [hso q fun h => hq (.inr (.inr (.inr (.inr h)))), rSo q fun h => hq (by
      rcases h with h | h | h | h | h
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl (by rw [hcap, pw]; exact h)))
      · exact .inr (.inr (.inr (.inl h)))
      · exact .inr (.inr (.inr (.inr h))))]

end

end

end X86.Pilot.STE
