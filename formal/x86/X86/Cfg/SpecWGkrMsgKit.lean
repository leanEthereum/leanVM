module

public import X86.Pilot.GkrMsgSpec
public import X86.Cfg.SpecWSplitEqLanesKit

/-!
# `gkr::add_message`, every step's writes confined: the window and the walks' writes

`Wt m` is what `Post` frames: `acc`, the frame and the pushes. The entry writes the pushes (`covSA`), every step's walk
the frame (`covG`, from its leaf's `leafBase`), the exit `acc` (`covAcc`); `mul_unreduced`'s and `reduce`'s windows
are frame chunks (`gWin`).
-/

namespace X86.Pilot.GkrMsgWalks

open X86.Sym X86.Code.F.Gkr_add_message_d8ca4e3e X86.Pilot.GkrMsgVal

@[expose] public section

theorem wE_w : allWithin (run code jumps [10] 0 SE) [(0, 0, 48)] = true := by decide +kernel

end

end X86.Pilot.GkrMsgWalks

namespace X86.Pilot.GkrMsgWalks2

open X86.Sym X86.Code.F.Gkr_add_message_d8ca4e3e X86.Pilot.GkrMsgVal

@[expose] public section

theorem w424_w : allWithin (run code jumps [] 424 (SW (RP 22))) [(0, 0, 4800), (2, 0, 1024)] = true := by
  decide +kernel

end

end X86.Pilot.GkrMsgWalks2

namespace X86.Pilot.GkrMsgModel

open X86.Sym X86.Pilot.GkrMsgVal X86.Pilot.GkrMsgStep

@[expose] public section

/-- What every step may write: `acc`, the frame, the pushes. -/
abbrev Wt (m : MachineData) : BitVec 64 → Prop := fun p =>
  InRange (accP m) 1024 p ∨ (InRange (G m) 4800 p ∨ InRange (SA m) 48 p)

theorem leafBase_ww {S : SState} (h : leafBase S = true) : writesWithin S [(0, 24, 4800)] = true := by
  simp only [leafBase, Bool.and_eq_true] at h
  exact h.1.2

theorem mulOk_base {L : List Chunk} {S : SState} {oO rs os oR : Nat} {va vb : Val} {L' : List Chunk}
    {rg : List (Reg64 × Nat × Nat)} (h : mulOk L S oO rs os oR va vb L' rg = true) : leafBase S = true := by
  unfold mulOk at h
  cases hl : leafBase S
  · simp [hl] at h
  · rfl

theorem redOk_base {L : List Chunk} {S : SState} {oO oA : Nat} {va vb : Val} {L' : List Chunk}
    {rg : List (Reg64 × Nat × Nat)} (h : redOk L S oO oA va vb L' rg = true) : leafBase S = true := by
  unfold redOk at h
  cases hl : leafBase S
  · simp [hl] at h
  · rfl

variable [XHostV]

/-- The frame. -/
theorem covG {m : MachineData} (hpre : Pre m) :
    ∀ q : BitVec 64, (G m).toNat + 0 ≤ q.toNat → q.toNat < (G m).toNat + 4800 → Wt m q := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := gp hpre
  exact fun q h1 h2 => .inr (.inl (inRange_of_nat (by omega) (by omega) h2))

/-- The pushes. -/
theorem covSA {m : MachineData} (hpre : Pre m) :
    ∀ q : BitVec 64, (SA m).toNat + 0 ≤ q.toNat → q.toNat < (SA m).toNat + 48 → Wt m q := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := gp hpre
  exact fun q h1 h2 => .inr (.inr (inRange_of_nat (by omega) (by omega) h2))

/-- `acc`. -/
theorem covAcc {m : MachineData} (hpre : Pre m) :
    ∀ q : BitVec 64, (accP m).toNat + 0 ≤ q.toNat → q.toNat < (accP m).toNat + 1024 → Wt m q := by
  have a0 := hpre.aNw
  unfold NoWrap at a0
  exact fun q h1 h2 => .inl (inRange_of_nat a0 (by omega) h2)

/-- A callee's window: frame bytes `[o, o + n)`. -/
theorem gWin {m : MachineData} (hpre : Pre m) {o n : Nat} (h : o + n ≤ 4800) :
    ∀ p, InRange (G m + BitVec.ofNat 64 o) n p → Wt m p := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := gp hpre
  intro p hp
  rcases Nat.eq_zero_or_pos n with rfl | h0
  · exact absurd hp (Nat.not_lt_zero _)
  rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at hp
  exact covG hpre p (by omega) (by omega)

end

end X86.Pilot.GkrMsgModel
