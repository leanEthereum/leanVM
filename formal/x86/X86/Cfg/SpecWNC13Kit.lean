module

public import X86.Pilot.NC13BodyAll
public import X86.Cfg.SpecWGkrMsgKit
public import X86.Cfg.SpecWHashManyKit
public import X86.Cfg.SpecWGkrKnown
public import X86.Cfg.SpecWBlock

/-!
# `gkr::Layer::pass`' pool task, every step's writes confined: the window

`Wt m` is `Wr m` written out: the blocks' outputs, their groups, the stack (the return address included; `Post`
frames `WrP`, without it). The frame (`covG`), the pushes (`covSA`), a group (`covGrp`), a range of the stack as
numbers (`zW`, `gW`).
-/

namespace X86.Pilot.NC13Walks

open X86.Sym X86.Code.F.New_call_48a0ed0b

@[expose] public section

theorem wE_cw : allWithin (run code jumps cuts 0 SE) [(0, 0, 48)] = true := by decide +kernel
theorem wP_cw : allWithin (run code jumps cuts 10 SP) [(0, 0, 2368)] = true := by decide +kernel
theorem wI_cw : allWithin (run code jumps cuts 22 SI) [(0, 0, 2368)] = true := by decide +kernel
theorem wB_cw : allWithin (run code jumps cuts 38 SB) [(0, 0, 2368)] = true := by decide +kernel
theorem wK_cw : allWithin (run code jumps cuts 58 SK) [(0, 0, 2368)] = true := by decide +kernel
theorem wT0_cw : allWithin (run code jumps cuts 109 ST0) [(0, 0, 2368)] = true := by decide +kernel
theorem wT1_cw : allWithin (run code jumps cuts 109 ST1) [(0, 0, 2368)] = true := by decide +kernel
theorem wT2_cw : allWithin (run code jumps cuts 109 ST2) [(0, 0, 2368)] = true := by decide +kernel
theorem wM_cw : allWithin (run code jumps cuts 122 SF) [(0, 0, 2368)] = true := by decide +kernel
theorem wN_cw : allWithin (run code jumps cuts 164 SF) [(0, 0, 2368)] = true := by decide +kernel
theorem wA_cw : allWithin (run code jumps cuts 250 SF) [(0, 0, 2368)] = true := by decide +kernel
theorem wR_cw : allWithin (run code jumps cuts 195 SR) [(0, 0, 2368)] = true := by decide +kernel
theorem wU_cw : allWithin (run code jumps cuts 217 SU) [(0, 0, 2368)] = true := by decide +kernel
theorem wL_cw : allWithin (run code jumps cuts 246 SL) [(0, 0, 2368)] = true := by decide +kernel
theorem wH0_cw : allWithin (run code jumps cuts 262 SH0) [(0, 0, 2368)] = true := by decide +kernel
theorem wH1_cw : allWithin (run code jumps cuts 262 SH1) [(0, 0, 2368)] = true := by decide +kernel
theorem wC0_cw : allWithin (run code jumps cuts 270 SC0) [(0, 0, 2368)] = true := by decide +kernel
theorem wC1_cw : allWithin (run code jumps cuts 270 SC1) [(0, 0, 2368)] = true := by decide +kernel
theorem wD_cw : allWithin (run code jumps cuts 286 SD) [(0, 0, 2368)] = true := by decide +kernel
theorem wJ0_cw : allWithin (run code jumps cuts 291 SJ0) [(0, 0, 2368)] = true := by decide +kernel
theorem wJ1_cw : allWithin (run code jumps cuts 291 SJ1) [(0, 0, 2368)] = true := by decide +kernel
theorem wZ0_cw : allWithin (run code jumps cuts 300 SZ0) [(0, 0, 2368)] = true := by decide +kernel
theorem wZ1_cw : allWithin (run code jumps cuts 300 SZ1) [(0, 0, 2368)] = true := by decide +kernel
theorem wZ2_cw : allWithin (run code jumps cuts 300 SZ2) [(0, 0, 2368)] = true := by decide +kernel
theorem wY_cw : allWithin (run code jumps cuts 383 SY) [(0, 0, 2368)] = true := by decide +kernel
theorem wW_cw : allWithin (run code jumps cuts 387 SY) [(0, 0, 2368)] = true := by decide +kernel
theorem wG_cw : allWithin (run code jumps cuts 133 SG) [(0, 0, 2368), (4, 0, 1024)] = true := by decide +kernel
theorem wQ_cw : allWithin (run code jumps cuts 153 SQ) [(0, 0, 2368), (5, 0, 1024)] = true := by decide +kernel
theorem wO_cw : allWithin (run code jumps cuts 220 SO) [(0, 0, 2368), (1, 0, 128)] = true := by decide +kernel
theorem wX_cw : allWithin (run code jumps cuts 391 SX) [] = true := by decide +kernel

end

end X86.Pilot.NC13Walks

namespace X86.Pilot.NC13Model

open X86.Sym X86.Pilot.NC13Inv

@[expose] public section

/-- What every step may write: the blocks' outputs, their groups, the stack (`Wr m`). -/
abbrev Wt (m : MachineData) : BitVec 64 → Prop := fun p =>
  InRange (outB m + BitVec.ofNat 64 (192 * sOf m)) (192 * (eOf m - sOf m)) p ∨
    (∃ b task t j, Grp m b task t j ∧ InRange (grA m t task j) 1024 p) ∨ InRange (Z m) 8200 p

theorem tOk_ww {S : SState} {t : Nat} (h : NC13BodyK.tOk S t = true) :
    writesWithin S [(0, 24, 32), (0, 64, 72), (0, 176, 184)] = true := by
  simp only [NC13BodyK.tOk, Bool.and_eq_true] at h
  exact h.1.2

variable [XHostV]

/-- A stack byte, as numbers. -/
theorem zW {m : MachineData} (hP : Pre m) {p : BitVec 64} (h1 : (Z m).toNat ≤ p.toNat)
    (h2 : p.toNat < (Z m).toNat + 8200) : Wt m p := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hP
  exact .inr (.inr (inRange_of_nat g5 h1 h2))

/-- The frame. -/
theorem covG {m : MachineData} (hP : Pre m) :
    ∀ q : BitVec 64, (G m).toNat + 0 ≤ q.toNat → q.toNat < (G m).toNat + 2368 → Wt m q := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hP
  exact fun q h1 h2 => zW hP (by omega) (by omega)

/-- The pushes. -/
theorem covSA {m : MachineData} (hP : Pre m) :
    ∀ q : BitVec 64, (SA m).toNat + 0 ≤ q.toNat → q.toNat < (SA m).toNat + 48 → Wt m q := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hP
  exact fun q h1 h2 => zW hP (by omega) (by omega)

/-- Frame bytes from `G - lo` to `G + hi`, as numbers. -/
theorem gW {m : MachineData} (hP : Pre m) {p : BitVec 64} {lo hi : Nat} (h1 : (G m).toNat ≤ p.toNat + lo)
    (h2 : p.toNat < (G m).toNat + hi) (hl : lo ≤ 5000) (hh : hi ≤ 2368) : Wt m p := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hP
  exact zW hP (by omega) (by omega)

/-- A callee's window: frame bytes `[o, o + n)`. -/
theorem gWin {m : MachineData} (hP : Pre m) {o n : Nat} (h : o + n ≤ 2368) :
    ∀ p, InRange (G m + BitVec.ofNat 64 o) n p → Wt m p := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hP
  intro p hp
  rcases Nat.eq_zero_or_pos n with rfl | h0
  · exact absurd hp (Nat.not_lt_zero _)
  rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at hp
  exact covG hP p (by omega) (by omega)

/-- A group. -/
theorem covGrp {m : MachineData} (hP : Pre m) {b task t j : Nat} (hg : Grp m b task t j) :
    ∀ q : BitVec 64, (grA m t task j).toNat + 0 ≤ q.toNat → q.toNat < (grA m t task j).toNat + 1024 → Wt m q := by
  have hn := hP.gNw b task t j hg
  unfold NoWrap at hn
  exact fun q h1 h2 => .inr (.inl ⟨b, task, t, j, hg, inRange_of_nat hn (by omega) h2⟩)

end

end X86.Pilot.NC13Model
