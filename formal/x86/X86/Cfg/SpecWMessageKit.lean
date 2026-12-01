module

public import X86.Pilot.MessageSpec
public import X86.Cfg.SpecWLeaf
public import X86.Cfg.SpecWMemset
public import X86.Cfg.SpecWBlock
public import X86.Cfg.SpecWPartial16
public import X86.Cfg.SpecWNC15Kit

/-!
# The pool task of `constraints::message_joined`, every step's writes confined: the window and the covers

`Wt m`, what `Post` frames: the outputs of the range and the stack below the return address. Each walk writes the
frame (`covF`), the pushes (`covSA`, `wE`) or output slot `i` (`covO`, `wO`); each walk's writes by a fresh decision
(`w*_w`, families over the sum `e < 3`). A callee's window is a part of the frame (`frL_T`).
-/

namespace X86.Pilot.MessageModel

open X86.Sym X86.Code.F.New_call_9c1f59df X86.Pilot.MessageWalks X86.Pilot.MessageSteps

@[expose] public section

theorem wE_w : allWithin (run code jumps [10] 0 SE) [(0, 0, 48)] = true := by decide +kernel
theorem wP_w : allWithin (run code jumps [22, 483] 10 SP) [(0, 0, 2144)] = true := by decide +kernel
theorem wH_w : allWithin (run code jumps [] 22 SH) [(0, 0, 2144)] = true := by decide +kernel
theorem wB_w : allWithin (run code jumps [52, 467] 34 SB) [(0, 0, 2144)] = true := by decide +kernel
theorem wT_w : allWithin (run code jumps [] 52 SF) [(0, 0, 2144)] = true := by decide +kernel
theorem wM_w : allWithin (run code jumps [90, 402] 59 SM) [(0, 0, 2144)] = true := by decide +kernel
theorem wN_w : allWithin (run code jumps [120] 90 SN) [(0, 0, 2144)] = true := by decide +kernel
theorem wQ_w : allWithin (run code jumps [147] 120 SQ) [(0, 0, 2144)] = true := by decide +kernel
theorem wR_w : allWithin (run code jumps [147] 134 SR) [(0, 0, 2144)] = true := by decide +kernel
theorem wD_w : allWithin (run code jumps [] 349 SF) [(0, 0, 2144)] = true := by decide +kernel
theorem wS_w : allWithin (run code jumps [52, 467] 402 SF) [(0, 0, 2144)] = true := by decide +kernel
theorem wO_w : allWithin (run code jumps [22, 483] 467 SO) [(0, 0, 2144), (1, 0, 48)] = true := by decide +kernel
theorem wX_w : allWithin (run code jumps [] 483 SX) [] = true := by decide +kernel
theorem wEh_w : ∀ e < 3, allWithin (run code jumps [176] 147 (SEh e)) [(0, 0, 2144)] = true := by decide +kernel
theorem wG_w : ∀ e < 3, allWithin (run code jumps [] 176 (SG e)) [(0, 0, 2144)] = true := by decide +kernel
theorem wA_w : ∀ e < 3, allWithin (run code jumps [176] 265 (SAp e)) [(0, 0, 2144)] = true := by decide +kernel
theorem wF_w : ∀ e < 3, allWithin (run code jumps [147, 90, 402] 366 (SFe e)) [(0, 0, 2144)] = true := by
  decide +kernel

/-- What every step may write: the outputs of the range, the stack below the return address (`Wr m (eOf m)`). -/
abbrev Wt (m : MachineData) : BitVec 64 → Prop :=
  fun p => InRange (outE m (sOf m)) (48 * (eOf m - sOf m)) p ∨ InRange (T m) 2224 p

section
variable [XHostV]

/-- The frame (region 0 of the walks). -/
theorem covF {m : MachineData} (hpre : Pre m) :
    ∀ q : BitVec 64, (G m).toNat + 0 ≤ q.toNat → q.toNat < (G m).toNat + 2144 → Wt m q := by
  obtain ⟨-, g1, g2, g3, g4, g5⟩ := gp hpre
  exact fun q h1 h2 => .inr (inRange_of_nat (by omega) (by omega) (by omega))

/-- The pushes. -/
theorem covSA {m : MachineData} (hpre : Pre m) :
    ∀ q : BitVec 64, (SA m).toNat + 0 ≤ q.toNat → q.toNat < (SA m).toNat + 48 → Wt m q := by
  obtain ⟨-, g1, g2, g3, g4, g5⟩ := gp hpre
  exact fun q h1 h2 => .inr (inRange_of_nat (by omega) (by omega) (by omega))

/-- Output slot `i` of the range. -/
theorem covO {m : MachineData} (hpre : Pre m) {i : Nat} (hs : sOf m ≤ i) (hi : i < eOf m) :
    ∀ q : BitVec 64, (outE m i).toNat + 0 ≤ q.toNat → q.toNat < (outE m i).toNat + 48 → Wt m q := by
  have o0 := hpre.oNw
  unfold NoWrap at o0
  have e := out_nat hpre hs hi (o := 0) (by decide)
  rw [BitVec.add_zero] at e
  have hie : 48 * (i - sOf m) + 48 ≤ 48 * (eOf m - sOf m) := by omega
  exact fun q h1 h2 => .inl (inRange_of_nat o0 (by omega) (by omega))

/-- A callee's window, a part of the frame. -/
theorem frW {m : MachineData} (hpre : Pre m) {lim : List (Nat × Nat)} (hin : inFr lim = true) {p : BitVec 64}
    (h : FrL m lim p) : Wt m p :=
  .inr (frL_T hpre hin h)

end

end

end X86.Pilot.MessageModel
