module

public import X86.Pilot.DRdLoop

/-!
# `round`'s loop: a turn's sums

`acc_turn`: when the loads of a turn's environment are pair `i`'s words (`u` at region 1, `m` at region 2) and the four
words hold the sums of pairs `0..i`, the walk's four words (`r15T`, `rbxT`, `r14T`, `r12T`) hold those of `0..i+1`.
-/

namespace X86.Pilot.DRd

open X86 X86.Sym X86.Model X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.DRdWalks
open X86.Pilot.DRdMul (mulR_mulF128 bl)

@[expose] public section

theorem pair_xor (a b c d : BitVec 64) : pair (a ^^^ b) (c ^^^ d) = pair a c ^^^ pair b d := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [pair, BitVec.getLsbD_append, BitVec.getLsbD_xor]
  split <;> rfl

theorem lo_xor (x y : V) : ADModel.lo (x ^^^ y) = ADModel.lo x ^^^ ADModel.lo y := BitVec.extractLsb'_xor
theorem hi_xor (x y : V) : ADModel.hi (x ^^^ y) = ADModel.hi x ^^^ ADModel.hi y := BitVec.extractLsb'_xor

section
variable [Labels] (E : Env)

theorem bl_lanes4 (a b : Sym) :
    bl E (.lanes4 a b (.lit 0) (.lit 0)) 0 = a.eval E ∧ bl E (.lanes4 a b (.lit 0) (.lit 0)) 1 = b.eval E := by
  simp only [bl, VSym.eval, Nat.mul_zero, Nat.mul_one]
  exact ⟨BitVec.extractLsb'_lanes4_0 _ _ _ _, BitVec.extractLsb'_lanes4_64 _ _ _ _⟩

theorem bl_xor (a b c d : Sym) :
    bl E (.bin .xor .W128 (.lanes4 a b (.lit 0) (.lit 0)) (.lanes4 c d (.lit 0) (.lit 0))) 0 =
        a.eval E ^^^ c.eval E ∧
      bl E (.bin .xor .W128 (.lanes4 a b (.lit 0) (.lit 0)) (.lanes4 c d (.lit 0) (.lit 0))) 1 =
        b.eval E ^^^ d.eval E := by
  simp only [bl, VSym.eval, VBin.apply, Nat.mul_zero, Nat.mul_one]
  constructor
  all_goals lane_simp

/-- **A turn's sums.** -/
theorem acc_turn (g : V) (hg : g = gS) (U M : List V) (i : Nat) {u0 u1 u2 u3 v0 v1 v2 v3 : BitVec 64}
    (hU0 : U.getD (2 * i) 0 = pair u1 u0) (hU1 : U.getD (2 * i + 1) 0 = pair u3 u2)
    (hM0 : M.getD (2 * i) 0 = pair v1 v0) (hM1 : M.getD (2 * i + 1) 0 = pair v3 v2)
    (l0 : E.load 1 0 8 = u0) (l1 : E.load 1 8 8 = u1) (l2 : E.load 1 16 8 = u2) (l3 : E.load 1 24 8 = u3)
    (k0 : E.load 2 0 8 = v0) (k1 : E.load 2 8 8 = v1) (k2 : E.load 2 16 8 = v2) (k3 : E.load 2 24 8 = v3)
    (h15 : E.regs .r15 = ADModel.lo (accM g U M i).1) (hbx : E.regs .rbx = ADModel.hi (accM g U M i).1)
    (h14 : E.regs .r14 = ADModel.lo (accM g U M i).2) (h12 : E.regs .r12 = ADModel.hi (accM g U M i).2) :
    r15T.eval E = ADModel.lo (accM g U M (i + 1)).1 ∧ rbxT.eval E = ADModel.hi (accM g U M (i + 1)).1 ∧
      r14T.eval E = ADModel.lo (accM g U M (i + 1)).2 ∧ r12T.eval E = ADModel.hi (accM g U M (i + 1)).2 := by
  subst hg
  obtain ⟨b0, b1⟩ := bl_lanes4 E (.load 2 16 8) (.load 2 24 8)
  obtain ⟨c0, c1⟩ := bl_xor E (.load 2 16 8) (.load 2 24 8) (.load 2 0 8) (.load 2 8 8)
  have e1 : ∀ k < 2, (R1.eval E).extractLsb' (64 * k) 64 =
      (mulF128 gS (pair u3 u2) (pair v3 v2)).extractLsb' (64 * k) 64 := by
    intro k hk
    rw [R1, mulR_mulF128 E _ _ _ _ (by rw [b1]) hk, b0, b1]
    simp only [Sym.eval, l2, l3, k2, k3]
  have e2 : ∀ k < 2, (R2.eval E).extractLsb' (64 * k) 64 =
      (mulF128 gS (pair u1 u0 ^^^ pair u3 u2) (pair v1 v0 ^^^ pair v3 v2)).extractLsb' (64 * k) 64 := by
    intro k hk
    rw [R2, mulR_mulF128 E _ _ _ _ (by rw [c1]; rfl) hk, c0, c1]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, l0, l1, l2, l3, k0, k1, k2, k3]
    rw [pair_xor, pair_xor, BitVec.xor_comm (pair u3 u2), BitVec.xor_comm (pair v3 v2)]
  rw [accM_succ, hU0, hU1, hM0, hM1]
  simp only [lo_xor, hi_xor]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [r15T, Sym.eval, BinOp.apply, low_W64, ext_W64, h15]
    rw [e1 0 (by decide)]; rfl
  · simp only [rbxT, Sym.eval, BinOp.apply, low_W64, ext_W64, hbx]
    rw [e1 1 (by decide)]; rfl
  · simp only [r14T, Sym.eval, BinOp.apply, low_W64, ext_W64, h14]
    rw [e2 0 (by decide)]; rfl
  · simp only [r12T, Sym.eval, BinOp.apply, low_W64, ext_W64, h12]
    rw [e2 1 (by decide)]; rfl

end

end

end X86.Pilot.DRd
