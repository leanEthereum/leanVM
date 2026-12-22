module

public import Common.Clmul.Square
public import Common.FieldLaws
public import ProverAsm.Bus.X64.LayoutTables.EMul.Arith

/-!
# `E::square`'s arithmetic

`square` spreads each limb into its carry-less square's two words and reduces: `c0²`, and by
`y^4 = y^2 + y` the limbs `c2²` and `c1² + c2²` (`limbs_sq`). In characteristic two the cross terms
of `x * x` cancel, so these are the limbs of `x * x`; `reduce (spread a) (spread (a >> 32))` is
`ksquare a`, `kmul a a` (`ksquare_eq_kmul`), the statement's product of the lane by itself
(`kmul_lane`). A spread word's top bit, odd, is clear (`spread_shr63`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.ESquare

open LeanVM.Parameters NativeRustcVm.Field

public section

/-- A spread word's top bit is clear. -/
theorem spread_shr63 (a : BitVec 64) : spread a >>> 63 = 0#64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_zero]
  by_cases h : i = 0
  · subst h
    rw [getLsbD_spread a (by decide)]
    rfl
  · exact BitVec.getLsbD_of_ge _ _ (by omega)

/-- The square of a lane by spreading. -/
theorem spread_lane (u : K) :
    reduce (spread u.lane.toBitVec) (spread (u.lane.toBitVec >>> 32)) = (u * u).lane.toBitVec := by
  rw [← ksquare, ksquare_eq_kmul, kmul_lane]

/-- **The limbs of `x * x`** from the spread limbs. -/
theorem limbs_sq (x : E) :
    reduce (spread x.c0.lane.toBitVec) (spread (x.c0.lane.toBitVec >>> 32)) = (x * x).c0.lane.toBitVec ∧
      reduce (spread x.c2.lane.toBitVec) (spread (x.c2.lane.toBitVec >>> 32)) = (x * x).c1.lane.toBitVec ∧
      reduce (spread x.c1.lane.toBitVec ^^^ spread x.c2.lane.toBitVec)
          (spread (x.c1.lane.toBitVec >>> 32) ^^^ spread (x.c2.lane.toBitVec >>> 32)) =
        (x * x).c2.lane.toBitVec := by
  have e0 : (x * x).c0 = x.c0 * x.c0 + (x.c1 * x.c2 + x.c2 * x.c1) := rfl
  have e1 : (x * x).c1 = x.c0 * x.c1 + x.c1 * x.c0 + (x.c1 * x.c2 + x.c2 * x.c1) + x.c2 * x.c2 := rfl
  have e2 : (x * x).c2 = x.c0 * x.c2 + x.c1 * x.c1 + x.c2 * x.c0 + x.c2 * x.c2 := rfl
  have h0 : (x * x).c0 = x.c0 * x.c0 := by
    rw [e0, mul_comm x.c2 x.c1, CharTwo.add_self_eq_zero, add_zero]
  have h1 : (x * x).c1 = x.c2 * x.c2 := by
    rw [e1, mul_comm x.c1 x.c0, mul_comm x.c2 x.c1, CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero,
      add_zero, zero_add]
  have h2 : (x * x).c2 = x.c1 * x.c1 + x.c2 * x.c2 := by
    rw [e2, mul_comm x.c2 x.c0, add_right_comm (x.c0 * x.c2), CharTwo.add_self_eq_zero, zero_add]
  refine ⟨by rw [h0, spread_lane], by rw [h1, spread_lane], ?_⟩
  rw [reduce_xor, spread_lane, spread_lane, h2, EMul.lane_add]

end

end ProverAsm.Bus.X64.LayoutTables.ESquare
