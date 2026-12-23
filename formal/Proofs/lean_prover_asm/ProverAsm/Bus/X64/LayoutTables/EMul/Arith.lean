module

public import Common.Clmul

/-!
# `<E as Mul>::mul`'s arithmetic

Karatsuba in `E`: with `p0`, `p1`, `p2` the limbs' carry-less products `a_i·b_i` and `e1`, `e2`, `e3`
those of the sums `(a0+a1)(b0+b1)`, `(a0+a2)(b0+b2)`, `(a1+a2)(b1+b2)` (ghosts 24 to 35, `ProdOk`),
the reductions the code stores are the limbs of `x * y` (`limbs_mul`): `reduce` is linear and a
sum's product less the two limbs' products is the cross terms (`kmul_sum`), `kmul` the statement's
product of the lanes (`kmul_lane`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.EMul

open LeanVM.Parameters NativeRustcVm.Field

@[expose] public section

/-- Product `j`'s left operand over the ghosts of `x`'s limbs (18 to 20), the sums in the code's
order. -/
def opA (g : Nat → BitVec 64) : Nat → BitVec 64
  | 0 => g 18
  | 1 => g 19
  | 2 => g 20
  | 3 => g 19 ^^^ g 18
  | 4 => g 18 ^^^ g 20
  | _ => g 20 ^^^ g 19

/-- Product `j`'s right operand over the ghosts of `y`'s limbs (21 to 23). -/
def opB (g : Nat → BitVec 64) : Nat → BitVec 64
  | 0 => g 21
  | 1 => g 22
  | 2 => g 23
  | 3 => g 22 ^^^ g 21
  | 4 => g 21 ^^^ g 23
  | _ => g 23 ^^^ g 22

/-- Product `j`'s words in ghosts `24 + 2j` (low) and `25 + 2j` (high). -/
def ProdOk (g : Nat → BitVec 64) (j : Nat) : Prop :=
  g (24 + 2 * j) = (clmul (opA g j) (opB g j)).1 ∧ g (25 + 2 * j) = (clmul (opA g j) (opB g j)).2

/-- The limbs of `x` and `y` in ghosts 18 to 23. -/
def Limbs (x y : E) (g : Nat → BitVec 64) : Prop :=
  g 18 = x.c0.lane.toBitVec ∧ g 19 = x.c1.lane.toBitVec ∧ g 20 = x.c2.lane.toBitVec ∧
    g 21 = y.c0.lane.toBitVec ∧ g 22 = y.c1.lane.toBitVec ∧ g 23 = y.c2.lane.toBitVec

/-- The high word of a carry-less product of words has its top bit clear. -/
theorem clmul_high63 (a b : BitVec 64) : (clmul a b).2 >>> 63 = 0#64 := by
  change ((clmulLow a.reverse b.reverse).reverse >>> 1) >>> 63 = 0
  rw [← BitVec.shiftRight_add, BitVec.ushiftRight_eq_zero (by decide : 64 ≤ 1 + 63)]
  rfl

/-- **A sum's product**: the products of the parts and the cross terms. -/
theorem kmul_sum (a c b d : BitVec 64) :
    kmul (a ^^^ c) (b ^^^ d) = kmul a b ^^^ kmul c d ^^^ (kmul a d ^^^ kmul c b) := by
  calc kmul (a ^^^ c) (b ^^^ d)
      = kmul (a ^^^ c) (b ^^^ d) ^^^ ((kmul a b ^^^ kmul c d) ^^^ (kmul a b ^^^ kmul c d)) := by
        rw [BitVec.xor_self, BitVec.xor_zero]
    _ = (kmul (a ^^^ c) (b ^^^ d) ^^^ kmul a b ^^^ kmul c d) ^^^ (kmul a b ^^^ kmul c d) := by ac_rfl
    _ = _ := by rw [kmul_cross]; ac_rfl

/-- `K`'s sum is the lanes' `xor`. -/
theorem lane_add (u v : K) : (u + v).lane.toBitVec = u.lane.toBitVec ^^^ v.lane.toBitVec :=
  UInt64.toBitVec_xor u.lane v.lane

private theorem xor_cancel (a b : BitVec 64) : a ^^^ (a ^^^ b) = b := by
  rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

private theorem xor_left_comm (a b c : BitVec 64) : a ^^^ (b ^^^ c) = b ^^^ (a ^^^ c) := by ac_rfl

/-- **The limbs of `x * y`** from the six products. -/
theorem limbs_mul {x y : E} {g : Nat → BitVec 64} (hl : Limbs x y g) (hp : ∀ j < 6, ProdOk g j) :
    reduce (g 24 ^^^ g 26 ^^^ g 28 ^^^ g 34) (g 25 ^^^ g 27 ^^^ g 29 ^^^ g 35) =
        (x * y).c0.lane.toBitVec ∧
      reduce (g 24 ^^^ g 30 ^^^ g 34) (g 25 ^^^ g 31 ^^^ g 35) = (x * y).c1.lane.toBitVec ∧
      reduce (g 24 ^^^ g 26 ^^^ g 32) (g 25 ^^^ g 27 ^^^ g 33) = (x * y).c2.lane.toBitVec := by
  obtain ⟨h0l, h0h⟩ := hp 0 (by decide)
  obtain ⟨h1l, h1h⟩ := hp 1 (by decide)
  obtain ⟨h2l, h2h⟩ := hp 2 (by decide)
  obtain ⟨h3l, h3h⟩ := hp 3 (by decide)
  obtain ⟨h4l, h4h⟩ := hp 4 (by decide)
  obtain ⟨h5l, h5h⟩ := hp 5 (by decide)
  simp only [opA, opB, Nat.reduceMul, Nat.reduceAdd] at h0l h0h h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h
  obtain ⟨ha0, ha1, ha2, hb0, hb1, hb2⟩ := hl
  rw [h0l, h0h, h1l, h1h, h2l, h2h, h3l, h3h, h4l, h4h, h5l, h5h]
  simp only [reduce_xor, reduce_clmul, kmul_sum]
  rw [ha0, ha1, ha2, hb0, hb1, hb2]
  have e0 : (x * y).c0 = x.c0 * y.c0 + (x.c1 * y.c2 + x.c2 * y.c1) := rfl
  have e1 : (x * y).c1 = x.c0 * y.c1 + x.c1 * y.c0 + (x.c1 * y.c2 + x.c2 * y.c1) + x.c2 * y.c2 := rfl
  have e2 : (x * y).c2 = x.c0 * y.c2 + x.c1 * y.c1 + x.c2 * y.c0 + x.c2 * y.c2 := rfl
  simp only [e0, e1, e2, lane_add, ← kmul_lane]
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [BitVec.xor_assoc, BitVec.xor_comm, xor_left_comm, xor_cancel, BitVec.xor_self,
      BitVec.zero_xor]

end

end ProverAsm.Bus.X64.LayoutTables.EMul
