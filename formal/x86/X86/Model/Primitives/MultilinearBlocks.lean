module

public import X86.Model.Primitives.Multilinear

/-!
# `eq_sums`' blocks are the model

The binary computes a column's sum as `fold_reduce` does: blocks `b < min(n_tasks, 128)` of the tasks
`[n_tasks b / blocks, n_tasks (b + 1) / blocks)`, each task the rows `[rows i, rows (i + 1))`, the block's sums
XORed (`Ins.slotV`), then the blocks' (`xv`). `slotV_blocks`: over `insOf` that is the model's XOR over the rows, so a
contract whose tasks give `Ins.slotV` over inputs that agree with `insOf` (`Agree.slotV_eq`) states
`Multilinear.eqSums`.
-/

namespace X86.Model.Primitives.Multilinear

open X86 X86.Model X86.Pilot.EqSums
open X86.Pilot.NC39Model (xv)

@[expose] public section

/-! ## XORs over ranges -/

theorem xv_add (f : Nat → V) (a : Nat) : ∀ c, xv (a + c) f = xv a f ^^^ xv c fun k => f (a + k)
  | 0 => by
    show xv a f = xv a f ^^^ 0
    exact BitVec.xor_zero.symm
  | c + 1 => by
    show xv (a + c) f ^^^ f (a + c) = xv a f ^^^ (xv c (fun k => f (a + k)) ^^^ f (a + c))
    rw [xv_add f a c, BitVec.xor_assoc]

/-- Blocks `[L b, L (b + 1))` of a monotone `L` from `0` cover `[0, L B)`. -/
theorem xv_blocks (f : Nat → V) (L : Nat → Nat) (hL : ∀ b, L b ≤ L (b + 1)) (h0 : L 0 = 0) :
    ∀ B, xv B (fun b => xv (L (b + 1) - L b) fun k => f (L b + k)) = xv (L B) f
  | 0 => by rw [h0]; rfl
  | B + 1 => by
    show xv B _ ^^^ _ = _
    rw [xv_blocks f L hL h0 B, ← xv_add, Nat.add_sub_cancel' (hL B)]

/-! ## The numbers -/

theorem nh_le {n : Nat} (hn : n ≤ 58) : nh n ≤ 48 := by unfold nh lb; omega

theorem rows_nt (n : Nat) : rowsN n * ntN n = 2 ^ nh n := by
  unfold ntN rowsN
  split
  · rw [Nat.div_self (Nat.two_pow_pos _), Nat.mul_one]
  · rw [Nat.div_one, Nat.one_mul]

theorem nt_pos (n : Nat) : 0 < ntN n := by
  have h := rows_nt n
  rcases Nat.eq_zero_or_pos (ntN n) with h0 | h0
  · rw [h0, Nat.mul_zero] at h
    exact absurd h (Nat.ne_of_lt (Nat.two_pow_pos _))
  · exact h0

theorem nt_le {n : Nat} (hn : n ≤ 58) : ntN n ≤ 2 ^ 48 :=
  Nat.le_trans (Nat.div_le_self _ _) (Nat.pow_le_pow_right (by decide) (nh_le hn))

theorem bk_pos (n : Nat) : 0 < bkN n := by
  unfold bkN
  have := nt_pos n
  omega

/-- `block`'s start. -/
def lB (n b : Nat) : Nat := ntN n * b / bkN n

theorem lB_mono (n b : Nat) : lB n b ≤ lB n (b + 1) :=
  Nat.div_le_div_right (Nat.mul_le_mul_left _ (Nat.le_succ b))

theorem lB_bk (n : Nat) : lB n (bkN n) = ntN n := Nat.mul_div_cancel _ (bk_pos n)

theorem lB_le {n b : Nat} (hb : b ≤ bkN n) : lB n b ≤ ntN n := by
  rw [← lB_bk n]
  exact Nat.div_le_div_right (Nat.mul_le_mul_left _ hb)

section
variable {z : List V} {cols : List (List (BitVec 64))}

theorem loB_eq (hn : z.length ≤ 58) {b : Nat} (hb : b ≤ bkN z.length) : (insOf z cols).loB b = lB z.length b := by
  have h1 := nt_le hn
  have h2 : bkN z.length ≤ 128 := Nat.min_le_right _ _
  have h3 : ntN z.length * b < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul h1 (Nat.le_trans hb h2)) (by decide)
  unfold Ins.loB lB
  simp only [insOf]
  rw [BitVec.toNat_udiv, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h1 (by decide)), Nat.mod_eq_of_lt (by omega : b < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : bkN z.length < 2 ^ 64), Nat.mod_eq_of_lt h3]

theorem hiB_eq (hn : z.length ≤ 58) {b : Nat} (hb : b < bkN z.length) :
    (insOf z cols).hiB b = lB z.length (b + 1) := by
  have e : (insOf z cols).hiB b = (insOf z cols).loB (b + 1) := by
    unfold Ins.hiB Ins.loB
    rw [BitVec.ofNat_add]
    rfl
  rw [e, loB_eq hn hb]

theorem mul_toNat {r i : Nat} (h : r * i < 2 ^ 64) (hr : r < 2 ^ 64) (hi : i < 2 ^ 64) :
    (BitVec.ofNat 64 r * BitVec.ofNat 64 i).toNat = r * i := by
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hi]
  exact Nat.mod_eq_of_lt h

theorem rows_le {n : Nat} (hn : n ≤ 58) {i : Nat} (hi : i ≤ ntN n) : rowsN n * i ≤ 2 ^ 48 :=
  Nat.le_trans (Nat.mul_le_mul_left _ hi)
    (Nat.le_trans (Nat.le_of_eq (rows_nt n)) (Nat.pow_le_pow_right (by decide) (nh_le hn)))

theorem h0_eq (hn : z.length ≤ 58) {i : Nat} (hi : i ≤ ntN z.length) :
    (insOf z cols).h0 i = rowsN z.length * i := by
  have h1 := rows_le hn hi
  have h2 := rows_le hn (i := 1) (nt_pos z.length)
  have h3 := nt_le hn
  unfold Ins.h0
  exact mul_toNat (by omega) (by omega) (by omega)

theorem h1_eq (hn : z.length ≤ 58) {i : Nat} (hi : i < ntN z.length) :
    (insOf z cols).h1 i = rowsN z.length * (i + 1) := by
  have h1 := rows_le hn (i := i + 1) hi
  have h2 := rows_le hn (i := 1) (nt_pos z.length)
  have h3 := nt_le hn
  have hm := mul_toNat (r := rowsN z.length) (i := i + 1) (by omega) (by omega) (by omega)
  have hP : 2 ^ nh z.length < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (nh_le hn)) (by decide)
  have hle : rowsN z.length * (i + 1) ≤ 2 ^ nh z.length := by
    rw [← rows_nt]
    exact Nat.mul_le_mul_left _ hi
  have e : (BitVec.ofNat 64 i + 1 : BitVec 64) = BitVec.ofNat 64 (i + 1) := by
    rw [BitVec.ofNat_add]
    rfl
  have hlt : ¬(insOf z cols).hiL < (insOf z cols).rows * (BitVec.ofNat 64 i + 1) := by
    show ¬BitVec.ofNat 64 (2 ^ nh z.length) < BitVec.ofNat 64 (rowsN z.length) * (BitVec.ofNat 64 i + 1)
    rw [e, BitVec.lt_def, hm, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hP]
    omega
  unfold Ins.h1
  rw [ite_eq_right hlt]
  show (BitVec.ofNat 64 (rowsN z.length) * (BitVec.ofNat 64 i + 1)).toNat = _
  rw [e, hm]

/-- **The blocks' XOR is the rows'**: `fold_reduce`'s blocks over `insOf` give the model's column sum. -/
theorem slotV_blocks (hn : z.length ≤ 58) (t : Nat) :
    xv (bkN z.length) (fun b => (insOf z cols).slotV b t) = xv (2 ^ nh z.length) fun h => (insOf z cols).term h t := by
  have hG : ∀ i < ntN z.length, (insOf z cols).hs i ((insOf z cols).h1 i) t =
      xv (rowsN z.length * (i + 1) - rowsN z.length * i) fun k => (insOf z cols).term (rowsN z.length * i + k) t :=
    fun i hi => by
      unfold Ins.hs
      rw [h1_eq hn hi, h0_eq hn (Nat.le_of_lt hi)]
  have hS : ∀ b < bkN z.length, (insOf z cols).slotV b t =
      xv (lB z.length (b + 1) - lB z.length b) fun k =>
        (insOf z cols).hs (lB z.length b + k) ((insOf z cols).h1 (lB z.length b + k)) t := fun b hb => by
    unfold Ins.slotV Ins.isv
    rw [hiB_eq hn hb, loB_eq hn (Nat.le_of_lt hb)]
  rw [xv_congr hS, xv_blocks (fun i => (insOf z cols).hs i ((insOf z cols).h1 i) t) (lB z.length)
    (lB_mono z.length) (by unfold lB; rw [Nat.mul_zero, Nat.zero_div]), lB_bk, xv_congr hG,
    xv_blocks (fun h => (insOf z cols).term h t) (fun i => rowsN z.length * i)
      (fun b => Nat.mul_le_mul_left _ (Nat.le_succ b)) (Nat.mul_zero _), rows_nt]

theorem eqSums_getD {t : Nat} (ht : t < cols.length) :
    (eqSums z cols).getD t 0 = xv (2 ^ nh z.length) fun h => (insOf z cols).term h t := by
  unfold eqSums
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range ht]
  rfl

/-- **Column `t`'s sum as the binary computes it is the model's.** -/
theorem blocks_eqSums (hn : z.length ≤ 58) {t : Nat} (ht : t < cols.length) :
    xv (bkN z.length) (fun b => (insOf z cols).slotV b t) = (eqSums z cols).getD t 0 := by
  rw [slotV_blocks hn, eqSums_getD ht]

end

end

end X86.Model.Primitives.Multilinear
