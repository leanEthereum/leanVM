module

public import X86.Pilot.ExecScalarsFinWalks
public import X86.Pilot.ExecScalarsLoop

/-!
# `cpu::execute::execute_scalars`: `used.next_power_of_two()` as the binary computes it

`npot_eval`: the walk's value (`npotS`: `x = used - 1` saturated, `1 << (-lzcnt(x) mod 64)`, zero when `x`'s top bit
is set) is `npow2 used` (`usize::next_power_of_two`) below `2^62`: `1` for `used ≤ 1`, else
`2^(log2(used - 1) + 1)`.
-/

namespace X86.Pilot.ExecScalarsNpot

open X86 X86.Sym X86.Pilot.ExecScalarsFin X86.Pilot.ExecScalarsLoop

@[expose] public section

theorem clz_lt {x : BitVec 64} (hx : x ≠ 0#64) : x.clz.toNat < 64 := by
  have h := BitVec.clz_lt_iff_ne_zero.mpr hx
  rw [BitVec.lt_def] at h
  simpa using h

theorem clz_le (x : BitVec 64) : x.clz.toNat ≤ 64 := by
  have := BitVec.clz_le (x := x)
  rw [BitVec.le_def] at this
  simpa using this

/-- A nonzero word's bit length: `64 - clz`. -/
theorem clz_log2 {x : BitVec 64} (hx : x ≠ 0#64) : 64 - x.clz.toNat = x.toNat.log2 + 1 := by
  have h1 := BitVec.two_pow_sub_clz_le_toNat_of_ne_zero (by decide) hx
  have h2 := BitVec.toNat_lt_two_pow_sub_clz (x := x)
  have hc := clz_lt hx
  have hx0 : x.toNat ≠ 0 := fun h => hx (BitVec.eq_of_toNat_eq (by simpa using h))
  have hl : x.toNat.log2 = 63 - x.clz.toNat := by
    rw [Nat.log2_eq_iff hx0]
    refine ⟨by simpa using h1, ?_⟩
    rw [show 63 - x.clz.toNat + 1 = 64 - x.clz.toNat by omega]
    exact h2
  omega

/-- The shift a count `c ≤ 64` gives: `-c` in the low byte, masked. -/
theorem sh_tab : ∀ n : Fin 65, shiftCount .W64 (BinOp.apply .merge .W8 (BitVec.ofNat 64 n.val)
    (UnOp.apply .neg .W8 (BitVec.ofNat 64 n.val))) = (64 - n.val) % 64 := by decide +kernel

theorem x_eval [Labels] {E : Env} {u : Nat} (hu : u < 2 ^ 62) (hl : E.load 0 408 8 = BitVec.ofNat 64 u) :
    xS.eval E = BitVec.ofNat 64 (u - 1) := by
  simp only [xS, Sym.eval, SBool.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, hl]
  split
  · rename_i h
    simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat, Width.bits] at h
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat]
    omega
  · rename_i h
    simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat, Width.bits] at h
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Width.bits]
    omega

/-- **`next_power_of_two` as the binary computes it**, `used < 2^62`. -/
theorem npot_eval [Labels] {E : Env} {u : Nat} (hu : u < 2 ^ 62) (hl : E.load 0 408 8 = BitVec.ofNat 64 u) :
    npotS.eval E = BitVec.ofNat 64 (npow2 u) := by
  have hx := x_eval hu hl
  have hmsb : (low .W64 (BinOp.apply .and .W64 (BitVec.ofNat 64 (u - 1)) (BitVec.ofNat 64 (u - 1)))).msb = false := by
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.and_self, BitVec.msb_eq_decide, BitVec.toNat_ofNat, Width.bits]
    simp only [decide_eq_false_iff_not]
    omega
  have hc : UnOp.apply .lzcnt .W64 (BitVec.ofNat 64 (u - 1)) =
      BitVec.ofNat 64 (BitVec.ofNat 64 (u - 1)).clz.toNat := by
    simp only [UnOp.apply, low_W64, ext_W64, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hle := clz_le (BitVec.ofNat 64 (u - 1))
  have ht : shiftCount .W64 (BinOp.apply .merge .W8 (BitVec.ofNat 64 (BitVec.ofNat 64 (u - 1)).clz.toNat)
      (UnOp.apply .neg .W8 (BitVec.ofNat 64 (BitVec.ofNat 64 (u - 1)).clz.toNat))) =
      (64 - (BitVec.ofNat 64 (u - 1)).clz.toNat) % 64 := sh_tab ⟨_, Nat.lt_succ_of_le hle⟩
  have hsh : ∀ x y : BitVec 64, BinOp.apply .shl .W64 x y = x <<< shiftCount .W64 y := fun x y => by
    simp only [BinOp.apply, low_W64, ext_W64]
  simp only [npotS, Sym.eval, SBool.eval, hx, hmsb, Bool.false_eq_true, ↓reduceIte]
  rw [hc, hsh, ht]
  by_cases h : u ≤ 1
  · have h0 : BitVec.ofNat 64 (u - 1) = 0#64 := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega
    have hz : (BitVec.ofNat 64 (u - 1)).clz.toNat = 64 := by rw [h0]; decide
    rw [hz, show npow2 u = 1 by simp only [npow2, h, ↓reduceIte]]
    decide
  · have hne : BitVec.ofNat 64 (u - 1) ≠ 0#64 := fun h0 => by
      have := congrArg BitVec.toNat h0
      simp only [BitVec.toNat_ofNat] at this
      omega
    have hl2 := clz_log2 hne
    have hlu : (BitVec.ofNat 64 (u - 1)).toNat = u - 1 := by simp only [BitVec.toNat_ofNat]; omega
    rw [hlu] at hl2
    have hlog : (u - 1).log2 < 62 := by
      have := Nat.log2_self_le (n := u - 1) (by omega)
      refine Classical.byContradiction fun hc => ?_
      have : 2 ^ 62 ≤ 2 ^ (u - 1).log2 := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    rw [show (64 - (BitVec.ofNat 64 (u - 1)).clz.toNat) % 64 = (u - 1).log2 + 1 by omega,
      show npow2 u = 2 ^ ((u - 1).log2 + 1) by simp only [npow2, h, ↓reduceIte]]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    rw [Nat.one_mod_eq_one.mpr (by decide), Nat.one_mul]

end

end X86.Pilot.ExecScalarsNpot
