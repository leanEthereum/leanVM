module

public import X86.Pilot.LayoutBuildFnWalks
public import X86.Pilot.ExecScalarsNpot
public import X86.Pilot.LayoutBuildDefs

/-!
# `cpu::layout::build`: `n_log`, `1 << n_log` and `held` as the binary computes them

From `nrows` at the frame's word 32 (`E.load 0 40 8`): `nlS` is `nLog nrows`, `p2S` its power, `hS` `held` (`hS_eval`
and the others), `held ≥ 1`; the `fold_*` lemmas turn a walk's literal terms back into these names.
-/

namespace X86.Pilot.LayoutBuild

open X86 X86.Sym X86.Pilot.LayoutBuildFnWalks
open X86.Pilot.ExecScalarsNpot (clz_le clz_log2)

@[expose] public section

theorem fold_mx : (Sym.ite (.not (.cmp .ult .W64 (.load 0 40 8) (.lit 513))) (.load 0 40 8) (.lit 512)) = mxS := rfl
theorem fold_lz : Sym.un .lzcnt .W64 (.bin .sub .W64 mxS (.lit 1)) = lzS := rfl
theorem fold_nl : Sym.bin .sub .W64 (.lit 64) lzS = nlS := rfl
theorem fold_p2 : Sym.bin .shl .W64 (.lit 1) nlS = p2S := rfl
theorem fold_w : Sym.bin .shr .W64 (.bin .add .W64 (.load 0 40 8) (.lit 511)) (.lit 9) = wS := rfl
theorem fold_h : Sym.bin .add .W64 wS (.ite (.cmp .ult .W64 wS (.bin .shr .W64 p2S (.lit 9))) (.lit 1) (.lit 0)) = hS :=
  rfl

theorem subFn {a b : Nat} (h : b ≤ a) (ha : a < 2 ^ 64) :
    BinOp.apply .sub .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a - b) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Width.bits, Nat.reducePow]
  omega

theorem addFn (a b : Nat) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a + b) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  exact (BitVec.ofNat_add a b).symm

theorem sh64 : ∀ n : Fin 64, shiftCount .W64 (BitVec.ofNat 64 n.val) = n.val := by decide +kernel

/-- `n_log`'s bounds: `9 ≤ n_log ≤ 57`, `1 << n_log ≥ max(n, 512)`. -/
theorem nLog_bounds {n : Nat} (h : max n 512 - 1 < 2 ^ 57) :
    9 ≤ nLog n ∧ nLog n ≤ 57 ∧ max n 512 ≤ 2 ^ nLog n := by
  have hx0 : max n 512 - 1 ≠ 0 := by omega
  have h1 := Nat.log2_self_le hx0
  have h2 := Nat.lt_log2_self (n := max n 512 - 1)
  have h8 : 8 ≤ (max n 512 - 1).log2 := (Nat.le_log2 hx0).mpr (by omega)
  have h57 : (max n 512 - 1).log2 < 57 := by
    refine Classical.byContradiction fun hc => ?_
    have : 2 ^ 57 ≤ 2 ^ (max n 512 - 1).log2 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  unfold nLog
  omega

section
variable [Labels] {E : Env} {n : Nat}

theorem mx_eval (hl : E.load 0 40 8 = BitVec.ofNat 64 n) (hn : n < 2 ^ 64) :
    mxS.eval E = BitVec.ofNat 64 (max n 512) := by
  simp only [mxS, Sym.eval, SBool.eval, CmpOp.apply, low_W64, hl]
  split
  · rename_i h
    simp only [BitVec.ult, Bool.not_eq_true', decide_eq_false_iff_not, BitVec.toNat_ofNat, Width.bits] at h
    congr 1
    omega
  · rename_i h
    simp only [BitVec.ult, Bool.not_eq_true', decide_eq_false_iff_not, BitVec.toNat_ofNat, Width.bits,
      Classical.not_not] at h
    congr 1
    omega

theorem lz_eval (hl : E.load 0 40 8 = BitVec.ofNat 64 n) (hn : max n 512 - 1 < 2 ^ 57) :
    lzS.eval E = BitVec.ofNat 64 (64 - nLog n) := by
  have hx := mx_eval hl (by omega)
  have hne : BitVec.ofNat 64 (max n 512 - 1) ≠ 0#64 := fun h0 => by
    have := congrArg BitVec.toNat h0
    simp only [BitVec.toNat_ofNat] at this
    omega
  have hl2 := clz_log2 hne
  have hlu : (BitVec.ofNat 64 (max n 512 - 1)).toNat = max n 512 - 1 := by simp only [BitVec.toNat_ofNat]; omega
  rw [hlu] at hl2
  have hle := clz_le (BitVec.ofNat 64 (max n 512 - 1))
  have hs : BinOp.apply .sub .W64 (BitVec.ofNat 64 (max n 512)) (BitVec.ofNat 64 1) =
      BitVec.ofNat 64 (max n 512 - 1) := subFn (by omega) (by omega)
  simp only [lzS, Sym.eval, hx, hs, UnOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, Width.bits, Nat.reducePow]
  unfold nLog
  omega

theorem nl_eval (hl : E.load 0 40 8 = BitVec.ofNat 64 n) (hn : max n 512 - 1 < 2 ^ 57) :
    nlS.eval E = BitVec.ofNat 64 (nLog n) := by
  have hb := nLog_bounds hn
  simp only [nlS, Sym.eval, lz_eval hl hn]
  exact subFn (by omega) (by omega) |>.trans (by congr 1; omega)

theorem p2_eval (hl : E.load 0 40 8 = BitVec.ofNat 64 n) (hn : max n 512 - 1 < 2 ^ 57) :
    p2S.eval E = BitVec.ofNat 64 (2 ^ nLog n) := by
  have hb := nLog_bounds hn
  have hs := sh64 ⟨nLog n, by omega⟩
  simp only at hs
  simp only [p2S, Sym.eval, nl_eval hl hn, BinOp.apply, low_W64, ext_W64, hs]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.one_mod_eq_one.mpr (by decide), Nat.one_mul]

theorem w_eval (hl : E.load 0 40 8 = BitVec.ofNat 64 n) (hn : n + 511 < 2 ^ 64) :
    wS.eval E = BitVec.ofNat 64 ((n + 511) / 512) := by
  have hs : shiftCount .W64 (BitVec.ofNat 64 9) = 9 := rfl
  simp only [wS, Sym.eval, hl, BinOp.apply, low_W64, ext_W64, hs]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.ushiftRight_eq, BitVec.toNat_ushiftRight, BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow, Width.bits, Nat.reducePow]
  omega

/-- **`held` as the binary computes it.** -/
theorem hS_eval (hl : E.load 0 40 8 = BitVec.ofNat 64 n) (hn : max n 512 - 1 < 2 ^ 57) :
    hS.eval E = BitVec.ofNat 64 (held n (nLog n)) := by
  have hb := nLog_bounds hn
  have hp : 2 ^ nLog n ≤ 2 ^ 57 := Nat.pow_le_pow_right (by decide) hb.2.1
  have hw := w_eval hl (by omega)
  have hs : shiftCount .W64 (BitVec.ofNat 64 9) = 9 := rfl
  have hq : BinOp.apply .shr .W64 (BitVec.ofNat 64 (2 ^ nLog n)) (BitVec.ofNat 64 9) =
      BitVec.ofNat 64 (2 ^ nLog n / 512) := by
    simp only [BinOp.apply, low_W64, ext_W64, hs]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.ushiftRight_eq, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
      Width.bits, Nat.reducePow]
    omega
  have m1 : (n + 511) / 512 % 2 ^ 64 = (n + 511) / 512 := Nat.mod_eq_of_lt (by omega)
  have m2 : 2 ^ nLog n / 512 % 2 ^ 64 = 2 ^ nLog n / 512 := Nat.mod_eq_of_lt (by omega)
  have hu : CmpOp.apply .ult .W64 (BitVec.ofNat 64 ((n + 511) / 512)) (BitVec.ofNat 64 (2 ^ nLog n / 512)) =
      decide ((n + 511) / 512 < 2 ^ nLog n / 512) := by
    simp only [CmpOp.apply, low_W64, BitVec.ult, BitVec.toNat_ofNat, m1, m2]
  simp only [hS, Sym.eval, SBool.eval, hw, p2_eval hl hn, hq, hu]
  unfold held
  by_cases hc : (n + 511) / 512 < 2 ^ nLog n / 512
  · simp only [hc, decide_true, ite_true]
    exact addFn _ _
  · simp only [hc, decide_false, Bool.false_eq_true, ite_false]
    exact (addFn _ _).trans (by congr 1)

end

/-- `held` is at least 1. -/
theorem held_pos {n : Nat} (hn : max n 512 - 1 < 2 ^ 57) : 1 ≤ held n (nLog n) := by
  have hb := nLog_bounds hn
  unfold held
  simp only
  split <;> omega

end

end X86.Pilot.LayoutBuild
