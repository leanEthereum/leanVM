module

public import ProverAsm.Bus.X64.BalanceCallees.FoldHalves.Walk
public import ProverAsm.Bus.X64.BalanceCallees.FoldHalves.Kit

/-!
# `from_iter<F192>`: the pairs' count

`n = (end - ptr) / 48` by a multiply-high and a shift (`nS_eval`), `24 n` (`n24S_eval`), and the test of an empty
iterator (`empty_test`).
-/

namespace ProverAsm.Bus.X64.BalanceCallees.FoldHalves

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Bus.X64.ProductsInto.Kernel (add64 shr64)

set_option Elab.async false

public section

/-! ## The pairs' count -/

theorem mulhi64 (x y : BitVec 64) :
    BinOp.apply .mulhi .W64 x y = BitVec.ofNat 64 (x.toNat * y.toNat / 2 ^ 64) := by
  simp [BinOp.apply, low, ext]
  simp only [BitVec.unsigned, Int.shiftRight_eq_div_pow]; norm_cast

/-- `mulhi(⌈2^69 / 48⌉, 48 q) >> 5 = q`. -/
theorem mulhi_div48 {q : Nat} (hq : 48 * q < 2 ^ 64) :
    12297829382473034411 * (24 * (2 * q)) / 2 ^ 64 / 2 ^ 5 = q := by
  rw [show 12297829382473034411 * (24 * (2 * q)) = 16 * q + 2 ^ 64 * (32 * q) by ring,
    Nat.add_mul_div_left _ _ (by decide),
    show 16 * q / 2 ^ 64 = 0 from Nat.div_eq_of_lt (by omega), Nat.zero_add]
  omega

section
variable [Kraken.Labels] {env : Env}

/-- The iterator's span `24 L`, as the code subtracts its words. -/
theorem span_eval {p L : Nat} (h0 : env.load 2 0 8 = BitVec.ofNat 64 p)
    (h8 : env.load 2 8 8 = BitVec.ofNat 64 (p + 24 * L)) :
    (Sym.bin .sub .W64 (.load 2 8 8) (.load 2 0 8)).eval env = BitVec.ofNat 64 (24 * L) := by
  simp only [Sym.eval, h0, h8]
  rw [show BinOp.apply .sub .W64 = fun x y : BitVec 64 => x - y from by
    funext x y; simp [BinOp.apply, low, ext]]
  rw [BitVec.ofNat_add, BitVec.add_comm]
  exact BitVec.add_sub_cancel _ _

/-- **The pairs' count** `L / 2`, as the code computes it. -/
theorem nS_eval {p L : Nat} (h0 : env.load 2 0 8 = BitVec.ofNat 64 p)
    (h8 : env.load 2 8 8 = BitVec.ofNat 64 (p + 24 * L)) (hL : L % 2 = 0) (hlt : 24 * L < 2 ^ 63) :
    nS.eval env = BitVec.ofNat 64 (L / 2) := by
  have hs := span_eval h0 h8
  obtain ⟨q, rfl⟩ : ∃ q, L = 2 * q := ⟨L / 2, by omega⟩
  have hm : (Sym.eval env (.bin .mulhi .W64 (.lit 12297829382473034411)
      (.bin .sub .W64 (.load 2 8 8) (.load 2 0 8)))).toNat = 12297829382473034411 * (24 * (2 * q)) / 2 ^ 64 := by
    show (BinOp.apply .mulhi .W64 (BitVec.ofNat 64 12297829382473034411)
      ((Sym.bin .sub .W64 (.load 2 8 8) (.load 2 0 8)).eval env)).toNat = _
    rw [mulhi64, hs, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show 12297829382473034411 < 2 ^ 64 by norm_num),
      Nat.mod_eq_of_lt (show 24 * (2 * q) < 2 ^ 64 by omega)]
    exact Nat.mod_eq_of_lt (by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 64)]
      exact Nat.mul_lt_mul_of_lt_of_le (by norm_num) (by omega) (by omega))
  apply BitVec.eq_of_toNat_eq
  rw [show nS.eval env = BinOp.apply .shr .W64 (Sym.eval env (.bin .mulhi .W64 (.lit 12297829382473034411)
      (.bin .sub .W64 (.load 2 8 8) (.load 2 0 8)))) (BitVec.ofNat 64 5) from rfl, shr64 _ (by decide),
    BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hm, mulhi_div48 (by omega), BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega)]
  omega

/-- `24 n`, as the code computes it. -/
theorem n24S_eval {n : Nat} (h : nS.eval env = BitVec.ofNat 64 n) :
    n24S.eval env = BitVec.ofNat 64 (24 * n) := by
  have hmul : ∀ x y : BitVec 64, BinOp.apply .mul .W64 x y = x * y := fun x y => by
    simp [BinOp.apply, low, ext]
  have e : n24S.eval env = BinOp.apply .add .W64 (BinOp.apply .mul .W64 (nS.eval env) (BitVec.ofNat 64 8))
      (BinOp.apply .mul .W64 (BinOp.apply .mul .W64 (nS.eval env) (BitVec.ofNat 64 8)) (BitVec.ofNat 64 2)) := rfl
  rw [e, h, hmul, hmul, add64, ← BitVec.ofNat_mul, ← BitVec.ofNat_mul, ← BitVec.ofNat_add]
  congr 1
  ring

/-- The test of an empty iterator. -/
theorem empty_test {p L : Nat} {b : Bool} (h0 : env.load 2 0 8 = BitVec.ofNat 64 p)
    (h8 : env.load 2 8 8 = BitVec.ofNat 64 (p + 24 * L)) (hlt : p + 24 * L < 2 ^ 64)
    (h : (SBool.cmp .eq .W64 (.load 2 8 8) (.load 2 0 8)).eval env = b) : b = true ↔ L = 0 := by
  have e : (SBool.cmp .eq .W64 (.load 2 8 8) (.load 2 0 8)).eval env =
      CmpOp.apply .eq .W64 (env.load 2 8 8) (env.load 2 0 8) := rfl
  rw [← h, e, ProverAsm.Bus.X64.LayoutTables.eq64, beq_iff_eq, h0, h8]
  have hp : p < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hlt
  constructor
  · intro he
    have h1 := congrArg BitVec.toNat he
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hp] at h1
    have h2 : 24 * L = 0 := Nat.add_left_cancel (h1.trans (Nat.add_zero p).symm)
    exact (Nat.mul_eq_zero.mp h2).resolve_left (by decide)
  · intro hL
    rw [hL, Nat.mul_zero, Nat.add_zero]

end

end

end ProverAsm.Bus.X64.BalanceCallees.FoldHalves
