module

public import ProverAsm.Bus.X64.BalanceCallees.TasksNext.Walks
public import ProverAsm.Bus.X64.BalanceCallees.TasksNext.Arith
public import ProverAsm.Bus.X64.BalanceCallees.TasksNext.Model

/-!
# `FlatMap<…build_leaves…>::next`: a new group's rows and steps

The values the walks after the `div` compute (`Walks.lean`'s `pS`, `rowsS`, `rows1S`, `stepsS`; `steps16S` for a group
of more than 16384 blocks) in an environment where the shape's `κ` word loads `κ` and the low word of ghost 32 is the
quotient `32768 / n`: the model's `taskRows n κ`, less one, and its step count `stepsOf`.
-/

namespace ProverAsm.Bus.X64.BalanceCallees.TasksNext

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Model.Bus.Leaves

@[expose] public section

theorem setWidth_replaceLow16 (v : BitVec 64) (y : BitVec 16) : BitVec.setWidth 16 (v.replaceLow y) = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.replaceLow, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
  have h := BitVec.getLsbD_append (x := v.drop 16) (y := y) (i := i)
  simp only [hi, ite_true] at h
  rw [BitVec.getLsbD_eq_getElem hi, BitVec.getLsbD_eq_getElem (by omega)] at h
  simp [hi, show i < 64 by omega]
  exact h

/-- The low word of a register whose low word is `y`. -/
theorem low_replaceLow16 (v : BitVec 64) (y : BitVec 16) : low .W16 (v.replaceLow y) = y :=
  setWidth_replaceLow16 v y

/-- `movzwl`: the low word, zero-extended. -/
theorem zext16_apply (v : BitVec 64) {q : Nat} (hq : q < 2 ^ 16) :
    UnOp.apply (.zext .W16) .W32 (v.replaceLow (BitVec.ofNat 16 q)) = BitVec.ofNat 64 q := by
  simp only [UnOp.apply, low_replaceLow16]
  apply BitVec.eq_of_toNat_eq
  simp only [ext, BitVec.toNat_setWidth, BitVec.zeroExtend, BitVec.toNat_ofNat, Width.bits]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]

section
variable [Kraken.Labels] {env : Env} {κ : Nat}

theorem kS_eval (he : env.load 4 0 8 = BitVec.ofNat 64 κ) (hκ : κ < 64) : kS.eval env = BitVec.ofNat 64 κ := by
  show BinOp.apply .and .W32 (env.load 4 0 8) (BitVec.ofNat 64 63) = _
  rw [he, and63 hκ]

theorem hS_eval (he : env.load 4 0 8 = BitVec.ofNat 64 κ) (hκ : κ < 64) :
    hS.eval env = BitVec.ofNat 64 (2 ^ κ) := by
  show BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (kS.eval env) = _
  rw [kS_eval he hκ, shl_one hκ]

/-- `κ < 4`, the clamp's panic. -/
theorem small_eval (he : env.load 4 0 8 = BitVec.ofNat 64 κ) (hκ : κ < 64) :
    (SBool.cmp .ult .W64 kS (.lit 4)).eval env = decide (κ < 4) := by
  show CmpOp.apply .ult .W64 (kS.eval env) (BitVec.ofNat 64 4) = _
  rw [kS_eval he hκ, ult_apply (by omega) (by decide)]

/-- The steps of sixteen rows. -/
theorem steps16_eval (he : env.load 4 0 8 = BitVec.ofNat 64 κ) (hκ : κ < 64) (h4 : 4 ≤ κ) :
    steps16S.eval env = BitVec.ofNat 64 (2 ^ (κ - 4)) := by
  show BinOp.apply .add .W64 (BinOp.apply .shr .W64 (hS.eval env) (BitVec.ofNat 64 4))
    (if CmpOp.apply .bit .W64 (BitVec.ofNat 64 15) (kS.eval env) then BitVec.ofNat 64 1 else BitVec.ofNat 64 0) = _
  rw [hS_eval he hκ, kS_eval he hκ, shr_pow hκ h4, show (15 : Nat) = 2 ^ 4 - 1 from rfl, bit_pred hκ h4]
  simp only [Bool.false_eq_true, ite_false]
  rw [add_apply, Nat.add_zero]

/-- The power of two of the quotient `q`, the low word of ghost 32. -/
theorem pS_eval {x : BitVec 64} {q : Nat} (h32 : env.vars 32 = x.replaceLow (BitVec.ofNat 16 q)) (h2 : 2 ≤ q)
    (hq : q < 2 ^ 16) : pS.eval env = BitVec.ofNat 64 q.nextPowerOfTwo := by
  show BinOp.apply .add .W64 (BinOp.apply .shr .W64 (BitVec.ofNat 64 ones) (UnOp.apply .clz .W64
    (BinOp.apply .sub .W64 (UnOp.apply (.zext .W16) .W32 (env.vars 32)) (BitVec.ofNat 64 1)))) (BitVec.ofNat 64 1) = _
  rw [h32, zext16_apply x hq, sub_apply (by omega) (by omega)]
  exact npot_bv h2 (by omega)

/-- **A new group's rows**: `taskRows n κ`, and their count less one. -/
theorem rows_eval {x : BitVec 64} {n : Nat} (he : env.load 4 0 8 = BitVec.ofNat 64 κ) (hκ : κ < 64) (h4 : 4 ≤ κ)
    (h32 : env.vars 32 = x.replaceLow (BitVec.ofNat 16 (32768 / n))) (hn : 1 ≤ n) (hn' : n ≤ 16384) :
    rowsS.eval env = BitVec.ofNat 64 (taskRows n κ) ∧ rows1S.eval env = BitVec.ofNat 64 (taskRows n κ - 1) := by
  have h2 : 2 ≤ 32768 / n := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hq : 32768 / n < 2 ^ 16 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by decide)
  obtain ⟨hp1, hp2⟩ := npot_lt h2
  have hp := pS_eval h32 h2 hq
  have hh := hS_eval he hκ
  have h16 : 16 ≤ 2 ^ κ := by have := Nat.pow_le_pow_right (n := 2) (by decide) h4; simpa using this
  have hk64 : 2 ^ κ < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hκ
  have hr : taskRows n κ = min (max (32768 / n).nextPowerOfTwo 16) (2 ^ κ) := taskRows_div
  generalize (32768 / n).nextPowerOfTwo = p at hp hp1 hp2 hr
  have c16 : CmpOp.apply .ult .W64 (BitVec.ofNat 64 p) (BitVec.ofNat 64 16) = decide (p < 16) :=
    ult_apply (by omega) (by decide)
  have ck : CmpOp.apply .ult .W64 (BitVec.ofNat 64 p) (BitVec.ofNat 64 (2 ^ κ)) = decide (p < 2 ^ κ) :=
    ult_apply (by omega) hk64
  simp only [rowsS, rows1S, minS, Sym.eval, SBool.eval, hp, hh, c16, ck, hr]
  by_cases h1 : p < 16
  · simp only [h1, decide_true, Bool.not_true, Bool.false_eq_true, ite_false]
    rw [add_ones_apply (by decide) (by decide)]
    exact ⟨congrArg _ (by omega), congrArg _ (by omega)⟩
  · by_cases h2 : p < 2 ^ κ
    · simp only [h1, h2, decide_false, decide_true, Bool.not_false, ite_true]
      rw [add_ones_apply (by omega) (by omega)]
      exact ⟨congrArg _ (by omega), congrArg _ (by omega)⟩
    · simp only [h1, h2, decide_false, Bool.not_false, ite_true, Bool.false_eq_true, ite_false]
      rw [add_ones_apply hk64 (Nat.one_le_two_pow)]
      exact ⟨congrArg _ (by omega), congrArg _ (by omega)⟩

/-- **A new group's steps**: `stepsOf κ (taskRows n κ)`, at least one. -/
theorem steps_eval {x : BitVec 64} {n : Nat} (he : env.load 4 0 8 = BitVec.ofNat 64 κ) (hκ : κ < 64) (h4 : 4 ≤ κ)
    (h32 : env.vars 32 = x.replaceLow (BitVec.ofNat 16 (32768 / n))) (hn : 1 ≤ n) (hn' : n ≤ 16384) :
    stepsS.eval env = BitVec.ofNat 64 (stepsOf κ (taskRows n κ)) ∧ 1 ≤ stepsOf κ (taskRows n κ) := by
  obtain ⟨hr, hr1⟩ := rows_eval he hκ h4 h32 hn hn'
  obtain ⟨ρ, hρ, h4ρ, hρκ⟩ := taskRows_pow n κ h4
  have hs : stepsOf κ (taskRows n κ) = 2 ^ (κ - ρ) := by rw [hρ]; exact div_ceil_pow _ _ hρκ
  rw [hs]
  refine ⟨?_, Nat.one_le_two_pow⟩
  show BinOp.apply .add .W64 (BinOp.apply .shr .W64 (hS.eval env) (UnOp.apply .ctz .W64 (rowsS.eval env)))
    (if CmpOp.apply .bit .W64 (rows1S.eval env) (kS.eval env) then BitVec.ofNat 64 1 else BitVec.ofNat 64 0) = _
  rw [hr, hr1, hρ, hS_eval he hκ, kS_eval he hκ, ctz_pow (by omega), shr_pow hκ hρκ, bit_pred hκ hρκ]
  simp only [Bool.false_eq_true, ite_false]
  rw [add_apply, Nat.add_zero]

end

end

end ProverAsm.Bus.X64.BalanceCallees.TasksNext
