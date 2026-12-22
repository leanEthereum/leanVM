module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Sort4.StepB

/-!
# `sort4_stable`: what the edges' values are

The comparisons the code makes (`lessBit`) are the closure's `is_less` (`eval_lessBit`,
`isLessV_eq`); a size read at `sizes.ptr + 8 x` is `sizes[x]` (`load_size`); a bounds check that
fails is refuted by the word's bound (`panic_false`).
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets.Sort4

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir

@[expose] public section

/-- A bit as a word. -/
def bitv (c : Bool) : BitVec 64 := if c then 1#64 else 0#64

/-- `is_less(x, y)` on the words: `x < y` when the sizes `sx` (of `y`) and `sy` (of `x`) are equal,
else `sx < sy`. -/
def isLessV (sx sy x y : BitVec 64) : Bool :=
  if sx = sy then decide (x.toNat < y.toNat) else decide (sx.toNat < sy.toNat)

section
variable [Kraken.Labels]

theorem eval_bit32 (env : Env) (c : SBool) : (bit32 c).eval env = bitv (c.eval env) := by
  unfold bit32 bitv
  cases hc : SBool.eval env c <;> simp only [Sym.eval, hc, BinOp.apply, UnOp.apply, low, ext] <;> decide

theorem eval_lessBit (env : Env) (sx sy x y : Sym) :
    (lessBit sx sy x y).eval env = bitv (isLessV (sx.eval env) (sy.eval env) (x.eval env) (y.eval env)) := by
  unfold lessBit isLessV
  simp only [Sym.eval, SBool.eval, eval_bit32, CmpOp.apply, low]
  by_cases h : sx.eval env = sy.eval env <;> simp [h, BitVec.ult]

end

theorem bitv_lt (c : Bool) : (bitv c).toNat < 2 := by cases c <;> decide

/-- **The comparison is `is_less`.** -/
theorem isLessV_eq (sizes : List Nat) {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64)
    (hsx : sizes.getD x 0 < 2 ^ 64) (hsy : sizes.getD y 0 < 2 ^ 64) :
    isLessV (BitVec.ofNat 64 (sizes.getD y 0)) (BitVec.ofNat 64 (sizes.getD x 0)) (BitVec.ofNat 64 x)
      (BitVec.ofNat 64 y) = isLess sizes x y := by
  unfold isLessV isLess
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy, Nat.mod_eq_of_lt hsx,
    Nat.mod_eq_of_lt hsy]
  by_cases h : sizes.getD y 0 = sizes.getD x 0
  · have : BitVec.ofNat 64 (sizes.getD y 0) = BitVec.ofNat 64 (sizes.getD x 0) := by rw [h]
    simp only [this, ↓reduceIte, decide_eq_decide]
    omega
  · have : BitVec.ofNat 64 (sizes.getD y 0) ≠ BitVec.ofNat 64 (sizes.getD x 0) := fun he => h (by
      have := congrArg BitVec.toNat he
      rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsy, Nat.mod_eq_of_lt hsx] at this)
    simp only [this, ↓reduceIte, decide_eq_decide]
    omega

/-- **A failed bounds check is refuted** by the word's bound. -/
theorem panic_false [Kraken.Labels] {env : Env} {x : Sym} {n : Nat}
    (h : (SBool.not (.cmp .ult .W64 x (.var 2))).eval env = true) (hx : (x.eval env).toNat < n)
    (hn : (env.vars 2).toNat = n) : False := by
  simp only [SBool.eval, CmpOp.apply, low, Bool.not_eq_true'] at h
  simp only [Sym.eval, BitVec.ult, Width.bits, BitVec.setWidth_eq, decide_eq_false_iff_not] at h
  omega

/-- **A size**: `sizes[x]` at `sizes.ptr + 8 x`, read from a region placed there. -/
theorem load_size [Kraken.Labels] {env : Env} {r : Nat} {sp : BitVec 64} {sizes : List Nat} {x : Nat}
    (hr : env.regions[r]? = some (sp + BitVec.ofNat 64 x * BitVec.ofNat 64 8, 8))
    (hs : UsizesAt env.mem0 sp sizes) (hx : x < sizes.length) :
    env.load r 0 8 = BitVec.ofNat 64 (sizes.getD x 0) := by
  have hu := hs.2 x hx
  rw [List.getElem_eq_getD 0, off, ← ofNat_mul8, show sp + BitVec.ofNat 64 x * BitVec.ofNat 64 8 =
    sp + BitVec.ofNat 64 x * BitVec.ofNat 64 8 + BitVec.ofNat 64 0 by simp] at hu
  exact Coarsen.load_usize hr hu

/-- **A word of `v`**, `v[i]`, read from a region placed at it. -/
theorem load_elem [Kraken.Labels] {env : Env} {r : Nat} {v : BitVec 64} {xs : List Nat} {i : Nat}
    (hr : env.regions[r]? = some (v + BitVec.ofNat 64 (8 * i), 8))
    (hv : UsizesAt env.mem0 v xs) (hi : i < xs.length) :
    env.load r 0 8 = BitVec.ofNat 64 (xs.getD i 0) := by
  have hu := hv.2 i hi
  rw [List.getElem_eq_getD 0, off, show v + BitVec.ofNat 64 (8 * i) =
    v + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 0 by simp] at hu
  exact Coarsen.load_usize hr hu

/-! ## The indices the comparisons choose -/

theorem idx8 (c : Bool) :
    (BinOp.apply .mul .W64 (bitv c) (BitVec.ofNat 64 8)).toNat = 8 * (if c then 1 else 0) := by
  cases c <;> decide

theorem not_bitv (c : Bool) :
    UnOp.apply (.zext .W8) .W32 (BinOp.apply .merge .W8 (bitv c) (BinOp.apply .xor .W8 (bitv c)
      (BitVec.ofNat 64 1))) = bitv (!c) := by
  cases c <;> decide

theorem dIdx_bitv (c : Bool) :
    BinOp.apply .xor .W32 (UnOp.apply .trunc .W32 (bitv c)) (BitVec.ofNat 64 3) =
      BitVec.ofNat 64 (if c then 2 else 3) := by
  cases c <;> decide

theorem ofNat_idx8 (n : Nat) (h : n < 4) :
    (BinOp.apply .mul .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 8)).toNat = 8 * n := by
  interval_cases n <;> decide

theorem ptr_idx8 (v : BitVec 64) (n : Nat) (h : n < 4) :
    BinOp.apply .add .W64 v (BinOp.apply .mul .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 8)) =
      v + BitVec.ofNat 64 (8 * n) := by
  have : BinOp.apply .mul .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 8) = BitVec.ofNat 64 (8 * n) := by
    interval_cases n <;> decide
  rw [this]
  simp [BinOp.apply, low, ext]

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets.Sort4
