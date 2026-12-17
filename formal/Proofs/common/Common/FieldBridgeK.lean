module

public import Spec.Field
public import Fast.FieldCopy
public import CompPoly.Fields.Binary.BF64
import Mathlib.Tactic.Ring

/-!
# `K` is CompPoly's `BF64`

`K.toBF` is a bijection onto CompPoly's `BF64` that carries every operation of `K` to
`BF64`'s (`K.toBF_mul`, `K.toBF_inv`). The product is the one law with content: `K.mul` reduces
`K.clmul`, which the statement's fast field reads as `clmulWide`, a loop over the bits of the first
factor on `BitVec 128` (`LeanVM.Fast.Field.wide_clmul`); `BF64.mul` reduces
`carryLessMul (w := 128)`, a fold over the same bits. `clmulWide_eq_foldlFrom` reads the loop as
the fold, and `K.reduce_eq` reads `K.reduce` on the words `(hi, lo)` as `BF64.reduce` on their
128-bit value. `Common.FieldLaws` builds `K`'s `Field` from these laws.
-/

namespace BF64

open BinaryField Polynomial LeanVM.Parameters LeanVM.Fast.Field

@[expose] public section

/-! ## The reduction -/

/-- Polynomials of bit vectors determine them. -/
theorem bitVec_toPoly_injective {w : ℕ} : Function.Injective (toPoly (w := w)) := by
  intro x y hxy
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  have := congrArg (fun p ↦ p.coeff k) hxy
  simp only [toPoly_coeff, hk, ↓reduceDIte] at this
  have hx : x.getLsb ⟨k, hk⟩ = x.getLsbD k := rfl
  have hy : y.getLsb ⟨k, hk⟩ = y.getLsbD k := rfl
  rw [hx, hy] at this
  cases hxk : x.getLsbD k <;> cases hyk : y.getLsbD k <;> simp_all

/-- A word, widened, is the pair `(0, b)`. -/
theorem wide_zero_left (b : UInt64) : wide 0 b = zeroExtendTo (w := 128) b.toBitVec := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [getLsbD_wide, zeroExtendTo, BitVec.getLsbD_setWidth]
  split_ifs with h1
  · simp [hk]
  · simp [BitVec.getLsbD_of_ge b.toBitVec k (by omega)]

/-- **The product by the reduction constant, as shifts.** -/
theorem carryLessMul_reductionConstant (h : UInt64) :
    carryLessMul (w := 128) h.toBitVec reductionConstant = wide (K.tailHigh h) (K.tailLow h) := by
  have hsplit : wide (K.tailHigh h) (K.tailLow h) =
      wide 0 h ^^^ wide (h >>> 63) (h <<< 1) ^^^ wide (h >>> 61) (h <<< 3) ^^^
        wide (h >>> 60) (h <<< 4) := by
    simp only [← wide_xor, K.tailHigh, K.tailLow, UInt64.zero_xor]
  rw [hsplit, wide_shiftLeft_zero h 63 1 (j := 1) rfl rfl (by omega) (by omega),
    wide_shiftLeft_zero h 61 3 (j := 3) rfl rfl (by omega) (by omega),
    wide_shiftLeft_zero h 60 4 (j := 4) rfl rfl (by omega) (by omega), wide_zero_left]
  apply bitVec_toPoly_injective
  have hlt : (zeroExtendTo (w := 128) h.toBitVec).toNat < 2 ^ 64 := by
    rw [toNat_zeroExtendTo _ (by omega)]; exact h.toBitVec.isLt
  simp only [toPoly_xor, toPoly_carryLessMul _ _ (show 64 + 64 ≤ 128 by omega),
    toPoly_reductionConstant, baseTail_eq,
    toPoly_shiftLeft_no_overflow _ hlt (show 64 + 1 ≤ 128 by omega),
    toPoly_shiftLeft_no_overflow _ hlt (show 64 + 3 ≤ 128 by omega),
    toPoly_shiftLeft_no_overflow _ hlt (show 64 + 4 ≤ 128 by omega),
    toPoly_zeroExtendTo _ (show 64 ≤ 128 by omega)]
  ring

/-- **`K.reduce` is `BF64.reduce`**, on the 128-bit value of the words `(hi, lo)`. -/
theorem reduce_wide (hi lo : UInt64) : (K.reduce hi lo).toBitVec = reduce (wide hi lo) := by
  have hhigh : ∀ hi lo : UInt64, highHalf (wide hi lo) = hi.toBitVec := fun hi lo ↦ by
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    simp [highHalf, getLsbD_wide, hk]
  have hlow : ∀ hi lo : UInt64, lowHalf (wide hi lo) = lo.toBitVec := fun hi lo ↦ by
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    simp [lowHalf, getLsbD_wide, hk]
  have hfold : ∀ hi lo : UInt64,
      foldStep (wide hi lo) = wide (K.tailHigh hi) (K.tailLow hi ^^^ lo) := fun hi lo ↦ by
    rw [foldStep, hhigh, hlow, carryLessMul_reductionConstant, ← wide_zero_left, ← wide_xor,
      UInt64.xor_zero]
  rw [reduce, hfold, hfold, hlow]
  simp only [K.reduce, UInt64.toBitVec_xor]
  ac_rfl

/-! ## The product -/

/-- `Fin.foldl n f x` from index `i` on (`foldl_eq_foldlFrom`): a loop with equations of its own,
since a module cannot unfold `Fin.foldl`'s loop step by step. -/
def foldlFrom {α : Type} (n : ℕ) (f : α → Fin n → α) (x : α) (i : ℕ) : α :=
  if h : i < n then foldlFrom n f (f x ⟨i, h⟩) (i + 1) else x
termination_by n - i

theorem foldlFrom_lt {α : Type} {n : ℕ} (f : α → Fin n → α) (x : α) {i : ℕ}
    (h : i < n) :
    foldlFrom n f x i = foldlFrom n f (f x ⟨i, h⟩) (i + 1) := by
  rw [foldlFrom, dite_eq_left h]

theorem foldlFrom_self {α : Type} {n : ℕ} (f : α → Fin n → α) (x : α) :
    foldlFrom n f x n = x := by
  rw [foldlFrom, dite_eq_right (Nat.lt_irrefl _)]

theorem foldlFrom_succ {α : Type} {n : ℕ} (f : α → Fin (n + 1) → α) (x : α) {i : ℕ}
    (h : i < n + 1) :
    foldlFrom (n + 1) f x i = foldlFrom n (fun x j ↦ f x j.succ) (f x ⟨i, h⟩) i := by
  if h' : i < n then
    rw [foldlFrom_lt _ _ h, foldlFrom_lt _ _ h', foldlFrom_succ _ _ (Nat.succ_lt_succ h')]
    rfl
  else
    cases Nat.le_antisymm (Nat.le_of_lt_succ h) (Nat.not_lt.1 h')
    rw [foldlFrom_lt, foldlFrom_self, foldlFrom_self]
termination_by n - i

/-- `Fin.foldl` is the loop from `0`. -/
theorem foldl_eq_foldlFrom {α : Type} (n : ℕ) (f : α → Fin n → α) (x : α) :
    Fin.foldl n f x = foldlFrom n f x 0 := by
  induction n generalizing x with
  | zero => rw [Fin.foldl_zero, foldlFrom_self]
  | succ n ih => rw [Fin.foldl_succ, ih, foldlFrom_succ _ _ (Nat.zero_lt_succ n)]; rfl

/-- Step `j` of the fold `carryLessMul (w := 128) a b`: add `b·x^j` if bit `j` of `a` is set. -/
def clmulStep (a b : BitVec 64) (acc : BitVec 128) (j : Fin 64) : BitVec 128 :=
  if a.getLsbD j then acc ^^^ (zeroExtendTo (w := 128) b <<< (j : ℕ)) else acc

/-- **The statement's loop is the fold of `carryLessMul` from bit `i`**, with `n` steps left. -/
theorem clmulWide_eq_foldlFrom (a b : BitVec 64) (n i : ℕ) (hn : i + n = 64) (acc : BitVec 128) :
    clmulWide n (a >>> i) (zeroExtendTo (w := 128) b <<< i) acc =
      foldlFrom 64 (clmulStep a b) acc i := by
  induction n generalizing i acc with
  | zero => rw [clmulWide, show i = 64 by omega, foldlFrom_self]
  | succ n ih =>
    have hlt : i < 64 := by omega
    rw [clmulWide, ← BitVec.shiftRight_add, ← BitVec.shiftLeft_add, ih (i + 1) (by omega),
      foldlFrom_lt _ _ hlt, clmulStep, BitVec.getLsbD_ushiftRight, Nat.add_zero]

end

end BF64

namespace LeanVM.Parameters

open BinaryField BF64 LeanVM.Fast.Field

@[expose] public section

/-! ## Powers by squaring -/

/-- `powBySquaring` maps to powers in any monoid, by a map of products, with enough fuel. -/
theorem powBySquaring_map {α β : Type} [Mul α] [Monoid β] (f : α → β)
    (hmul : ∀ a b, f (a * b) = f a * f b) :
    ∀ (fuel : ℕ) (b : α) (n : ℕ) (acc : α), n ≤ fuel →
      f (powBySquaring fuel b n acc) = f acc * f b ^ n
  | 0, b, n, acc, h => by
    rw [Nat.le_zero.mp h, powBySquaring, pow_zero, mul_one]
  | fuel + 1, b, n, acc, h => by
    rw [powBySquaring]
    by_cases h0 : n = 0
    · rw [ite_eq_left h0, h0, pow_zero, mul_one]
    rw [ite_eq_right h0, powBySquaring_map f hmul fuel _ _ _ (by omega), hmul, ← sq, ← pow_mul]
    have hn := Nat.div_add_mod n 2
    by_cases h1 : n % 2 = 1
    · rw [ite_eq_left h1, hmul, mul_assoc, ← pow_succ']
      congr 2
      omega
    · rw [ite_eq_right h1]
      congr 2
      omega

/-! ## `K` is `BF64` -/

/-- A `K` word as CompPoly's `BF64`. -/
def K.toBF (a : K) : BF64 := BF64.ofBitVec a.lane.toBitVec

/-- A `BF64` word as a `K` word. -/
def K.ofBF (a : BF64) : K := ⟨UInt64.ofBitVec a.toBitVec⟩

@[simp] theorem K.ofBF_toBF (a : K) : K.ofBF a.toBF = a := rfl

@[simp] theorem K.toBF_ofBF (a : BF64) : (K.ofBF a).toBF = a := rfl

theorem K.toBF_injective : Function.Injective K.toBF :=
  fun a b h ↦ by rw [← K.ofBF_toBF a, h, K.ofBF_toBF]

@[simp] theorem K.toBF_inj {a b : K} : a.toBF = b.toBF ↔ a = b := K.toBF_injective.eq_iff

@[simp] theorem K.toBF_zero : (0 : K).toBF = 0 := rfl
@[simp] theorem K.toBF_one : (1 : K).toBF = 1 := rfl
@[simp] theorem K.toBF_add (a b : K) : (a + b).toBF = a.toBF + b.toBF := rfl
@[simp] theorem K.toBF_neg (a : K) : (-a).toBF = -a.toBF := rfl
@[simp] theorem K.toBF_sub (a b : K) : (a - b).toBF = a.toBF - b.toBF := rfl

@[simp] theorem K.toBF_mul (a b : K) : (a * b).toBF = a.toBF * b.toBF := by
  have h := clmulWide_eq_foldlFrom a.lane.toBitVec b.lane.toBitVec 64 0 rfl 0
  rw [BitVec.ushiftRight_zero, BitVec.shiftLeft_zero, ← wide_zero_left, ← wide_zero,
    ← wide_clmul] at h
  show BF64.ofBitVec (K.reduce (K.clmul 64 a.lane 0 b.lane 0 0).1
    (K.clmul 64 a.lane 0 b.lane 0 0).2).toBitVec = BF64.mul a.toBF b.toBF
  rw [reduce_wide, h, BF64.mul, carryLessMul, foldl_eq_foldlFrom]
  rfl

@[simp] theorem K.toBF_pow (a : K) (n : ℕ) : (a ^ n).toBF = a.toBF ^ n := by
  rw [show a ^ n = powBySquaring n a n 1 from rfl,
    powBySquaring_map _ K.toBF_mul n a n 1 le_rfl, K.toBF_one, one_mul]

theorem K.toBF_powTwoPow (a : K) (k : ℕ) : (K.powTwoPow a k).toBF = BF64.powTwoPow a.toBF k := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih => rw [K.powTwoPow, ih, K.toBF_mul]; rfl

/-- The statement's inverse is CompPoly's, Itoh and Tsujii's chain step for step. -/
@[simp] theorem K.toBF_inv (a : K) : a⁻¹.toBF = a.toBF⁻¹ := by
  show (K.inv a).toBF = BF64.invItohTsujii a.toBF
  unfold K.inv BF64.invItohTsujii
  by_cases h : a = 0
  · subst h
    rfl
  · rw [ite_eq_right h,
      ite_eq_right (show ¬a.toBF = 0 from
        fun h' ↦ h (K.toBF_injective (h'.trans K.toBF_zero.symm)))]
    simp only [K.toBF_mul, K.toBF_powTwoPow]

theorem K.toBF_ofBits (n : ℕ) : (K.ofBits n).toBF = BF64.ofBitVec (BitVec.ofNat 64 n) := rfl

end

end LeanVM.Parameters
