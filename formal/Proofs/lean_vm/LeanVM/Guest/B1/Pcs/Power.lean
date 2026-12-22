/-
  LeanVM.Guest.B1.Pcs.Power

  B1 for `pcs_power`: a word raised to an exponent given as a power of `g`.
-/

module

public import LeanVM.Guest.B1.Pcs.Shape
public import LeanVM.Guest.B1.Common.Basic
public import LeanVM.Guest.CoreData
public import LeanVM.Guest.CoreFind
public import LeanVM.Guest.Data.NameStrings
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.B1.Common.Vc
import LeanVM.Guest.Vc
public import LeanVM.Guest.Pow
public import LeanVM.Guest.Value.Bits
import LeanVM.Guest.Value.FieldBits
import Mathlib.Tactic.IntervalCases

/-!
# `pcs_power`

`pcs_power(x, n_g)` (`guests/lean_ethereum.py`) hints the `PCS_Q_BITS` bits of the exponent of
`n_g`, pins each by booleanity (`b = b·b`), rebuilds `Π (1 + b_k·(1 + g^(2^k)))`, which it asserts
is `n_g`, and returns `Π (1 + b_k·(1 + x^(2^k)))`, the squares of `x` computed in turn. So
`n_g = g^n` with `n < 2^PCS_Q_BITS`, and the function returns `x^n` (`pcs_power_holds`, from the
condition `vc` computes). A level calls it for the power of its batching challenge at its count of
queries.
-/

namespace LeanVM.Guest.B1.Pcs

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.Verifier

@[expose] public section

/-- **`pcs_power(x, n_g)`**: `n_g = g^n` with `n < 2^PCS_Q_BITS`, and the function returns
`x^n`. -/
def MeaningPcsPower : List E → List E → Prop
  | [x, ng], rets => ∃ n < 2 ^ pcsQBits, ng = gen ^ n ∧ rets = [x ^ n]
  | _, _ => False

/-- The folded factor constant `1 + g^e`: the word of `g^e`'s bits, the low one flipped. -/
theorem word_gpowM_one {e c : ℕ} (he : e < 2 ^ 20) (hc : c = Pow.gpowM e ^^^ 1) :
    word c 0 = gen ^ e + 1 := by
  rw [word_eOfNat, hc, eOfNat_xor, eOfNat_one, eOfNat_eq_ofLimbs, Pow.ofBits_gpowM he,
    ← ofK_eq_ofLimbs, gen_pow_eq_ofK]

/-- `x` squared `k` times, as `pcs_power` computes it. -/
def sqIter (x : E) : ℕ → E
  | 0 => x
  | k + 1 => sqIter x k * sqIter x k

theorem sqIter_eq (x : E) : ∀ k, sqIter x k = x ^ 2 ^ k
  | 0 => by rw [sqIter, pow_zero, pow_one]
  | k + 1 => by rw [sqIter, sqIter_eq x k, ← pow_add, ← two_mul, ← pow_succ']

/-- A product of `1 + b_j·(1 + x^(2^j))` over bits is `x` to their integer. -/
theorem prod_bitE_pow (x : E) (f : ℕ → Bool) (n : ℕ) :
    ∏ j ∈ Finset.range n, (1 + bitE (f j) * (1 + sqIter x j)) = x ^ bitsVal f n := by
  induction n with
  | zero => simp [bitsVal]
  | succ n ih =>
    rw [Finset.prod_range_succ, ih, bitsVal, pow_add, pow_mul, sqIter_eq]
    cases f n
    · simp [bitE]
    · simp only [bitE, ↓reduceIte, one_mul, Bool.toNat_true, pow_one]
      rw [← add_assoc, e_add_self, zero_add]

/-- The same over hinted bits pinned by booleanity. -/
theorem prod_pow_of_bool (x : E) {n : ℕ} {b : ℕ → E} (hb : ∀ j < n, b j * b j = b j) :
    ∏ j ∈ Finset.range n, (1 + b j * (1 + sqIter x j)) =
      x ^ bitsVal (fun j ↦ decide (b j = 1)) n := by
  rw [← prod_bitE_pow]
  exact Finset.prod_congr rfl fun j hj ↦ by
    rw [← bitE_of_mul_self (hb j (Finset.mem_range.mp hj))]

/-- **`pcs_power`'s core IR is its meaning.** -/
theorem pcs_power_holds (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «pcs_power» args rets ↔ MeaningPcsPower args rets := by
  rw [rel_iff_fnSem (find% «pcs_power»)]
  rcases args with _ | ⟨x, _ | ⟨ng, _ | ⟨_, _⟩⟩⟩ <;>
    vc [word_one, word_gpowM_one (e := 2 ^ 0) (c := 3) (by norm_num) (by decide +kernel),
      word_gpowM_one (e := 2 ^ 1) (c := 5) (by norm_num) (by decide +kernel),
      word_gpowM_one (e := 2 ^ 2) (c := 17) (by norm_num) (by decide +kernel),
      word_gpowM_one (e := 2 ^ 3) (c := 257) (by norm_num) (by decide +kernel),
      word_gpowM_one (e := 2 ^ 4) (c := 65537) (by norm_num) (by decide +kernel),
      word_gpowM_one (e := 2 ^ 5) (c := 4294967297) (by norm_num) (by decide +kernel),
      word_gpowM_one (e := 2 ^ 6) (c := 26) (by norm_num) (by decide +kernel),
      word_gpowM_one (e := 2 ^ 7) (c := 324) (by norm_num) (by decide +kernel),
      word_gpowM_one (e := 2 ^ 8) (c := 69648) (by norm_num) (by decide +kernel)] <;>
    simp only [MeaningPcsPower]
  constructor
  · rintro ⟨b0, h0, b1, h1, b2, h2, b3, h3, b4, h4, b5, h5, b6, h6, b7, h7, b8, h8, hs, rfl⟩
    let b : ℕ → E := fun j ↦ [b0, b1, b2, b3, b4, b5, b6, b7, b8].getD j 0
    have hb : ∀ j < 9, b j * b j = b j := fun j hj ↦ by
      interval_cases j <;> simp [b, ← h0, ← h1, ← h2, ← h3, ← h4, ← h5, ← h6, ← h7, ← h8]
    refine ⟨bitsVal (fun j ↦ decide (b j = 1)) 9, bitsVal_lt _ 9, ?_, congrArg (fun y ↦ [y]) ?_⟩
    · rw [← prod_gen_pow_of_bool hb, ← e_add_eq_zero_iff.mp hs]
      simp [Finset.prod_range_succ, b]
    · rw [← prod_pow_of_bool x hb]
      simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
      rfl
  · rintro ⟨n, hn, rfl, rfl⟩
    have hg := prod_bitE_gen_pow n.testBit 9
    have hx := prod_bitE_pow x n.testBit 9
    rw [bitsVal_testBit hn] at hg hx
    refine ⟨_, (bitE_mul_self (n.testBit 0)).symm, _, (bitE_mul_self (n.testBit 1)).symm,
      _, (bitE_mul_self (n.testBit 2)).symm, _, (bitE_mul_self (n.testBit 3)).symm,
      _, (bitE_mul_self (n.testBit 4)).symm, _, (bitE_mul_self (n.testBit 5)).symm,
      _, (bitE_mul_self (n.testBit 6)).symm, _, (bitE_mul_self (n.testBit 7)).symm,
      _, (bitE_mul_self (n.testBit 8)).symm, ?_, congrArg (fun y ↦ [y]) ?_⟩
    · rw [e_add_eq_zero_iff, ← hg]
      simp [Finset.prod_range_succ]
    · rw [← hx]
      simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
      rfl

end
end LeanVM.Guest.B1.Pcs
