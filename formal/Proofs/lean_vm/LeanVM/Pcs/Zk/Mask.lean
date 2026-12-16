module

public import Spec.Schemes.LeanPcsProver
public import Common.FieldLaws
public import Mathlib.Algebra.BigOperators.Intervals
import LeanVM.Prover.Mle
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The masks absorb the sumcheck rounds

A level of leanPCS (`LeanPcs.Prover.sumcheckRounds`) sends the mask sum `μ̃`, then for each of its
`k = ℓ_i` fold rounds `j` the round polynomial's value at zero `c_(j,0)` and its `X²`
coefficient `c_(j,2)`. Lane `u`'s mask cells are `s_u = Σ_t σ_t Q_t(u)` (`laneMask`), with
`Q_t(u) = 1` if bits `t` to `k - 1` of `u` are all one (`Q_k = 1`), and they weigh `m` and
`m · Σ_l u_l` (`laneMaskWeight`). This module computes the masks' part of the messages and shows
that it takes every value (ZOOK Definition 6.1 and Lemma 6.2).

* **The map `Φ_α`** (`phi`), for `σ_t = (a_t, b_t)` and the challenges `α`, with
  `Γ_(t,j) = Π_(t ≤ l < j) α_l` and `n_j = k - j - 1` (characteristic two):
  * `μ̃ = a_0 + k b_0 + b_1` (`maskSum`, `b_1` only if `k ≥ 1`);
  * `c_(j,0) = a_(j+1) + b_(j+1) (Σ_(l<j) α_l + n_j) + b_(j+2)` (`b_(j+2)` only if `j + 2 ≤ k`);
  * `c_(j,2) = Σ_(t ≤ j) b_t Γ_(t,j)`.
* **The messages** (`sendsWith_sumcheckRounds`): on the lanes of a level with mask coefficients
  `σ`, they are those with `σ = 0` plus `Φ_α` of `σ`, the generators `1, y, y²` weighing the
  cells of `σ_t` (`maskMessages`); the same at level `0` with `σ` in `K`
  (`sendsWith_sumcheckRounds_first`, `maskMessagesK`).
* **Surjectivity** (`phi_surjective`): for every `α`, `Φ_α` is onto `E^(2k+1)`. The system is
  triangular: `c_(j,2)` has pivot `b_j`, `c_(j,0)` pivot `a_(j+1)`, `μ̃` pivot `a_0`, and `b_k`
  is free. At level `0` the `K`-valued `σ` reach every target as the generators make `K^3 ≅ E`
  (`maskMessagesK_surjective`).
* **The shift** (`exists_mask_shift`, `exists_mask_shift_first`): for every target there is a
  `δσ` of the level's field that adds exactly the target to the messages, whatever the message,
  the seeds, `σ`, `ε` and the claim weights.

The messages are read on fixed challenges (`sendsWith`), the tables as functions: the rounds of a
table of cells are the sums of the rounds of each cell (`roundValue_flat`) and are linear in the
weight (`roundValue_linear`), and the claim weights are zero on the mask cells. A mask cell folded
at `α_0, ..., α_(m-1)` is the mask cell of the coefficients `Σ_(s ≤ m) a_s Γ_(s,m), a_(m+1), ...`
(`foldN_maskTable`), and the parity weight keeps its form (`foldN_parityTable`).
-/

namespace LeanPcs.Mask

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover LeanPcs.Prover

@[expose] public section

/-! ## A script on fixed challenges -/

/-- **The scalars a script sends** when it receives the challenges `cs` in order. It stops at its
end, when the challenges run out, and at a query. -/
def sendsWith {α : Type} : Script α → List E → List E
  | .ret _, _ => []
  | .send x k, cs => x :: sendsWith k cs
  | .sample k, c :: cs => sendsWith (k c) cs
  | .sample _, [] => []
  | .grind k, cs => sendsWith k cs
  | .commit _ k, cs => sendsWith k cs
  | .query _, _ => []

/-- The result of a script on the challenges `cs` with the challenges left, `none` if it stops
before its end. -/
def resultWith {α : Type} : Script α → List E → Option (α × List E)
  | .ret a, cs => some (a, cs)
  | .send _ k, cs => resultWith k cs
  | .sample k, c :: cs => resultWith (k c) cs
  | .sample _, [] => none
  | .grind k, cs => resultWith k cs
  | .commit _ k, cs => resultWith k cs
  | .query _, _ => none

/-! ## Tables as functions -/

/-- A table folded at `r` on its low coordinate, as `foldPairsA`. -/
def foldF (r : E) (f : ℕ → E) : ℕ → E := fun i ↦ f (2 * i) * (1 + r) + f (2 * i + 1) * r

/-- A table folded at `α 0`, then `α 1`, up to `α (m - 1)`. -/
def foldN (α : ℕ → E) : ℕ → (ℕ → E) → ℕ → E
  | 0, f => f
  | m + 1, f => foldF (α m) (foldN α m f)

/-- The constant coefficient of the round of `Σ w p` over `n` pairs of entries (`prodRound`). -/
def round0 (n : ℕ) (w p : ℕ → E) : E := ∑ i ∈ Finset.range n, w (2 * i) * p (2 * i)

/-- The `X²` coefficient of the round of `Σ w p` over `n` pairs of entries (`prodRound`). -/
def round2 (n : ℕ) (w p : ℕ → E) : E :=
  ∑ i ∈ Finset.range n, (w (2 * i) + w (2 * i + 1)) * (p (2 * i) + p (2 * i + 1))

/-- **Round `m`'s messages** in the sumcheck of `Σ w p` on `L · 2^k` entries, folded at `α`: its
constant coefficient (`false`) and its `X²` coefficient (`true`). -/
def roundValue (L k : ℕ) (α w p : ℕ → E) (m : ℕ) (b : Bool) : E :=
  if b then round2 (L * 2 ^ (k - m - 1)) (foldN α m w) (foldN α m p)
  else round0 (L * 2 ^ (k - m - 1)) (foldN α m w) (foldN α m p)

/-- The `2k` messages `f 0 false, f 0 true, f 1 false, ...` of `k` rounds. -/
def pairs (k : ℕ) (f : ℕ → Bool → E) : List E :=
  (List.range k).flatMap fun m ↦ [f m false, f m true]

/-- A table of `L` cells of `2^k` lanes in the cell-major order of `cellMajor`, from its entry
`W e u` at cell `e` of lane `u`. -/
def flat (k : ℕ) (W : ℕ → ℕ → E) (i : ℕ) : E := W (i / 2 ^ k) (i % 2 ^ k)

/-! ## The masks and their weights -/

/-- `Q_t(u)`: one if bits `t` to `k - 1` of `u` are all one and `u < 2^k`, as `laneMask` reads
them. -/
def maskSelect (k t u : ℕ) : E := if u >>> t = 2 ^ (k - t) - 1 then 1 else 0

/-- The values `Σ_(t ≤ k) a_t Q_t(u)` of a mask cell on the lanes, zero from `2^k` on. -/
def maskTable (k : ℕ) (a : ℕ → E) (u : ℕ) : E :=
  ∑ t ∈ Finset.range (k + 1), a t * maskSelect k t u

/-- `A + Σ_(l < k) u_l` on the lanes `u < 2^k`, zero from `2^k` on: the second mask weight. -/
def parityTable (k : ℕ) (A : E) (u : ℕ) : E :=
  if u < 2 ^ k then A + ∑ l ∈ Finset.range k, ((u / 2 ^ l % 2 : ℕ) : E) else 0

/-- `g` on the lanes `u < 2^k`, zero from `2^k` on: the first mask weight. -/
def constTable (k : ℕ) (g : E) (u : ℕ) : E := if u < 2 ^ k then g else 0

/-! ## The map `Φ_α` -/

/-- `Γ_(t,m) = Π_(t ≤ l < m) α_l`. -/
def gam (α : ℕ → E) (t m : ℕ) : E := ∏ l ∈ Finset.Ico t m, α l

/-- **The mask sum** `μ̃ = a_0 + k b_0 + b_1` of `k` lane bits (`b_1` only if `k ≥ 1`). -/
def maskSum (k : ℕ) (a b : ℕ → E) : E := a 0 + (k : E) * b 0 + if 1 ≤ k then b 1 else 0

/-- **The messages of round `m`**: `c_(m,0) = a_(m+1) + b_(m+1) (Σ_(l<m) α_l + (k - m - 1)) +
b_(m+2)` (`b_(m+2)` only if `m + 2 ≤ k`), and `c_(m,2) = Σ_(t ≤ m) b_t Γ_(t,m)`. -/
def maskRound (k : ℕ) (α a b : ℕ → E) (m : ℕ) : Bool → E
  | false => a (m + 1) + b (m + 1) * (∑ l ∈ Finset.range m, α l + ((k - m - 1 : ℕ) : E)) +
      if m + 2 ≤ k then b (m + 2) else 0
  | true => ∑ t ∈ Finset.range (m + 1), b t * gam α t m

/-- **`Φ_α`**: the masks' part `(μ̃, c_(0,0), c_(0,2), ..., c_(k-1,0), c_(k-1,2))` of a level's
messages with `k` lane bits, the challenges `α` and the mask coefficients `σ_t = (a_t, b_t)`. -/
def phi (k : ℕ) (α a b : ℕ → E) : List E := maskSum k a b :: pairs k (maskRound k α a b)

/-! ## Sums over the lanes -/

private theorem two_eq_zero : (2 : E) = 0 := CharTwo.two_eq_zero

/-- A sum over `2n` entries, by pairs. -/
theorem sum_range_two_mul (n : ℕ) (f : ℕ → E) :
    ∑ u ∈ Finset.range (2 * n), f u = ∑ i ∈ Finset.range n, (f (2 * i) + f (2 * i + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ, add_assoc]

private theorem div_two_pow_succ (u l : ℕ) : u / 2 ^ (l + 1) = u / 2 / 2 ^ l := by
  rw [pow_succ', Nat.div_div_eq_div_mul]

private theorem maskSelect_eq (k t u : ℕ) :
    maskSelect k t u = if u / 2 ^ t = 2 ^ (k - t) - 1 then 1 else 0 := by
  simp only [maskSelect, Nat.shiftRight_eq_div_pow]

private theorem maskSelect_succ_succ (k t u : ℕ) :
    maskSelect (k + 1) (t + 1) u = maskSelect k t (u / 2) := by
  simp only [maskSelect_eq, div_two_pow_succ, Nat.add_sub_add_right]

private theorem maskSelect_zero_even (k i : ℕ) : maskSelect (k + 1) 0 (2 * i) = 0 := by
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have h2 : 2 ^ (k + 1 - 0) = 2 * 2 ^ k := by rw [Nat.sub_zero, pow_succ']
  simp only [maskSelect_eq, pow_zero, Nat.div_one, h2]
  rw [ite_eq_right (by omega)]

private theorem maskSelect_zero_odd (k i : ℕ) :
    maskSelect (k + 1) 0 (2 * i + 1) = maskSelect k 0 i := by
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
  simp only [maskSelect_eq, pow_zero, Nat.div_one, Nat.sub_zero, h2]
  split_ifs <;> first | rfl | (exfalso; omega)

private theorem maskSelect_self (k u : ℕ) (hu : u < 2 ^ k) : maskSelect k k u = 1 := by
  simp [maskSelect_eq, Nat.div_eq_of_lt hu]

private theorem maskSelect_of_le (k t u : ℕ) (ht : t ≤ k) (hu : 2 ^ k ≤ u) :
    maskSelect k t u = 0 := by
  have h1 : 2 ^ k / 2 ^ t ≤ u / 2 ^ t := Nat.div_le_div_right hu
  rw [Nat.pow_div ht (by norm_num)] at h1
  have h2 : 1 ≤ 2 ^ (k - t) := Nat.one_le_two_pow
  rw [maskSelect_eq, ite_eq_right (by omega)]

private theorem bit_succ (u l : ℕ) :
    ((u / 2 ^ (l + 1) % 2 : ℕ) : E) = ((u / 2 / 2 ^ l % 2 : ℕ) : E) := by
  rw [div_two_pow_succ]

/-! ## The tables of the masks and of their weights, folded -/

private theorem maskTable_even (k : ℕ) (a : ℕ → E) (i : ℕ) :
    maskTable (k + 1) a (2 * i) = maskTable k (fun t ↦ a (t + 1)) i := by
  unfold maskTable
  rw [Finset.sum_range_succ', maskSelect_zero_even, mul_zero, add_zero]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [maskSelect_succ_succ, show 2 * i / 2 = i by omega]

private theorem maskTable_odd (k : ℕ) (a : ℕ → E) (i : ℕ) :
    maskTable (k + 1) a (2 * i + 1) =
      maskTable k (fun t ↦ a (t + 1)) i + a 0 * maskSelect k 0 i := by
  unfold maskTable
  rw [Finset.sum_range_succ', maskSelect_zero_odd]
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [maskSelect_succ_succ, show (2 * i + 1) / 2 = i by omega]

private theorem maskTable_succ_split (k : ℕ) (a : ℕ → E) (i : ℕ) :
    maskTable k a i = a 0 * maskSelect k 0 i +
      ∑ t ∈ Finset.range k, a (t + 1) * maskSelect k (t + 1) i := by
  unfold maskTable
  rw [Finset.sum_range_succ', add_comm]

/-- One fold of the coefficients of a mask: `σ'_0 = r σ_0 + σ_1`, `σ'_t = σ_(t+1)`. -/
private def shiftA (r : E) (a : ℕ → E) (t : ℕ) : E := if t = 0 then r * a 0 + a 1 else a (t + 1)

private theorem shiftA_zero (r : E) (a : ℕ → E) : shiftA r a 0 = r * a 0 + a 1 := by simp [shiftA]

private theorem shiftA_succ (r : E) (a : ℕ → E) (t : ℕ) : shiftA r a (t + 1) = a (t + 2) := by
  simp [shiftA]

private theorem foldF_maskTable (k : ℕ) (r : E) (a : ℕ → E) :
    foldF r (maskTable (k + 1) a) = maskTable k (shiftA r a) := by
  funext i
  simp only [foldF, maskTable_even, maskTable_odd]
  rw [maskTable_succ_split k (fun t ↦ a (t + 1)), maskTable_succ_split k (shiftA r a), shiftA_zero]
  simp only [shiftA_succ]
  linear_combination (a (0 + 1) * maskSelect k 0 i +
    ∑ t ∈ Finset.range k, a (t + 2) * maskSelect k (t + 1) i) * r * two_eq_zero

private theorem parityTable_even (k : ℕ) (A : E) (i : ℕ) :
    parityTable (k + 1) A (2 * i) = parityTable k A i := by
  unfold parityTable
  by_cases hi : i < 2 ^ k
  · rw [ite_eq_left (by rw [pow_succ']; omega), ite_eq_left hi, Finset.sum_range_succ']
    simp only [bit_succ, show 2 * i / 2 = i by omega, pow_zero, Nat.div_one, Nat.mul_mod_right,
      Nat.cast_zero, add_zero]
  · rw [ite_eq_right (by rw [pow_succ']; omega), ite_eq_right hi]

private theorem parityTable_odd (k : ℕ) (A : E) (i : ℕ) (hi : i < 2 ^ k) :
    parityTable (k + 1) A (2 * i + 1) = 1 + parityTable k A i := by
  unfold parityTable
  rw [ite_eq_left (by rw [pow_succ']; omega), ite_eq_left hi, Finset.sum_range_succ']
  simp only [bit_succ, show (2 * i + 1) / 2 = i by omega, pow_zero, Nat.div_one,
    show (2 * i + 1) % 2 = 1 by omega, Nat.cast_one]
  ring

private theorem parityTable_eq (k : ℕ) (A : E) (u : ℕ) (hu : u < 2 ^ k) :
    parityTable k A u = A + parityTable k 0 u := by
  simp only [parityTable, ite_eq_left hu, zero_add]

private theorem foldF_parityTable (k : ℕ) (r A : E) :
    foldF r (parityTable (k + 1) A) = parityTable k (A + r) := by
  funext i
  simp only [foldF]
  by_cases hi : i < 2 ^ k
  · rw [parityTable_even, parityTable_odd k A i hi, parityTable_eq k A i hi,
      parityTable_eq k (A + r) i hi]
    linear_combination (A + parityTable k 0 i) * r * two_eq_zero
  · have h1 : ¬ 2 * i < 2 ^ (k + 1) := by rw [pow_succ']; omega
    have h2 : ¬ 2 * i + 1 < 2 ^ (k + 1) := by rw [pow_succ']; omega
    simp [parityTable, h1, h2, hi]

private theorem foldF_constTable (k : ℕ) (r g : E) :
    foldF r (constTable (k + 1) g) = constTable k g := by
  funext i
  simp only [foldF, constTable]
  by_cases hi : i < 2 ^ k
  · rw [ite_eq_left (by rw [pow_succ']; omega), ite_eq_left (by rw [pow_succ']; omega),
      ite_eq_left hi]
    linear_combination g * r * two_eq_zero
  · rw [ite_eq_right (by rw [pow_succ']; omega), ite_eq_right (by rw [pow_succ']; omega),
      ite_eq_right hi]
    ring

/-- The coefficients of a mask after `m` folds at `α`: `Σ_(s ≤ m) a_s Γ_(s,m)`, then `a_(t+m)`. -/
def shifted (α a : ℕ → E) (m t : ℕ) : E :=
  if t = 0 then ∑ s ∈ Finset.range (m + 1), a s * gam α s m else a (t + m)

private theorem shifted_zero (α a : ℕ → E) (m : ℕ) :
    shifted α a m 0 = ∑ s ∈ Finset.range (m + 1), a s * gam α s m := by simp [shifted]

private theorem shifted_succ (α a : ℕ → E) (m t : ℕ) : shifted α a m (t + 1) = a (t + 1 + m) := by
  simp [shifted]

private theorem exists_succ (k m : ℕ) (h : m < k) : ∃ j, k - m = j + 1 ∧ k - (m + 1) = j :=
  ⟨k - m - 1, by omega, by omega⟩

/-- A mask cell folded `m ≤ k` times is the mask cell of the coefficients `shifted`. -/
theorem foldN_maskTable (α a : ℕ → E) (k : ℕ) :
    ∀ m ≤ k, foldN α m (maskTable k a) = maskTable (k - m) (shifted α a m) := by
  intro m
  induction m with
  | zero =>
    intro _
    simp only [foldN, Nat.sub_zero]
    congr 1
    funext t
    rcases t with _ | t <;> simp [shifted, gam]
  | succ m ih =>
    intro hm
    obtain ⟨j, hj, hj'⟩ := exists_succ k m hm
    rw [foldN, ih (by omega), hj, foldF_maskTable, hj']
    congr 1
    funext t
    rcases t with _ | t
    · have hg : gam α (m + 1) (m + 1) = 1 := by simp [gam]
      have hs : ∑ s ∈ Finset.range (m + 1), a s * gam α s (m + 1) =
          α m * ∑ s ∈ Finset.range (m + 1), a s * gam α s m := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        have hs' : s ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
        rw [gam, gam, Finset.prod_Ico_succ_top hs']
        ring
      rw [shiftA_zero, shifted_zero, shifted_zero, shifted_succ, Finset.sum_range_succ _ (m + 1),
        hs,         hg, mul_one, show 0 + 1 + m = m + 1 by omega]
    · rw [shiftA_succ, shifted_succ, shifted_succ, show t + 2 + m = t + 1 + (m + 1) by omega]

/-- A parity weight folded `m ≤ k` times keeps its form, its constant grown by `Σ_(l<m) α_l`. -/
theorem foldN_parityTable (α : ℕ → E) (A : E) (k : ℕ) :
    ∀ m ≤ k, foldN α m (parityTable k A) =
      parityTable (k - m) (A + ∑ l ∈ Finset.range m, α l) := by
  intro m
  induction m with
  | zero => intro _; simp [foldN]
  | succ m ih =>
    intro hm
    obtain ⟨j, hj, hj'⟩ := exists_succ k m hm
    rw [foldN, ih (by omega), hj, foldF_parityTable, hj', Finset.sum_range_succ, add_assoc]

/-- A constant weight folded `m ≤ k` times stays constant. -/
theorem foldN_constTable (α : ℕ → E) (g : E) (k : ℕ) :
    ∀ m ≤ k, foldN α m (constTable k g) = constTable (k - m) g := by
  intro m
  induction m with
  | zero => intro _; simp [foldN]
  | succ m ih =>
    intro hm
    obtain ⟨j, hj, hj'⟩ := exists_succ k m hm
    rw [foldN, ih (by omega), hj, foldF_constTable, hj']

/-! ## Counting in characteristic two -/

private theorem sum_maskSelect (k t : ℕ) (ht : t ≤ k) :
    ∑ u ∈ Finset.range (2 ^ k), maskSelect k t u = if t = 0 then 1 else 0 := by
  induction k generalizing t with
  | zero =>
    obtain rfl : t = 0 := by omega
    simp [maskSelect_self 0 0 (by norm_num)]
  | succ k ih =>
    rw [pow_succ', sum_range_two_mul]
    rcases t with _ | t
    · simp only [maskSelect_zero_even, maskSelect_zero_odd, zero_add]
      exact ih 0 (Nat.zero_le _)
    · simp only [maskSelect_succ_succ, show ∀ i, 2 * i / 2 = i by omega,
        show ∀ i, (2 * i + 1) / 2 = i by omega, CharTwo.add_self_eq_zero, Finset.sum_const_zero]
      simp

private theorem sum_parity_maskSelect (k t : ℕ) (ht : t ≤ k) :
    ∑ u ∈ Finset.range (2 ^ k), parityTable k 0 u * maskSelect k t u =
      (if t = 0 then (k : E) else 0) + if t = 1 then 1 else 0 := by
  induction k generalizing t with
  | zero =>
    obtain rfl : t = 0 := by omega
    simp [parityTable]
  | succ k ih =>
    rw [pow_succ', sum_range_two_mul]
    have hsplit : ∀ i ∈ Finset.range (2 ^ k),
        parityTable (k + 1) 0 (2 * i) * maskSelect (k + 1) t (2 * i) +
          parityTable (k + 1) 0 (2 * i + 1) * maskSelect (k + 1) t (2 * i + 1) =
        (if t = 0 then maskSelect k 0 i + parityTable k 0 i * maskSelect k 0 i
          else maskSelect k (t - 1) i) := by
      intro i hi
      rw [parityTable_even, parityTable_odd k 0 i (Finset.mem_range.mp hi)]
      rcases t with _ | t
      · rw [maskSelect_zero_even, maskSelect_zero_odd, ite_eq_left rfl]
        ring
      · simp only [maskSelect_succ_succ, show 2 * i / 2 = i by omega,
          show (2 * i + 1) / 2 = i by omega, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          ite_false, Nat.add_sub_cancel]
        linear_combination parityTable k 0 i * maskSelect k t i * two_eq_zero
    rw [Finset.sum_congr rfl hsplit]
    rcases t with _ | t
    · simp only [ite_eq_left, Finset.sum_add_distrib, sum_maskSelect k 0 (Nat.zero_le _),
        ih 0 (Nat.zero_le _), zero_ne_one, ite_false, add_zero, Nat.cast_succ]
      ring
    · simp only [Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]
      rw [sum_maskSelect k t (by omega)]
      rcases t with _ | t <;> simp

/-- The sum of a mask cell over the lanes is its coefficient `a_0`. -/
theorem sum_maskTable (k : ℕ) (a : ℕ → E) : ∑ u ∈ Finset.range (2 ^ k), maskTable k a u = a 0 := by
  unfold maskTable
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl fun t ht ↦ by
    rw [← Finset.mul_sum, sum_maskSelect k t (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht))]]
  simp [mul_ite]

/-- The sum of a mask cell times the parity weight over the lanes:
`A a_0 + k a_0 + a_1` (`a_1` only if `k ≥ 1`). -/
theorem sum_parity_maskTable (k : ℕ) (A : E) (b : ℕ → E) :
    ∑ u ∈ Finset.range (2 ^ k), parityTable k A u * maskTable k b u =
      A * b 0 + (k : E) * b 0 + if 1 ≤ k then b 1 else 0 := by
  have h0 : ∑ u ∈ Finset.range (2 ^ k), parityTable k 0 u * maskTable k b u =
      (k : E) * b 0 + if 1 ≤ k then b 1 else 0 := by
    unfold maskTable
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl fun t ht ↦ by
      rw [show ∑ u ∈ Finset.range (2 ^ k), parityTable k 0 u * (b t * maskSelect k t u) =
          b t * ∑ u ∈ Finset.range (2 ^ k), parityTable k 0 u * maskSelect k t u by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
        sum_parity_maskSelect k t (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht))]]
    simp only [mul_add, mul_ite, mul_zero, mul_one, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_range]
    rw [ite_eq_left (by omega)]
    split_ifs with h1 h2 h2 <;> first | (exfalso; omega) | ring
  rw [add_assoc, ← h0, ← sum_maskTable k b, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  rw [parityTable_eq k A u (Finset.mem_range.mp hu)]
  ring

/-! ## One round on the masks -/

private theorem round0_const_mask (j : ℕ) (g : E) (a : ℕ → E) :
    round0 (2 ^ j) (constTable (j + 1) g) (maskTable (j + 1) a) = g * a 1 := by
  unfold round0
  rw [Finset.sum_congr rfl fun i hi ↦ by
    rw [constTable, ite_eq_left (by rw [pow_succ']; have := Finset.mem_range.mp hi; omega),
      maskTable_even]]
  rw [← Finset.mul_sum, sum_maskTable]

private theorem round2_const_mask (j : ℕ) (g : E) (a : ℕ → E) :
    round2 (2 ^ j) (constTable (j + 1) g) (maskTable (j + 1) a) = 0 := by
  unfold round2
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hi' := Finset.mem_range.mp hi
  have h1 : 2 * i < 2 ^ (j + 1) := by rw [pow_succ']; omega
  have h2 : 2 * i + 1 < 2 ^ (j + 1) := by rw [pow_succ']; omega
  simp only [constTable, h1, h2, ite_true, CharTwo.add_self_eq_zero, zero_mul]

private theorem round0_parity_mask (j : ℕ) (A : E) (b : ℕ → E) :
    round0 (2 ^ j) (parityTable (j + 1) A) (maskTable (j + 1) b) =
      A * b 1 + (j : E) * b 1 + if 1 ≤ j then b 2 else 0 := by
  unfold round0
  simp only [parityTable_even, maskTable_even]
  exact sum_parity_maskTable j A fun t ↦ b (t + 1)

private theorem round2_parity_mask (j : ℕ) (A : E) (b : ℕ → E) :
    round2 (2 ^ j) (parityTable (j + 1) A) (maskTable (j + 1) b) = b 0 := by
  unfold round2
  rw [Finset.sum_congr rfl fun i hi ↦ show (parityTable (j + 1) A (2 * i) +
      parityTable (j + 1) A (2 * i + 1)) * (maskTable (j + 1) b (2 * i) +
      maskTable (j + 1) b (2 * i + 1)) = b 0 * maskSelect j 0 i by
    rw [parityTable_even, parityTable_odd j A i (Finset.mem_range.mp hi), maskTable_even,
      maskTable_odd]
    linear_combination (2 * parityTable j A i * maskTable j (fun t ↦ b (t + 1)) i +
      parityTable j A i * (b 0 * maskSelect j 0 i) + maskTable j (fun t ↦ b (t + 1)) i) *
        two_eq_zero]
  rw [← Finset.mul_sum, sum_maskSelect j 0 (Nat.zero_le _), ite_eq_left rfl, mul_one]

/-! ## The rounds of one mask cell -/

private theorem exists_rest (k m : ℕ) (h : m < k) : ∃ j, k - m = j + 1 ∧ k - m - 1 = j :=
  ⟨k - m - 1, by omega, rfl⟩

/-- Round `m` of a mask cell of constant weight `g`: `c_(m,0) = g a_(m+1)` and `c_(m,2) = 0`. -/
theorem roundValue_const_mask (k : ℕ) (α : ℕ → E) (g : E) (a : ℕ → E) (m : ℕ) (hm : m < k)
    (b : Bool) :
    roundValue 1 k α (constTable k g) (maskTable k a) m b = if b then 0 else g * a (m + 1) := by
  obtain ⟨j, hj, hj'⟩ := exists_rest k m hm
  unfold roundValue
  rw [foldN_constTable α g k m hm.le, foldN_maskTable α a k m hm.le, hj', hj, one_mul]
  cases b
  · simp only [Bool.false_eq_true, ite_false, round0_const_mask, shifted, one_ne_zero]
    rw [add_comm]
  · simp only [ite_true, round2_const_mask]

/-- Round `m` of a mask cell of parity weight: `c_(m,0) = b_(m+1) (Σ_(l<m) α_l + (k - m - 1)) +
b_(m+2)` (`b_(m+2)` only if `m + 2 ≤ k`) and `c_(m,2) = Σ_(t ≤ m) b_t Γ_(t,m)`. -/
theorem roundValue_parity_mask (k : ℕ) (α : ℕ → E) (b : ℕ → E) (m : ℕ) (hm : m < k)
    (c : Bool) :
    roundValue 1 k α (parityTable k 0) (maskTable k b) m c =
      if c then ∑ t ∈ Finset.range (m + 1), b t * gam α t m
      else b (m + 1) * (∑ l ∈ Finset.range m, α l + ((k - m - 1 : ℕ) : E)) +
        if m + 2 ≤ k then b (m + 2) else 0 := by
  obtain ⟨j, hj, hj'⟩ := exists_rest k m hm
  unfold roundValue
  rw [foldN_parityTable α 0 k m hm.le, foldN_maskTable α b k m hm.le, hj', hj, one_mul]
  cases c
  · simp only [Bool.false_eq_true, ite_false, round0_parity_mask, shifted, one_ne_zero,
      OfNat.ofNat_ne_zero, zero_add]
    rw [show 1 + m = m + 1 by omega, show 2 + m = m + 2 by omega,
      if_congr (show 1 ≤ j ↔ m + 2 ≤ k by omega) rfl rfl]
    ring
  · simp only [ite_true, round2_parity_mask, shifted]

/-! ## `Φ_α` is onto -/

private theorem pairs_succ (k : ℕ) (f : ℕ → Bool → E) :
    pairs (k + 1) f = pairs k f ++ [f k false, f k true] := by
  simp [pairs, List.range_succ, List.flatMap_append]

/-- `k` rounds have `2k` messages. -/
theorem length_pairs (k : ℕ) (f : ℕ → Bool → E) : (pairs k f).length = 2 * k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pairs_succ, List.length_append, ih]; simp; ring

/-- Message `c` of round `m`. -/
theorem getD_pairs (k : ℕ) (f : ℕ → Bool → E) (m : ℕ) (hm : m < k) (c : Bool) :
    (pairs k f).getD (2 * m + c.toNat) 0 = f m c := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [pairs_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm with h | rfl
    · rw [List.getD_append _ _ _ _ (by rw [length_pairs]; cases c <;> simp <;> omega), ih h]
    · rw [List.getD_append_right _ _ _ _ (by rw [length_pairs]; omega), length_pairs]
      cases c <;> simp

/-- The messages of `k` rounds depend on the rounds below `k` only. -/
theorem pairs_congr (k : ℕ) (f g : ℕ → Bool → E) (h : ∀ m < k, ∀ c, f m c = g m c) :
    pairs k f = pairs k g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pairs_succ, pairs_succ, ih fun m hm ↦ h m (by omega), h k (by omega), h k (by omega)]

/-- A list of `2k` scalars is the messages of `k` rounds. -/
private theorem eq_pairs (k : ℕ) (l : List E) (hl : l.length = 2 * k) :
    l = pairs k fun m c ↦ l.getD (2 * m + c.toNat) 0 := by
  apply List.ext_getElem (by rw [length_pairs, hl])
  intro i h1 h2
  rw [← List.getD_eq_getElem _ 0 h1, ← List.getD_eq_getElem _ 0 h2]
  obtain ⟨m, c, rfl, hm⟩ : ∃ m c, i = 2 * m + Bool.toNat c ∧ m < k :=
    ⟨i / 2, decide (i % 2 = 1), by
      rcases Nat.mod_two_eq_zero_or_one i with h | h <;> simp [h] <;> omega, by omega⟩
  rw [getD_pairs k _ m hm]

/-- The scalars `b_t` that meet `Σ_(t ≤ m) b_t Γ_(t,m) = c_m` for `m < n`. -/
private theorem exists_triangular (α c : ℕ → E) (n : ℕ) :
    ∃ b : ℕ → E, ∀ m < n, ∑ t ∈ Finset.range (m + 1), b t * gam α t m = c m := by
  induction n with
  | zero => exact ⟨0, fun m hm ↦ absurd hm (Nat.not_lt_zero m)⟩
  | succ n ih =>
    obtain ⟨b, hb⟩ := ih
    refine ⟨Function.update b n (c n - ∑ t ∈ Finset.range n, b t * gam α t n), fun m hm ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm with h | rfl
    · rw [← hb m h]
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      rw [Function.update_of_ne (by have := Finset.mem_range.mp ht; omega)]
    · rw [Finset.sum_range_succ, Function.update_self, show gam α m m = 1 by simp [gam]]
      rw [Finset.sum_congr rfl fun t ht ↦ by
        rw [Function.update_of_ne (by have := Finset.mem_range.mp ht; omega)]]
      ring

/-- **`Φ_α` is onto `E^(2k+1)`**, for every `α`. -/
theorem phi_surjective (k : ℕ) (α : ℕ → E) (target : List E) (h : target.length = 2 * k + 1) :
    ∃ a b : ℕ → E, phi k α a b = target := by
  obtain _ | ⟨mu, rest⟩ := target
  · simp at h
  have hrest : rest.length = 2 * k := by simpa using h
  let c := fun m c ↦ rest.getD (2 * m + Bool.toNat c) 0
  obtain ⟨b, hb⟩ := exists_triangular α (fun m ↦ c m true) k
  let a : ℕ → E := fun t ↦ if t = 0 then mu - ((k : E) * b 0 + if 1 ≤ k then b 1 else 0)
    else c (t - 1) false - (b t * (∑ l ∈ Finset.range (t - 1), α l + ((k - (t - 1) - 1 : ℕ) : E)) +
      if t + 1 ≤ k then b (t + 1) else 0)
  refine ⟨a, b, ?_⟩
  rw [phi, eq_pairs k rest hrest]
  congr 1
  · simp only [maskSum, a, ite_eq_left]
    ring
  · refine pairs_congr k _ _ fun m hm c' ↦ ?_
    cases c'
    · simp only [maskRound, a, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false,
        Nat.add_sub_cancel, c]
      rw [show m + 1 + 1 = m + 2 by omega]
      ring
    · exact hb m hm

/-- `Φ_α` reads the coefficients `a_t` and `b_t` for `t ≤ k` only. -/
theorem phi_congr (k : ℕ) (α a b a' b' : ℕ → E) (ha : ∀ t ≤ k, a t = a' t)
    (hb : ∀ t ≤ k, b t = b' t) : phi k α a b = phi k α a' b' := by
  rw [phi, phi]
  congr 1
  · simp only [maskSum, ha 0 (Nat.zero_le _), hb 0 (Nat.zero_le _)]
    split_ifs with h
    · rw [hb 1 h]
    · rfl
  · refine pairs_congr k _ _ fun m hm c ↦ ?_
    cases c
    · simp only [maskRound, ha (m + 1) (by omega), hb (m + 1) (by omega)]
      split_ifs with h
      · rw [hb (m + 2) h]
      · rfl
    · simp only [maskRound]
      exact Finset.sum_congr rfl fun t ht ↦ by
        rw [hb t (by have := Finset.mem_range.mp ht; omega)]

private theorem zipWith_pairs (k : ℕ) (f g : ℕ → Bool → E) :
    List.zipWith (· + ·) (pairs k f) (pairs k g) = pairs k fun m c ↦ f m c + g m c := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pairs_succ, pairs_succ, pairs_succ,
      List.zipWith_append (by rw [length_pairs, length_pairs]), ih]
    rfl

/-- **`Φ_α` is additive.** -/
theorem phi_add (k : ℕ) (α a b a' b' : ℕ → E) :
    phi k α (fun t ↦ a t + a' t) (fun t ↦ b t + b' t) =
      List.zipWith (· + ·) (phi k α a b) (phi k α a' b') := by
  rw [phi, phi, phi, List.zipWith_cons_cons, zipWith_pairs]
  congr 1
  · simp only [maskSum]
    split_ifs <;> ring
  · refine pairs_congr k _ _ fun m _ c ↦ ?_
    cases c
    · simp only [maskRound]
      split_ifs <;> ring
    · simp only [maskRound, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-! ## Scripts on fixed challenges -/

/-- The scalars a sequence of two scripts sends: the first's, then, if it ends, the second's on
the challenges left. -/
theorem sendsWith_bind {α β : Type} (s : Script α) (f : α → Script β) (cs : List E) :
    sendsWith (s.bind f) cs = sendsWith s cs ++
      match resultWith s cs with
      | some (a, cs') => sendsWith (f a) cs'
      | none => [] := by
  induction s generalizing cs with
  | ret a => simp [Script.bind, sendsWith, resultWith]
  | send x k ih => simp [Script.bind, sendsWith, resultWith, ih]
  | sample k ih =>
    cases cs with
    | nil => simp [Script.bind, sendsWith, resultWith]
    | cons c cs => simp [Script.bind, sendsWith, resultWith, ih]
  | grind k ih => simp [Script.bind, sendsWith, resultWith, ih]
  | commit w k ih => simp [Script.bind, sendsWith, resultWith, ih]
  | query k _ => simp [Script.bind, sendsWith, resultWith]

/-- The scalars of a script whose value is then mapped are the script's. -/
theorem sendsWith_bind_ret {α β : Type} (s : Script α) (f : α → β) (cs : List E) :
    sendsWith (s.bind fun a ↦ .ret (f a)) cs = sendsWith s cs := by
  rw [sendsWith_bind]
  rcases resultWith s cs with _ | ⟨a, cs'⟩ <;> simp [sendsWith]

/-- A script that first sends a list sends it, then the rest. -/
theorem sendsWith_sendList_bind {β : Type} (l : List E) (f : Unit → Script β)
    (cs : List E) : sendsWith ((Script.sendList l).bind f) cs = l ++ sendsWith (f ()) cs := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [Script.sendList, Script.bind, sendsWith, ih]

/-- One round of the stateful sumcheck on fixed challenges: the round's coefficients on the wire, then
the rounds left on the folded state. -/
theorem sendsWith_sumcheckBy_cons {σ : Type} (round : σ → List E) (fold : σ → E → σ)
    (mode : Option E) (modes : List (Option E)) (st : σ) (c : E) (cs : List E) :
    sendsWith (sumcheckBy round fold (mode :: modes) st) (c :: cs) =
      wire mode (round st) ++ sendsWith (sumcheckBy round fold modes (fold st c)) cs := by
  rw [sumcheckBy, sendsWith_sendList_bind]
  simp only [Script.sampleE, Script.bind, sendsWith]
  rw [sendsWith_bind_ret]

/-! ## Arrays as functions -/

private theorem getD_of_size_le (a : Array E) (i : ℕ) (h : a.size ≤ i) : a.getD i 0 = 0 := by
  simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none h]

/-- A fold of an array of even size, as a function. -/
theorem getD_foldPairsA (r : E) (t : Array E) (ht : 2 ∣ t.size) :
    (fun i ↦ (foldPairsA r t).getD i 0) = foldF r (t.getD · 0) := by
  funext i
  have hs : (foldPairsA r t).size = t.size / 2 := by simp [foldPairsA]
  by_cases hi : i < t.size / 2
  · exact LeanVM.Prover.getD_foldPairsA r t hi
  · rw [getD_of_size_le _ _ (by omega), foldF, getD_of_size_le t _ (by omega),
      getD_of_size_le t _ (by omega)]
    ring

/-- A fold halves the size. -/
theorem size_foldPairsA (r : E) (t : Array E) : (foldPairsA r t).size = t.size / 2 := by
  simp [foldPairsA]

private theorem wire_prodRound (w p : Array E) :
    wire none (prodRound (w, p)) =
      [round0 (w.size / 2) (w.getD · 0) (p.getD · 0),
        round2 (w.size / 2) (w.getD · 0) (p.getD · 0)] := by
  have hl := length_prodRound (w, p)
  have h0 := getD_prodRound w p 0
  have h2 := getD_prodRound w p 2
  rcases h : prodRound (w, p) with _ | ⟨c0, _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, l⟩⟩⟩⟩
  all_goals rw [h] at hl h0 h2
  all_goals simp at hl
  simp only [List.getD_cons_zero, List.getD_cons_succ] at h0 h2
  simp only [wire, List.headD_cons, List.drop_succ_cons, List.drop_zero, h0, h2, round0, round2]

/-- A table folded `m + 1` times: first at `α 0`, then `m` times at the challenges after it. -/
private theorem foldN_succ_head (α : ℕ → E) (m : ℕ) (f : ℕ → E) :
    foldN α (m + 1) f = foldN (fun l ↦ α (l + 1)) m (foldF (α 0) f) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [foldN, ih]; rfl

private theorem pairs_succ_head (k : ℕ) (f : ℕ → Bool → E) :
    pairs (k + 1) f = [f 0 false, f 0 true] ++ pairs k fun m ↦ f (m + 1) := by
  simp [pairs, List.range_succ_eq_map, List.flatMap_map]

/-- **The messages of `k` fold rounds** (`foldRoundsA`) on two tables of `L · 2^k` entries, at the
challenges `α`: the round values of the tables read as functions. -/
theorem sendsWith_foldRoundsA (L k : ℕ) (w p : Array E) (hw : w.size = L * 2 ^ k)
    (hp : p.size = L * 2 ^ k) (alphas : List E) (halphas : alphas.length = k) :
    sendsWith (foldRoundsA k w p) alphas =
      pairs k (roundValue L k (alphas.getD · 0) (w.getD · 0) (p.getD · 0)) := by
  rw [foldRoundsA, sendsWith_bind_ret]
  induction k generalizing w p alphas with
  | zero => simp [sumcheckBy, sendsWith, pairs]
  | succ k ih =>
    obtain _ | ⟨r, rs⟩ := alphas
    · simp at halphas
    have hw2 : 2 ∣ w.size := ⟨L * 2 ^ k, by rw [hw, pow_succ]; ring⟩
    have hp2 : 2 ∣ p.size := ⟨L * 2 ^ k, by rw [hp, pow_succ]; ring⟩
    have hhalf : w.size / 2 = L * 2 ^ k := by rw [hw, pow_succ, ← mul_assoc]; simp
    rw [List.replicate_succ, sendsWith_sumcheckBy_cons, wire_prodRound]
    rw [show prodFold (w, p) r = (foldPairsA r w, foldPairsA r p) from rfl]
    rw [ih (foldPairsA r w) (foldPairsA r p) (by rw [size_foldPairsA, hhalf])
      (by rw [size_foldPairsA, hp, pow_succ, ← mul_assoc]; simp) rs (by simpa using halphas)]
    rw [pairs_succ_head, getD_foldPairsA r w hw2, getD_foldPairsA r p hp2, hhalf]
    refine congrArg₂ (· ++ ·) ?_ (pairs_congr k _ _ fun m _ c ↦ ?_)
    · simp only [roundValue, foldN, Bool.false_eq_true, ↓reduceIte, Nat.sub_zero,
        Nat.add_sub_cancel]
    · simp only [roundValue, foldN_succ_head, List.getD_cons_zero, List.getD_cons_succ,
        Nat.add_sub_add_right]

/-! ## Tables of cells -/

private theorem div_mod_two_mul (j i b : ℕ) (hb : b < 2) :
    (2 * i + b) / 2 ^ (j + 1) = i / 2 ^ j ∧ (2 * i + b) % 2 ^ (j + 1) = 2 * (i % 2 ^ j) + b := by
  have hP : 0 < 2 ^ j := Nat.two_pow_pos j
  have hi := Nat.div_add_mod i (2 ^ j)
  have hr := Nat.mod_lt i hP
  have he : 2 * i + b = (2 * (i % 2 ^ j) + b) + 2 ^ (j + 1) * (i / 2 ^ j) := by
    rw [pow_succ']; nth_rewrite 1 [← hi]; ring
  have hlt : 2 * (i % 2 ^ j) + b < 2 ^ (j + 1) := by rw [pow_succ']; omega
  rw [he, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hlt, zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  exact ⟨rfl, rfl⟩

private theorem foldF_flat (j : ℕ) (r : E) (W : ℕ → ℕ → E) :
    foldF r (flat (j + 1) W) = flat j fun e ↦ foldF r (W e) := by
  funext i
  have h0 := div_mod_two_mul j i 0 (by norm_num)
  have h1 := div_mod_two_mul j i 1 (by norm_num)
  simp only [add_zero] at h0
  simp only [foldF, flat, h0.1, h0.2, h1.1, h1.2]

private theorem foldN_flat (α : ℕ → E) (k : ℕ) (W : ℕ → ℕ → E) :
    ∀ m ≤ k, foldN α m (flat k W) = flat (k - m) fun e ↦ foldN α m (W e) := by
  intro m
  induction m with
  | zero => intro _; rfl
  | succ m ih =>
    intro hm
    obtain ⟨j, hj, hj'⟩ := exists_succ k m hm
    rw [foldN, ih (by omega), hj, foldF_flat, hj']
    rfl

/-- A sum over `L · N` entries, by `L` blocks of `N`. -/
theorem sum_range_mul (L N : ℕ) (G : ℕ → ℕ → E) :
    ∑ i ∈ Finset.range (L * N), G (i / N) (i % N) =
      ∑ e ∈ Finset.range L, ∑ u ∈ Finset.range N, G e u := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]
    congr 1
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hu' := Finset.mem_range.mp hu
    rw [show L * N + u = u + N * L by ring, Nat.add_mul_div_left _ _ (by omega),
      Nat.div_eq_of_lt hu', zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu']

private theorem round_flat (L j : ℕ) (W P : ℕ → ℕ → E) :
    round0 (L * 2 ^ j) (flat (j + 1) W) (flat (j + 1) P) =
        ∑ e ∈ Finset.range L, round0 (1 * 2 ^ j) (W e) (P e) ∧
      round2 (L * 2 ^ j) (flat (j + 1) W) (flat (j + 1) P) =
        ∑ e ∈ Finset.range L, round2 (1 * 2 ^ j) (W e) (P e) := by
  have h0 := fun i ↦ div_mod_two_mul j i 0 (by norm_num)
  have h1 := fun i ↦ div_mod_two_mul j i 1 (by norm_num)
  simp only [add_zero] at h0
  simp only [round0, round2, flat, one_mul, h0, h1]
  exact ⟨sum_range_mul L (2 ^ j) fun e u ↦ W e (2 * u) * P e (2 * u),
    sum_range_mul L (2 ^ j) fun e u ↦ (W e (2 * u) + W e (2 * u + 1)) *
      (P e (2 * u) + P e (2 * u + 1))⟩

/-- **The rounds on `L` cells are the sum of the rounds on each cell.** -/
theorem roundValue_flat (L k : ℕ) (α : ℕ → E) (W P : ℕ → ℕ → E) (m : ℕ) (hm : m < k) (c : Bool) :
    roundValue L k α (flat k W) (flat k P) m c =
      ∑ e ∈ Finset.range L, roundValue 1 k α (W e) (P e) m c := by
  obtain ⟨j, hj, hj'⟩ := exists_rest k m hm
  unfold roundValue
  rw [foldN_flat α k W m hm.le, foldN_flat α k P m hm.le, hj', hj]
  have h := round_flat L j (fun e ↦ foldN α m (W e)) (fun e ↦ foldN α m (P e))
  cases c
  · simpa using h.1
  · simpa using h.2

private theorem foldN_linear (α : ℕ → E) (x : E) (f g : ℕ → E) (m : ℕ) :
    foldN α m (fun i ↦ x * f i + g i) = fun i ↦ x * foldN α m f i + foldN α m g i := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [foldN, ih]
    funext i
    simp only [foldF]
    ring

/-- The rounds are linear in the weight. -/
theorem roundValue_linear (L k : ℕ) (α : ℕ → E) (x : E) (w w' p : ℕ → E) (m : ℕ) (c : Bool) :
    roundValue L k α (fun i ↦ x * w i + w' i) p m c =
      x * roundValue L k α w p m c + roundValue L k α w' p m c := by
  unfold roundValue
  rw [foldN_linear]
  cases c <;> simp only [Bool.false_eq_true, ↓reduceIte, round0, round2] <;>
    rw [Finset.mul_sum, ← Finset.sum_add_distrib] <;>
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem roundValue_zero (L k : ℕ) (α p : ℕ → E) (m : ℕ) (c : Bool) :
    roundValue L k α (fun _ ↦ 0) p m c = 0 := by
  have h := roundValue_linear L k α 1 (fun _ ↦ 0) (fun _ ↦ 0) p m c
  simp only [one_mul, add_zero] at h
  linear_combination -h

/-! ## The masks of a level -/

/-- The mask coefficients of a level: `σ_t` for `t ≤ ℓ_i`, each of `p_i` cells. -/
def SigmaShape {A : Type} (level : Level) (sigma : List (List A)) : Prop :=
  sigma.length = level.fold + 1 ∧ ∀ s ∈ sigma, s.length = level.maskLen

/-- The seeds of a level: `ω_i + 1` cells for each lane. -/
def SeedShape {A : Type} (level : Level) (seeds : List (List A)) : Prop :=
  ∀ u < 2 ^ level.fold, (seeds.getD u []).length = level.seedLen

/-- The zero mask coefficients of a level. -/
def zeroSigma {A : Type} [Zero A] (level : Level) : List (List A) :=
  List.replicate (level.fold + 1) (List.replicate level.maskLen 0)

/-- The mask coefficients `σ + τ`, cell by cell. -/
def addSigma {A : Type} [Add A] (sigma tau : List (List A)) : List (List A) :=
  List.zipWith (List.zipWith (· + ·)) sigma tau

/-- `Σ_(c < h) m_c σ_t[off + c]`, with `m = (1, y, y²)` the generators: the combined coefficient of
`h` cells of `σ_t` of equal weight up to the generator. -/
def sigmaCombo (h : ℕ) (sigma : List (List E)) (off t : ℕ) : E :=
  ∑ c ∈ Finset.range h, generators.getD c 0 * (sigma.getD t []).getD (off + c) 0

/-- **The masks' part of a level's messages**, `Φ_α` of the mask coefficients `σ` in `E`, whose
first `p_i / 2` cells weigh `m` and the others `m Σ_l u_l`. -/
def maskMessages (level : Level) (alphas : List E) (sigma : List (List E)) : List E :=
  phi level.fold (alphas.getD · 0) (sigmaCombo (level.maskLen / 2) sigma 0)
    (sigmaCombo (level.maskLen / 2) sigma (level.maskLen / 2))

/-- **The masks' part of level `0`'s messages**, `Φ_α` of the mask coefficients `σ` in `K`, each
triple of cells read as the word of `E` with these limbs. -/
def maskMessagesK (level : Level) (alphas : List E) (sigma : List (List K)) : List E :=
  let cell := fun t c ↦ (sigma.getD t []).getD c 0
  phi level.fold (alphas.getD · 0) (fun t ↦ E.ofLimbs (cell t 0) (cell t 1) (cell t 2))
    (fun t ↦ E.ofLimbs (cell t 3) (cell t 4) (cell t 5))

/-! ## Lists -/

/-- An entry of the sum of two lists of one length. -/
theorem getD_zipWith_add (a b : List E) (h : a.length = b.length) (c : ℕ) :
    (List.zipWith (· + ·) a b).getD c 0 = a.getD c 0 + b.getD c 0 := by
  induction a generalizing b c with
  | nil => cases b <;> simp_all
  | cons x a ih =>
    cases b with
    | nil => simp at h
    | cons y b =>
      cases c with
      | zero => simp
      | succ c =>
        rw [List.zipWith_cons_cons, List.getD_cons_succ, List.getD_cons_succ, List.getD_cons_succ,
          ih b (by simpa using h) c]

/-- An entry of three lists in a row. -/
theorem getD_three (X M Y : List E) (e : ℕ) :
    (X ++ M ++ Y).getD e 0 = if e < X.length then X.getD e 0
      else if e < X.length + M.length then M.getD (e - X.length) 0
      else Y.getD (e - X.length - M.length) 0 := by
  split_ifs with h1 h2
  · rw [List.append_assoc, List.getD_append _ _ _ _ h1]
  · rw [List.append_assoc, List.getD_append_right _ _ _ _ (by omega),
      List.getD_append _ _ _ _ (by omega)]
  · rw [List.getD_append_right _ _ _ _ (by simp; omega), List.length_append, Nat.sub_sub]

/-- A left fold of `+` from `a` is `a` plus the sum. -/
theorem foldl_add (a : E) (l : List E) : l.foldl (· + ·) a = a + l.sum := by
  induction l generalizing a with
  | nil => simp
  | cons x l ih => rw [List.foldl_cons, ih, List.sum_cons, add_assoc]

/-- `sumE` of a list indexed by a range, as a sum. -/
theorem sumE_map_range (n : ℕ) (f : ℕ → E) :
    sumE ((List.range n).map f) = ∑ l ∈ Finset.range n, f l := by
  rw [sumE, foldl_add, zero_add]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

/-- `dot` of two lists of length `n`, as a sum over the indices. -/
theorem dot_eq_sum (l r : List E) (n : ℕ) (hl : l.length = n) (hr : r.length = n) :
    dot l r = ∑ c ∈ Finset.range n, l.getD c 0 * r.getD c 0 := by
  rw [dot, foldl_add, zero_add]
  induction l generalizing r n with
  | nil => subst hl; simp
  | cons x l ih =>
    subst hl
    cases r with
    | nil => simp at hr
    | cons y r =>
      rw [List.zipWith_cons_cons, List.sum_cons, ih r l.length rfl (by simpa using hr),
        List.length_cons, Finset.sum_range_succ' _ l.length]
      simp only [List.getD_cons_succ, List.getD_cons_zero]
      rw [add_comm]

private theorem getD_flatMap_range (L N : ℕ) (g : ℕ → List E) (hg : ∀ e, (g e).length = N) :
    ((List.range L).flatMap g).length = L * N ∧ ∀ i, ((List.range L).flatMap g).getD i 0 =
      if i < L * N then (g (i / N)).getD (i % N) 0 else 0 := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, Nat.succ_mul]
    refine ⟨by rw [List.length_append, ih.1, hg], fun i ↦ ?_⟩
    by_cases h1 : i < L * N
    · rw [List.getD_append _ _ _ _ (by rw [ih.1]; exact h1), ih.2, ite_eq_left h1,
        ite_eq_left (by omega)]
    · rw [List.getD_append_right _ _ _ _ (by rw [ih.1]; omega), ih.1]
      by_cases h2 : i < L * N + N
      · have hd : i / N = L := Nat.div_eq_of_lt_le (by omega) (by rw [Nat.succ_mul]; omega)
        have hm : i % N = i - L * N := by
          have := Nat.mod_add_div i N
          rw [hd, mul_comm] at this
          omega
        rw [ite_eq_left h2, hd, hm]
      · rw [ite_eq_right h2, List.getD_eq_default _ _ (by rw [hg]; omega)]

/-- **A table in the cell-major order as a function** of the cell and the lane (`flat`). -/
theorem cellMajor_spec (k L : ℕ) (lanes : List (List E)) (hn : lanes.length = 2 ^ k)
    (hl : ∀ l ∈ lanes, l.length = L) :
    (cellMajor lanes).size = L * 2 ^ k ∧
      (fun i ↦ (cellMajor lanes).getD i 0) = flat k fun e u ↦ (lanes.getD u []).getD e 0 := by
  have hpos : 0 < lanes.length := by rw [hn]; exact Nat.two_pow_pos k
  obtain ⟨l0, hl0, hl0'⟩ : ∃ l0, lanes[0]? = some l0 ∧ l0.length = L :=
    ⟨lanes[0], List.getElem?_eq_getElem hpos, hl _ (List.getElem_mem _)⟩
  have hc : (cellMajor lanes).toList =
      (List.range L).flatMap fun e ↦ lanes.map fun l ↦ l.getD e 0 := by
    simp [cellMajor, hl0, hl0', List.getD_eq_getElem?_getD, Function.comp_def]
  have hf := getD_flatMap_range L (2 ^ k) (fun e ↦ lanes.map fun l ↦ l.getD e 0) (by simp [hn])
  refine ⟨by rw [← Array.length_toList, hc, hf.1], ?_⟩
  funext i
  rw [LeanVM.Prover.getD_toList, hc, hf.2, flat]
  have hu : i % 2 ^ k < lanes.length := by rw [hn]; exact Nat.mod_lt _ (Nat.two_pow_pos k)
  have hlane : (lanes.getD (i % 2 ^ k) []).length = L := by
    rw [List.getD_eq_getElem _ _ hu]; exact hl _ (List.getElem_mem _)
  split_ifs with hi
  · rw [List.getD_eq_getElem _ _ (by simpa using hu), List.getElem_map,
      List.getD_eq_getElem _ _ hu]
  · rw [List.getD_eq_default _ _ (by
      rw [hlane]; exact (Nat.le_div_iff_mul_le (Nat.two_pow_pos k)).mpr (by omega))]

/-! ## The lanes of a level -/

/-- Lane `u` of `messageLanes`: its main cells, `f u`, then its aux cells. -/
theorem messageLanes_getD {A : Type} [Zero A] (level : Level) (message : Array A)
    (f : ℕ → List A) (u : ℕ) (hu : u < 2 ^ level.fold) :
    (messageLanes level message f).getD u [] =
      (List.range (2 ^ level.mainVars)).map (fun row ↦ message.getD (level.messageIndex u row) 0) ++
        f u ++ (List.range level.auxLen).map
          fun h ↦ message.getD (level.messageIndex u (2 ^ level.mainVars + h)) 0 := by
  rw [messageLanes, List.getD_eq_getElem _ _ (by simpa using hu)]
  simp

/-- `messageLanes` has `2^(ℓ_i)` lanes. -/
theorem length_messageLanes {A : Type} [Zero A] (level : Level) (message : Array A)
    (f : ℕ → List A) : (messageLanes level message f).length = 2 ^ level.fold := by
  simp [messageLanes]

private theorem getD_messageLanes_of_le {A : Type} [Zero A] (level : Level) (message : Array A)
    (f : ℕ → List A) (u : ℕ) (hu : 2 ^ level.fold ≤ u) :
    (messageLanes level message f).getD u [] = [] :=
  List.getD_eq_default _ _ (by rw [length_messageLanes]; exact hu)

/-- Each `σ_t` of a level's mask coefficients has `p_i` cells. -/
theorem SigmaShape.length_getD {A : Type} {level : Level} {sigma : List (List A)}
    (h : SigmaShape level sigma) (t : ℕ) (ht : t ≤ level.fold) :
    (sigma.getD t []).length = level.maskLen := by
  rw [List.getD_eq_getElem _ _ (by rw [h.1]; omega)]
  exact h.2 _ (List.getElem_mem _)

private theorem foldl_zipWith_spec (sigma : List (List E)) (p : ℕ) (P : ℕ → Bool) (n : ℕ)
    (hs : ∀ t < n, (sigma.getD t []).length = p) (x : List E) (hx : x.length = p) :
    (((List.range n).filter P).foldl
        (fun mask t ↦ List.zipWith (· + ·) mask (sigma.getD t [])) x).length = p ∧
      ∀ c, (((List.range n).filter P).foldl
          (fun mask t ↦ List.zipWith (· + ·) mask (sigma.getD t [])) x).getD c 0 =
        x.getD c 0 + ∑ t ∈ Finset.range n, if P t then (sigma.getD t []).getD c 0 else 0 := by
  induction n with
  | zero => simp [hx]
  | succ n ih =>
    have ih := ih fun t ht ↦ hs t (by omega)
    rw [List.range_succ, List.filter_append, List.foldl_append]
    by_cases hP : P n
    · rw [List.filter_singleton, hP, Bool.cond_true, List.foldl_cons, List.foldl_nil]
      refine ⟨by rw [List.length_zipWith, ih.1, hs n (by omega), min_self], fun c ↦ ?_⟩
      rw [getD_zipWith_add _ _ (by rw [ih.1, hs n (by omega)]), ih.2, Finset.sum_range_succ,
        hP, ite_eq_left rfl, add_assoc]
    · rw [List.filter_singleton, Bool.not_eq_true _ |>.mp hP, Bool.cond_false, List.foldl_nil]
      refine ⟨ih.1, fun c ↦ ?_⟩
      rw [ih.2, Finset.sum_range_succ, Bool.not_eq_true _ |>.mp hP]
      simp

/-- **The mask cells of lane `u`** are the values of the mask polynomials at `u` (`maskTable`). -/
theorem laneMask_spec (k u : ℕ) (hu : u < 2 ^ k) (sigma : List (List E)) (p : ℕ)
    (hs : ∀ t ≤ k, (sigma.getD t []).length = p) :
    (laneMask k u sigma).length = p ∧
      ∀ c, (laneMask k u sigma).getD c 0 = maskTable k (fun t ↦ (sigma.getD t []).getD c 0) u := by
  have h := foldl_zipWith_spec sigma p (fun t ↦ u >>> t == 2 ^ (k - t) - 1) k
    (fun t ht ↦ hs t ht.le) (sigma.getD k []) (hs k le_rfl)
  refine ⟨h.1, fun c ↦ ?_⟩
  rw [laneMask, h.2, maskTable, Finset.sum_range_succ, maskSelect_self k u hu, mul_one, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp [maskSelect, beq_iff_eq]

/-- `Pσ e u`: cell `e` of lane `u` of a level with the mask coefficients `σ`. -/
private def laneCell (level : Level) (message : Array E) (seeds sigma : List (List E)) (e u : ℕ) :
    E :=
  ((levelLanes level message ⟨seeds, sigma⟩).getD u []).getD e 0

private theorem levelLanes_split (level : Level) (message : Array E) (seeds : List (List E))
    (hseeds : SeedShape level seeds) (u : ℕ) (hu : u < 2 ^ level.fold) :
    ∃ X Y : List E, X.length = 2 ^ level.mainVars + level.seedLen ∧ Y.length = level.auxLen ∧
      ∀ sigma : List (List E),
        (levelLanes level message ⟨seeds, sigma⟩).getD u [] =
          X ++ laneMask level.fold u sigma ++ Y :=
  ⟨(List.range (2 ^ level.mainVars)).map (fun row ↦ message.getD (level.messageIndex u row) 0) ++
      seeds.getD u [], (List.range level.auxLen).map
        fun h ↦ message.getD (level.messageIndex u (2 ^ level.mainVars + h)) 0,
    by rw [List.length_append, List.length_map, List.length_range, hseeds u hu], by simp,
    fun sigma ↦ by
    rw [levelLanes, messageLanes_getD _ _ _ _ hu, List.append_assoc _ (seeds.getD u [])]⟩

/-- A level has `2^(ℓ_i)` lanes. -/
theorem length_levelLanes (level : Level) (message : Array E)
    (seeds sigma : List (List E)) :
    (levelLanes level message ⟨seeds, sigma⟩).length = 2 ^ level.fold :=
  length_messageLanes _ _ _

/-- A lane of a level has `laneLen` cells. -/
theorem levelLanes_lane_length (level : Level) (message : Array E)
    (seeds sigma : List (List E)) (hseeds : SeedShape level seeds)
    (hsigma : SigmaShape level sigma) :
    ∀ l ∈ levelLanes level message ⟨seeds, sigma⟩, l.length = level.laneLen := by
  intro l hl
  obtain ⟨u, hu, rfl⟩ : ∃ u < 2 ^ level.fold,
      (levelLanes level message ⟨seeds, sigma⟩).getD u [] = l := by
    obtain ⟨u, hu, h⟩ := List.getElem_of_mem hl
    exact ⟨u, by rwa [length_levelLanes] at hu, by rw [List.getD_eq_getElem _ _ hu, h]⟩
  obtain ⟨X, Y, hX, hY, h⟩ := levelLanes_split level message seeds hseeds u hu
  rw [h, List.length_append, List.length_append, hX, hY,
    (laneMask_spec _ u hu sigma _ hsigma.length_getD).1]
  simp only [Level.laneLen, Level.seedMaskAuxLen, Level.seedMaskLen]
  omega

private theorem laneCell_mask (level : Level) (message : Array E) (seeds sigma : List (List E))
    (hseeds : SeedShape level seeds) (hsigma : SigmaShape level sigma) (c : ℕ)
    (hc : c < level.maskLen) :
    laneCell level message seeds sigma (2 ^ level.mainVars + level.seedLen + c) =
      maskTable level.fold fun t ↦ (sigma.getD t []).getD c 0 := by
  funext u
  by_cases hu : u < 2 ^ level.fold
  · obtain ⟨X, Y, hX, hY, h⟩ := levelLanes_split level message seeds hseeds u hu
    have hM := laneMask_spec _ u hu sigma _ hsigma.length_getD
    rw [laneCell, h sigma, getD_three, hX, hM.1, ite_eq_right (by omega), ite_eq_left (by omega),
      Nat.add_sub_cancel_left, hM.2]
  · rw [laneCell, levelLanes, getD_messageLanes_of_le _ _ _ _ (by omega), List.getD_nil, maskTable]
    exact (Finset.sum_eq_zero fun t ht ↦ by
      rw [maskSelect_of_le _ _ _ (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)) (by omega),
        mul_zero]).symm

private theorem laneCell_other (level : Level) (message : Array E) (seeds sigma tau : List (List E))
    (hseeds : SeedShape level seeds) (hsigma : SigmaShape level sigma)
    (htau : SigmaShape level tau) (e : ℕ)
    (he : e < 2 ^ level.mainVars + level.seedLen ∨
      2 ^ level.mainVars + level.seedLen + level.maskLen ≤ e) :
    laneCell level message seeds sigma e = laneCell level message seeds tau e := by
  funext u
  by_cases hu : u < 2 ^ level.fold
  · obtain ⟨X, Y, hX, hY, h⟩ := levelLanes_split level message seeds hseeds u hu
    rw [laneCell, laneCell, h sigma, h tau, getD_three, getD_three,
      (laneMask_spec _ u hu sigma _ hsigma.length_getD).1,
      (laneMask_spec _ u hu tau _ htau.length_getD).1, hX]
    split_ifs <;> first | rfl | (exfalso; omega)
  · rw [laneCell, laneCell, levelLanes, levelLanes, getD_messageLanes_of_le _ _ _ _ (by omega),
      getD_messageLanes_of_le _ _ _ _ (by omega)]

/-! ## The weights of a level -/

/-- The lane weights of a level are `2^(ℓ_i)` lists. -/
theorem laneWeights_length (level : Level) (message : List E) :
    (laneWeights level message).length = 2 ^ level.fold :=
  length_messageLanes _ _ _

/-- A lane weight of a level has `laneLen` cells. -/
theorem laneWeights_lane_length (level : Level) (message : List E) :
    ∀ l ∈ laneWeights level message, l.length = level.laneLen := by
  intro l hl
  obtain ⟨u, hu, h⟩ := List.getElem_of_mem hl
  rw [laneWeights_length] at hu
  rw [← h, ← List.getD_eq_getElem _ [] , laneWeights, messageLanes_getD _ _ _ _ hu]
  simp only [List.length_append, List.length_map, List.length_range, List.length_replicate,
    Level.laneLen, Level.seedMaskAuxLen, Level.seedMaskLen]
  omega

private theorem laneWeights_mask (level : Level) (message : List E) (c : ℕ)
    (hc : c < level.maskLen) (u : ℕ) :
    ((laneWeights level message).getD u []).getD (2 ^ level.mainVars + level.seedLen + c) 0 =
      0 := by
  by_cases hu : u < 2 ^ level.fold
  · rw [laneWeights, messageLanes_getD _ _ _ _ hu, getD_three]
    simp only [List.length_map, List.length_range, List.length_replicate]
    have h1 : 2 ^ level.mainVars + level.seedLen + c - 2 ^ level.mainVars < level.seedMaskLen := by
      simp only [Level.seedMaskLen]; omega
    rw [ite_eq_right (by omega), ite_eq_left (by omega),
      List.getD_eq_getElem _ _ (by rw [List.length_replicate]; exact h1), List.getElem_replicate]
  · rw [laneWeights, getD_messageLanes_of_le _ _ _ _ (by omega), List.getD_nil]

/-! ## The mask weight -/

private theorem eOfNat_bit (u l : ℕ) : eOfNat ((u >>> l) % 2) = ((u / 2 ^ l % 2 : ℕ) : E) := by
  rw [Nat.shiftRight_eq_div_pow]
  rcases Nat.mod_two_eq_zero_or_one (u / 2 ^ l) with h | h <;> rw [h]
  · unfold eOfNat
    rw [show K.ofBits 0 = 0 by decide +kernel, Nat.cast_zero]
    exact E.ext_c (by simp) (by simp) (by simp)
  · unfold eOfNat
    rw [show K.ofBits 1 = 1 by decide +kernel, Nat.cast_one]
    exact E.ext_c (by simp) (by simp) (by simp)

private theorem sumE_selectorPoint (k u : ℕ) (hu : u < 2 ^ k) :
    sumE (selectorPoint u k) = parityTable k 0 u := by
  rw [selectorPoint, sumE_map_range, parityTable, ite_eq_left hu, zero_add]
  exact Finset.sum_congr rfl fun l _ ↦ eOfNat_bit u l

private theorem generators_take_length (h : ℕ) (hh : h ≤ 3) : (generators.take h).length = h := by
  simp [generators]; omega

private theorem maskWeight_getD (p : ℕ) (hp : p = 2 ∨ p = 6) (s : E) (c : ℕ) (hc : c < p / 2) :
    (maskWeight p s).getD c 0 = generators.getD c 0 ∧
      (maskWeight p s).getD (p / 2 + c) 0 = generators.getD c 0 * s := by
  have hl := generators_take_length (p / 2) (by omega)
  rw [maskWeight]
  constructor
  · rw [List.getD_append _ _ _ _ (by omega), List.getD_eq_getElem?_getD, List.getElem?_take,
      ite_eq_left hc, ← List.getD_eq_getElem?_getD]
  · rw [List.getD_append_right _ _ _ _ (by omega), hl, Nat.add_sub_cancel_left,
      List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_take, ite_eq_left hc,
      List.getD_eq_getElem?_getD]
    cases generators[c]? <;> simp

/-- The mask weight has `p_i` cells. -/
theorem length_maskWeight (p : ℕ) (hp : p = 2 ∨ p = 6) (s : E) :
    (maskWeight p s).length = p := by
  rw [maskWeight, List.length_append, List.length_map, generators_take_length _ (by omega)]
  omega

/-! ## The messages of a level's rounds -/

/-- An entry of two lists of one length combined by a function that fixes zero. -/
theorem getD_zipWith_fun (f : E → E → E) (hf : f 0 0 = 0) (a b : List E)
    (h : a.length = b.length) (c : ℕ) :
    (List.zipWith f a b).getD c 0 = f (a.getD c 0) (b.getD c 0) := by
  induction a generalizing b c with
  | nil => cases b <;> simp_all
  | cons x a ih =>
    cases b with
    | nil => simp at h
    | cons y b =>
      cases c with
      | zero => simp
      | succ c =>
        rw [List.zipWith_cons_cons, List.getD_cons_succ, List.getD_cons_succ, List.getD_cons_succ,
          ih b (by simpa using h) c]

/-- Entry `u` of a map over the lanes with their indices. -/
theorem getD_map_zipIdx (l : List (List E)) (F : List E × ℕ → List E) (u : ℕ)
    (hu : u < l.length) : (l.zipIdx.map F).getD u [] = F (l.getD u [], u) := by
  rw [List.getD_eq_getElem _ _ (by simpa using hu), List.getElem_map, List.getElem_zipIdx,
    List.getD_eq_getElem _ _ hu, zero_add]

/-- A map over the lanes with their indices, as a map over the indices. -/
theorem map_zipIdx_eq (l : List (List E)) (F : List E × ℕ → E) :
    l.zipIdx.map F = (List.range l.length).map fun u ↦ F (l.getD u [], u) := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  rw [List.getElem_map, List.getElem_map, List.getElem_zipIdx, List.getElem_range,
    List.getD_eq_getElem _ _ (by simpa using h1), zero_add]

/-- The scalars of a level's rounds: the mask sum, then those of the fold rounds on the weights
`ε W_u + sl_U(u, m)` and the lanes. -/
theorem sumcheckRounds_unfold (level : Level) (lanes : List (List E))
    (weightsOf : E → List (List E)) (epsilon : E) (alphas : List E) :
    sendsWith (Prover.sumcheckRounds level lanes weightsOf) (epsilon :: alphas) =
      sumE (lanes.zipIdx.map fun (lane, u) ↦ dot (laneMaskWeight level u)
        ((lane.drop (2 ^ level.mainVars + level.seedLen)).take level.maskLen)) ::
      sendsWith (foldRoundsA level.fold
        (cellMajor ((weightsOf epsilon).zipIdx.map fun (weight, u) ↦
          List.zipWith (fun claimWeight maskEntry ↦ epsilon * claimWeight + maskEntry) weight
            (List.replicate (2 ^ level.mainVars + level.seedLen) 0 ++ laneMaskWeight level u ++
              List.replicate level.auxLen 0)))
        (cellMajor lanes)) alphas := rfl

/-- The mask weight on cell `e` of lane `u`, zero from `2^k` on. -/
private def maskCellWeight (level : Level) (e u : ℕ) : E :=
  if u < 2 ^ level.fold then
    (List.replicate (2 ^ level.mainVars + level.seedLen) 0 ++ laneMaskWeight level u ++
      List.replicate level.auxLen 0).getD e 0
  else 0

private theorem maskCellWeight_other (level : Level) (h : level.maskLen = 2 ∨ level.maskLen = 6)
    (e : ℕ) (he : e < 2 ^ level.mainVars + level.seedLen ∨
      2 ^ level.mainVars + level.seedLen + level.maskLen ≤ e) :
    maskCellWeight level e = fun _ ↦ 0 := by
  funext u
  unfold maskCellWeight
  split_ifs with hu
  · have hl : (laneMaskWeight level u).length = level.maskLen := by
      rw [laneMaskWeight, length_maskWeight _ h]
    rw [getD_three, List.length_replicate, hl]
    split_ifs with h1 h2
    · rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split_ifs; rfl
    · exact absurd h2 (by omega)
    · rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split_ifs <;> rfl
  · rfl

private theorem maskCellWeight_const (level : Level) (h : level.maskLen = 2 ∨ level.maskLen = 6)
    (x : ℕ) (hx : x < level.maskLen / 2) :
    maskCellWeight level (2 ^ level.mainVars + level.seedLen + x) =
      constTable level.fold (generators.getD x 0) := by
  funext u
  unfold maskCellWeight constTable
  split_ifs with hu
  · have hw := maskWeight_getD level.maskLen h (sumE (selectorPoint u level.fold)) x hx
    rw [laneMaskWeight, List.append_assoc,
      List.getD_append_right _ _ _ _ (by simp), List.length_replicate, Nat.add_sub_cancel_left,
      List.getD_append _ _ _ _ (by rw [length_maskWeight _ h]; omega), hw.1]
  · rfl

private theorem maskCellWeight_parity (level : Level) (h : level.maskLen = 2 ∨ level.maskLen = 6)
    (x : ℕ) (hx : x < level.maskLen / 2) :
    maskCellWeight level (2 ^ level.mainVars + level.seedLen + (level.maskLen / 2 + x)) =
      fun u ↦ generators.getD x 0 * parityTable level.fold 0 u := by
  funext u
  unfold maskCellWeight
  split_ifs with hu
  · have hw := maskWeight_getD level.maskLen h (sumE (selectorPoint u level.fold)) x hx
    rw [laneMaskWeight, List.append_assoc,
      List.getD_append_right _ _ _ _ (by simp), List.length_replicate, Nat.add_sub_cancel_left,
      List.getD_append _ _ _ _ (by rw [length_maskWeight _ h]; omega), hw.2,
      sumE_selectorPoint _ _ hu]
  · rw [parityTable, ite_eq_right hu, mul_zero]

/-- **The messages of a level's rounds** on the lanes with the mask coefficients `σ`: the mask sum,
then the rounds, the claim weights' part `ε` times the rounds of the weights on the lanes with
`σ = 0`, the masks' part `Φ_α`'s. -/
private theorem sends_formula (level : Level) (hmask : level.maskLen = 2 ∨ level.maskLen = 6)
    (message : Array E) (seeds sigma : List (List E)) (hseeds : SeedShape level seeds)
    (hsigma : SigmaShape level sigma) (claimWeight : E → List E) (epsilon : E) (alphas : List E)
    (halphas : alphas.length = level.fold) :
    sendsWith (Prover.sumcheckRounds level (levelLanes level message ⟨seeds, sigma⟩)
        fun e ↦ laneWeights level (claimWeight e)) (epsilon :: alphas) =
      maskSum level.fold (sigmaCombo (level.maskLen / 2) sigma 0)
          (sigmaCombo (level.maskLen / 2) sigma (level.maskLen / 2)) ::
        pairs level.fold fun m c ↦
          epsilon * roundValue level.laneLen level.fold (alphas.getD · 0)
            (flat level.fold fun e u ↦
              ((laneWeights level (claimWeight epsilon)).getD u []).getD e 0)
            (flat level.fold (laneCell level message seeds (zeroSigma level))) m c +
          maskRound level.fold (alphas.getD · 0) (sigmaCombo (level.maskLen / 2) sigma 0)
            (sigmaCombo (level.maskLen / 2) sigma (level.maskLen / 2)) m c := by
  rw [sumcheckRounds_unfold]
  have hL : level.laneLen = 2 ^ level.mainVars + level.seedLen +
      (level.maskLen / 2 + level.maskLen / 2) + level.auxLen := by
    simp only [Level.laneLen, Level.seedMaskAuxLen, Level.seedMaskLen]; omega
  have hzero : SigmaShape level (zeroSigma (A := E) level) :=
    ⟨by simp [zeroSigma], fun s hs ↦ by
      simp only [zeroSigma, List.mem_replicate] at hs; rw [hs.2, List.length_replicate]⟩
  have hLWlen : (laneWeights level (claimWeight epsilon)).length = 2 ^ level.fold :=
    laneWeights_length _ _
  have hLWl : ∀ u < 2 ^ level.fold,
      ((laneWeights level (claimWeight epsilon)).getD u []).length = level.laneLen := by
    intro u hu
    rw [List.getD_eq_getElem _ _ (by rw [hLWlen]; exact hu)]
    exact laneWeights_lane_length _ _ _ (List.getElem_mem _)
  have hpad : ∀ u, (List.replicate (2 ^ level.mainVars + level.seedLen) 0 ++
      laneMaskWeight level u ++ List.replicate level.auxLen 0).length = level.laneLen := by
    intro u
    rw [List.length_append, List.length_append, List.length_replicate, List.length_replicate,
      laneMaskWeight, length_maskWeight _ hmask, hL]
    omega
  generalize hW : (laneWeights level (claimWeight epsilon)).zipIdx.map (fun (weight, u) ↦
    List.zipWith (fun claimWeight maskEntry ↦ epsilon * claimWeight + maskEntry) weight
      (List.replicate (2 ^ level.mainVars + level.seedLen) 0 ++ laneMaskWeight level u ++
        List.replicate level.auxLen 0)) = Wts
  have hWlane : ∀ u < 2 ^ level.fold, Wts.getD u [] = List.zipWith
      (fun claimWeight maskEntry ↦ epsilon * claimWeight + maskEntry)
      ((laneWeights level (claimWeight epsilon)).getD u [])
      (List.replicate (2 ^ level.mainVars + level.seedLen) 0 ++ laneMaskWeight level u ++
        List.replicate level.auxLen 0) :=
    fun u hu ↦ by rw [← hW, getD_map_zipIdx _ _ u (by rw [hLWlen]; exact hu)]
  have hWtslen : Wts.length = 2 ^ level.fold := by rw [← hW]; simp [hLWlen]
  have hWtsl : ∀ l ∈ Wts, l.length = level.laneLen := by
    intro l hl
    obtain ⟨u, hu, rfl⟩ := List.getElem_of_mem hl
    rw [← List.getD_eq_getElem Wts [] hu, hWlane u (by omega), List.length_zipWith,
      hLWl u (by omega), hpad, min_self]
  have hWentry : ∀ e u, (Wts.getD u []).getD e 0 =
      epsilon * ((laneWeights level (claimWeight epsilon)).getD u []).getD e 0 +
        maskCellWeight level e u := by
    intro e u
    by_cases hu : u < 2 ^ level.fold
    · rw [hWlane u hu, getD_zipWith_fun _ (by simp) _ _ (by rw [hLWl u hu, hpad]),
        maskCellWeight, ite_eq_left hu]
    · rw [List.getD_eq_default Wts [] (by omega),
        List.getD_eq_default (laneWeights level (claimWeight epsilon)) [] (by omega),
        maskCellWeight, ite_eq_right hu]
      simp
  have hcW := cellMajor_spec level.fold level.laneLen Wts hWtslen hWtsl
  have hcP := cellMajor_spec level.fold level.laneLen _
    (length_levelLanes level message seeds sigma)
    (levelLanes_lane_length level message seeds sigma hseeds hsigma)
  rw [sendsWith_foldRoundsA level.laneLen level.fold _ _ hcW.1 hcP.1 alphas halphas, hcW.2, hcP.2]
  have hflat : (flat level.fold fun e u ↦ (Wts.getD u []).getD e 0) = fun i ↦
      epsilon * flat level.fold
        (fun e u ↦ ((laneWeights level (claimWeight epsilon)).getD u []).getD e 0) i +
      flat level.fold (maskCellWeight level) i := by
    funext i; simp only [flat, hWentry]
  rw [hflat]
  refine congrArg₂ List.cons ?_ (pairs_congr _ _ _ fun m hm c ↦ ?_)
  · rw [map_zipIdx_eq, sumE_map_range, length_levelLanes]
    have hdot : ∀ u < 2 ^ level.fold, dot (laneMaskWeight level u)
        ((((levelLanes level message ⟨seeds, sigma⟩).getD u []).drop
          (2 ^ level.mainVars + level.seedLen)).take level.maskLen) =
        ∑ x ∈ Finset.range (level.maskLen / 2),
          (generators.getD x 0 * maskTable level.fold (fun t ↦ (sigma.getD t []).getD x 0) u +
            generators.getD x 0 * (parityTable level.fold 0 u *
              maskTable level.fold
                (fun t ↦ (sigma.getD t []).getD (level.maskLen / 2 + x) 0) u)) := by
      intro u hu
      obtain ⟨X, Y, hX, hY, hsplit⟩ := levelLanes_split level message seeds hseeds u hu
      have hM := laneMask_spec _ u hu sigma _ hsigma.length_getD
      rw [hsplit sigma, List.append_assoc, List.drop_left' hX, List.take_left' hM.1,
        dot_eq_sum _ _ level.maskLen (by rw [laneMaskWeight, length_maskWeight _ hmask]) hM.1,
        show Finset.range level.maskLen =
          Finset.range (level.maskLen / 2 + level.maskLen / 2) by congr 1; omega,
        Finset.sum_range_add, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hw := maskWeight_getD level.maskLen hmask (sumE (selectorPoint u level.fold)) x
        (Finset.mem_range.mp hx)
      rw [laneMaskWeight, hw.1, hw.2, hM.2, hM.2, sumE_selectorPoint _ _ hu]
      ring
    rw [Finset.sum_congr rfl fun u hu ↦ hdot u (Finset.mem_range.mp hu), Finset.sum_comm]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, sum_maskTable, sum_parity_maskTable,
      maskSum, sigmaCombo, zero_add, zero_mul]
    split_ifs
    · simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    · simp only [Finset.mul_sum, ← Finset.sum_add_distrib, add_zero]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · rw [roundValue_linear]
    have hWpart : roundValue level.laneLen level.fold (alphas.getD · 0)
        (flat level.fold fun e u ↦ ((laneWeights level (claimWeight epsilon)).getD u []).getD e 0)
        (flat level.fold (laneCell level message seeds sigma)) m c =
      roundValue level.laneLen level.fold (alphas.getD · 0)
        (flat level.fold fun e u ↦ ((laneWeights level (claimWeight epsilon)).getD u []).getD e 0)
        (flat level.fold (laneCell level message seeds (zeroSigma level))) m c := by
      rw [roundValue_flat _ _ _ _ _ m hm, roundValue_flat _ _ _ _ _ m hm]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      by_cases he : 2 ^ level.mainVars + level.seedLen ≤ e ∧
          e < 2 ^ level.mainVars + level.seedLen + level.maskLen
      · obtain ⟨c', rfl⟩ : ∃ c', e = 2 ^ level.mainVars + level.seedLen + c' :=
          ⟨e - (2 ^ level.mainVars + level.seedLen), by omega⟩
        have hz : (fun u ↦ ((laneWeights level (claimWeight epsilon)).getD u []).getD
            (2 ^ level.mainVars + level.seedLen + c') 0) = fun _ ↦ 0 :=
          funext (laneWeights_mask level _ c' (by omega))
        simp only [hz, roundValue_zero]
      · rw [laneCell_other level message seeds sigma (zeroSigma level) hseeds hsigma hzero e
          (by omega)]
    have hMpart : roundValue level.laneLen level.fold (alphas.getD · 0)
        (flat level.fold (maskCellWeight level))
        (flat level.fold (laneCell level message seeds sigma))
          m c =
        maskRound level.fold (alphas.getD · 0) (sigmaCombo (level.maskLen / 2) sigma 0)
          (sigmaCombo (level.maskLen / 2) sigma (level.maskLen / 2)) m c := by
      have hsmul : ∀ (x : E) (w p : ℕ → E),
          roundValue 1 level.fold (alphas.getD · 0) (fun u ↦ x * w u) p m c =
            x * roundValue 1 level.fold (alphas.getD · 0) w p m c := by
        intro x w p
        have := roundValue_linear 1 level.fold (alphas.getD · 0) x w (fun _ ↦ 0) p m c
        simp only [add_zero, roundValue_zero] at this
        exact this
      rw [roundValue_flat _ _ _ _ _ m hm, hL,
        Finset.sum_range_add _ (2 ^ level.mainVars + level.seedLen +
          (level.maskLen / 2 + level.maskLen / 2)) level.auxLen,
        Finset.sum_range_add _ (2 ^ level.mainVars + level.seedLen)
          (level.maskLen / 2 + level.maskLen / 2),
        Finset.sum_range_add _ (level.maskLen / 2) (level.maskLen / 2)]
      rw [Finset.sum_eq_zero fun e he ↦ by
          rw [maskCellWeight_other level hmask e (Or.inl (Finset.mem_range.mp he)),
            roundValue_zero],
        Finset.sum_eq_zero (s := Finset.range level.auxLen) fun x _ ↦ by
          rw [maskCellWeight_other level hmask _ (Or.inr (by omega)), roundValue_zero],
        zero_add, add_zero]
      have hA : ∑ x ∈ Finset.range (level.maskLen / 2), roundValue 1 level.fold (alphas.getD · 0)
          (maskCellWeight level (2 ^ level.mainVars + level.seedLen + x))
          (laneCell level message seeds sigma (2 ^ level.mainVars + level.seedLen + x)) m c =
          ∑ x ∈ Finset.range (level.maskLen / 2),
            (if c then 0 else generators.getD x 0 * (sigma.getD (m + 1) []).getD x 0) :=
        Finset.sum_congr rfl fun x hx ↦ by
          rw [maskCellWeight_const level hmask x (Finset.mem_range.mp hx),
            laneCell_mask level message seeds sigma hseeds hsigma x
              (by have := Finset.mem_range.mp hx; omega),
            roundValue_const_mask _ _ _ _ m hm]
      have hB : ∑ x ∈ Finset.range (level.maskLen / 2), roundValue 1 level.fold (alphas.getD · 0)
          (maskCellWeight level (2 ^ level.mainVars + level.seedLen + (level.maskLen / 2 + x)))
          (laneCell level message seeds sigma
            (2 ^ level.mainVars + level.seedLen + (level.maskLen / 2 + x))) m c =
          ∑ x ∈ Finset.range (level.maskLen / 2), generators.getD x 0 *
            (if c then ∑ t ∈ Finset.range (m + 1),
                (sigma.getD t []).getD (level.maskLen / 2 + x) 0 * gam (alphas.getD · 0) t m
              else (sigma.getD (m + 1) []).getD (level.maskLen / 2 + x) 0 *
                (∑ l ∈ Finset.range m, alphas.getD l 0 + ((level.fold - m - 1 : ℕ) : E)) +
                if m + 2 ≤ level.fold then (sigma.getD (m + 2) []).getD (level.maskLen / 2 + x) 0
                else 0) :=
        Finset.sum_congr rfl fun x hx ↦ by
          rw [maskCellWeight_parity level hmask x (Finset.mem_range.mp hx),
            laneCell_mask level message seeds sigma hseeds hsigma _
              (by have := Finset.mem_range.mp hx; omega),
            hsmul, roundValue_parity_mask _ _ _ m hm]
      rw [hA, hB]
      cases c
      · simp only [Bool.false_eq_true, ite_false, maskRound, sigmaCombo, zero_add]
        split_ifs
        · simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        · simp only [Finset.sum_mul, ← Finset.sum_add_distrib, add_zero]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
      · simp only [ite_true, Finset.sum_const_zero, zero_add, maskRound, sigmaCombo,
          Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    change epsilon * roundValue level.laneLen level.fold (alphas.getD · 0)
        (flat level.fold fun e u ↦ ((laneWeights level (claimWeight epsilon)).getD u []).getD e 0)
        (flat level.fold (laneCell level message seeds sigma)) m c +
      roundValue level.laneLen level.fold (alphas.getD · 0)
        (flat level.fold (maskCellWeight level))
        (flat level.fold (laneCell level message seeds sigma))
          m c = _
    rw [hWpart, hMpart]

/-! ## Mask coefficients -/

private theorem zeroSigma_cell {A : Type} [Zero A] (level : Level) (t i : ℕ) :
    ((zeroSigma (A := A) level).getD t []).getD i 0 = 0 := by
  unfold zeroSigma
  by_cases ht : t < level.fold + 1
  · rw [List.getD_eq_getElem
      (List.replicate (level.fold + 1) (List.replicate level.maskLen (0 : A))) []
      (by simpa using ht), List.getElem_replicate]
    by_cases hi : i < level.maskLen
    · rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_replicate]
    · exact List.getD_eq_default _ _ (by simp; omega)
  · rw [List.getD_eq_default
      (List.replicate (level.fold + 1) (List.replicate level.maskLen (0 : A))) [] (by simp; omega)]
    rfl

/-- The zero mask coefficients have the level's lengths. -/
theorem zeroSigma_shape {A : Type} [Zero A] (level : Level) :
    SigmaShape level (zeroSigma (A := A) level) :=
  ⟨by simp [zeroSigma], fun s hs ↦ by
    simp only [zeroSigma, List.mem_replicate] at hs; rw [hs.2, List.length_replicate]⟩

/-- The sum of two mask coefficients of a level has its lengths. -/
theorem addSigma_shape {A : Type} [Add A] (level : Level) (sigma tau : List (List A))
    (hsigma : SigmaShape level sigma) (htau : SigmaShape level tau) :
    SigmaShape level (addSigma sigma tau) := by
  unfold addSigma
  refine ⟨by rw [List.length_zipWith, hsigma.1, htau.1, min_self], fun s hs ↦ ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hs
  rw [List.getElem_zipWith, List.length_zipWith, hsigma.2 _ (List.getElem_mem _),
    htau.2 _ (List.getElem_mem _), min_self]

private theorem addSigma_cell {A : Type} [AddZeroClass A] (level : Level)
    (sigma tau : List (List A))
    (hsigma : SigmaShape level sigma) (htau : SigmaShape level tau) (t i : ℕ) :
    ((addSigma sigma tau).getD t []).getD i 0 =
      (sigma.getD t []).getD i 0 + (tau.getD t []).getD i 0 := by
  by_cases ht : t < level.fold + 1
  · have hs : t < sigma.length := by rw [hsigma.1]; omega
    have ht' : t < tau.length := by rw [htau.1]; omega
    rw [addSigma, List.getD_eq_getElem (List.zipWith (List.zipWith (· + ·)) sigma tau) []
        (by rw [List.length_zipWith, hsigma.1, htau.1, min_self]; omega),
      List.getElem_zipWith, List.getD_eq_getElem sigma [] (by rw [hsigma.1]; omega),
      List.getD_eq_getElem tau [] (by rw [htau.1]; omega)]
    have hl : sigma[t].length = tau[t].length := by
      rw [hsigma.2 _ (List.getElem_mem _), htau.2 _ (List.getElem_mem _)]
    generalize sigma[t] = a at hl ⊢
    generalize tau[t] = b at hl ⊢
    induction a generalizing b i with
    | nil => cases b <;> simp_all
    | cons x a ih =>
      cases b with
      | nil => simp at hl
      | cons y b =>
        cases i with
        | zero => simp
        | succ i =>
          rw [List.zipWith_cons_cons, List.getD_cons_succ, List.getD_cons_succ,
            List.getD_cons_succ, ih (b := b) (i := i) (by simpa using hl)]
  · rw [List.getD_eq_default (addSigma sigma tau) [] (by
        rw [addSigma, List.length_zipWith, hsigma.1, htau.1, min_self]; omega),
      List.getD_eq_default sigma [] (by rw [hsigma.1]; omega),
      List.getD_eq_default tau [] (by rw [htau.1]; omega)]
    simp

private theorem zipWith_add_assoc (a b c : List E) :
    List.zipWith (· + ·) (List.zipWith (· + ·) a b) c =
      List.zipWith (· + ·) a (List.zipWith (· + ·) b c) := by
  induction a generalizing b c with
  | nil => simp
  | cons x a ih => cases b <;> cases c <;> simp [ih, add_assoc]

/-- With two mask cells, the masks' part is `Φ_α` of `σ_t = (a_t, b_t)`. -/
theorem maskMessages_two (level : Level) (h : level.maskLen = 2) (alphas : List E)
    (sigma : List (List E)) :
    maskMessages level alphas sigma = phi level.fold (alphas.getD · 0)
      (fun t ↦ (sigma.getD t []).getD 0 0) (fun t ↦ (sigma.getD t []).getD 1 0) := by
  rw [maskMessages, h]
  refine phi_congr _ _ _ _ _ _ (fun t _ ↦ ?_) (fun t _ ↦ ?_) <;>
    simp [sigmaCombo, generators, ← E.one_def]

/-- **The messages of a level's rounds**: on the lanes with the mask coefficients `σ`, the
messages with `σ = 0`, plus `Φ_α` of `σ` (`maskMessages`), for the claim weights of a level
(`laneWeights`, zero on the mask cells) and `ℓ_i` fold challenges. -/
theorem sendsWith_sumcheckRounds (level : Level) (hmask : level.maskLen = 2 ∨ level.maskLen = 6)
    (message : Array E) (seeds sigma : List (List E)) (hseeds : SeedShape level seeds)
    (hsigma : SigmaShape level sigma) (claimWeight : E → List E) (epsilon : E) (alphas : List E)
    (halphas : alphas.length = level.fold) :
    sendsWith (Prover.sumcheckRounds level (levelLanes level message ⟨seeds, sigma⟩)
        fun e ↦ laneWeights level (claimWeight e)) (epsilon :: alphas) =
      List.zipWith (· + ·)
        (sendsWith (Prover.sumcheckRounds level (levelLanes level message ⟨seeds, zeroSigma level⟩)
          fun e ↦ laneWeights level (claimWeight e)) (epsilon :: alphas))
        (maskMessages level alphas sigma) := by
  rw [sends_formula level hmask message seeds sigma hseeds hsigma claimWeight epsilon alphas
      halphas,
    sends_formula level hmask message seeds (zeroSigma level) hseeds (zeroSigma_shape level)
      claimWeight epsilon alphas halphas]
  have hz : ∀ off, sigmaCombo (level.maskLen / 2) (zeroSigma level) off = fun _ ↦ 0 := by
    intro off; funext t; simp only [sigmaCombo, zeroSigma_cell, mul_zero, Finset.sum_const_zero]
  rw [hz, hz, maskMessages, phi, List.zipWith_cons_cons, zipWith_pairs]
  refine congrArg₂ List.cons (by simp [maskSum]) (pairs_congr _ _ _ fun m _ c ↦ ?_)
  cases c <;> simp [maskRound]

/-! ## Level `0`: the lanes in `K` -/

private theorem ofK_add (a b : K) : ofK (a + b) = ofK a + ofK b :=
  E.ext_c (by simp) (by simp) (by simp)

private theorem ofK_zero : ofK 0 = 0 := E.ext_c (by simp) (by simp) (by simp)

/-- Entry `t` of lists mapped cell by cell. -/
theorem getD_map_list {α β : Type} (f : α → β) (l : List (List α)) (t : ℕ) :
    (l.map (·.map f)).getD t [] = (l.getD t []).map f := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[t]? <;> simp

private theorem getD_map_ofK (l : List K) (i : ℕ) : (l.map ofK).getD i 0 = ofK (l.getD i 0) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[i]? <;> simp

private theorem arrayGetD_map_ofK (message : Array K) (i : ℕ) :
    (message.map ofK).getD i 0 = ofK (message.getD i 0) := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map]
  cases message[i]? <;> simp

/-- The mask of a lane in `K`, read in `E`. -/
theorem laneMask_map_ofK (k u : ℕ) (sigma : List (List K)) :
    (laneMask k u sigma).map ofK = laneMask k u (sigma.map (·.map ofK)) := by
  unfold laneMask
  simp only [getD_map_list]
  generalize (List.range k).filter _ = ts
  generalize sigma.getD k [] = x
  induction ts generalizing x with
  | nil => rfl
  | cons t ts ih =>
    rw [List.foldl_cons, List.foldl_cons, ih, List.map_zipWith, List.zipWith_map]
    congr 2
    funext a b
    exact ofK_add a b

/-- The lanes of a level in `K`, read in `E`, are the lanes of the message and the coins read in `E`. -/
theorem levelLanes_map_ofK (level : Level) (message : Array K)
    (seeds sigma : List (List K)) :
    (levelLanes level message ⟨seeds, sigma⟩).map (·.map ofK) =
      levelLanes level (message.map ofK) ⟨seeds.map (·.map ofK), sigma.map (·.map ofK)⟩ := by
  simp only [levelLanes, messageLanes, List.map_map]
  apply List.map_congr_left
  intro u _
  simp only [Function.comp_def, List.map_append, List.map_map, arrayGetD_map_ofK, getD_map_list,
    laneMask_map_ofK]

private theorem zeroSigma_map_ofK (level : Level) :
    (zeroSigma (A := K) level).map (·.map ofK) = zeroSigma level := by
  simp [zeroSigma, List.map_replicate]

private theorem maskMessages_ofK (level : Level) (h : level.maskLen = 6) (alphas : List E)
    (sigma : List (List K)) :
    maskMessages level alphas (sigma.map (·.map ofK)) = maskMessagesK level alphas sigma := by
  have hg : ∀ x0 x1 x2 : K, generators.getD 0 0 * ofK x0 + generators.getD 1 0 * ofK x1 +
      generators.getD 2 0 * ofK x2 = E.ofLimbs x0 x1 x2 := by
    intro x0 x1 x2
    apply E.ext_c <;> simp [generators, E.mul_def]
  rw [maskMessages, maskMessagesK, h]
  refine phi_congr _ _ _ _ _ _ (fun t _ ↦ ?_) (fun t _ ↦ ?_) <;>
    simp only [sigmaCombo, show 6 / 2 = 3 from rfl, Finset.sum_range_succ, Finset.sum_range_zero,
      zero_add, add_zero, getD_map_list, getD_map_ofK, hg]

/-- **The messages of level `0`'s rounds**, its lanes in `K`: the messages with `σ = 0`, plus
`Φ_α` of `σ` (`maskMessagesK`). -/
theorem sendsWith_sumcheckRounds_first (level : Level) (hmask : level.maskLen = 6)
    (message : Array K) (seeds sigma : List (List K)) (hseeds : SeedShape level seeds)
    (hsigma : SigmaShape level sigma) (claimWeight : E → List E) (epsilon : E) (alphas : List E)
    (halphas : alphas.length = level.fold) :
    sendsWith (Prover.sumcheckRounds level
        ((levelLanes level message ⟨seeds, sigma⟩).map (·.map ofK))
        fun e ↦ laneWeights level (claimWeight e)) (epsilon :: alphas) =
      List.zipWith (· + ·)
        (sendsWith (Prover.sumcheckRounds level
          ((levelLanes level message ⟨seeds, zeroSigma level⟩).map (·.map ofK))
          fun e ↦ laneWeights level (claimWeight e)) (epsilon :: alphas))
        (maskMessagesK level alphas sigma) := by
  have hshape : ∀ tau : List (List K), SigmaShape level tau →
      SigmaShape level (tau.map (·.map ofK)) := fun tau h ↦
    ⟨by rw [List.length_map, h.1], fun s hs ↦ by
      obtain ⟨s', hs', rfl⟩ := List.mem_map.mp hs; rw [List.length_map, h.2 _ hs']⟩
  have hseeds' : SeedShape level (seeds.map (·.map ofK)) := fun u hu ↦ by
    rw [getD_map_list, List.length_map, hseeds u hu]
  rw [levelLanes_map_ofK, levelLanes_map_ofK, zeroSigma_map_ofK,
    sendsWith_sumcheckRounds level (Or.inr hmask) _ _ _ hseeds' (hshape sigma hsigma) claimWeight
      epsilon alphas halphas,
    maskMessages_ofK level hmask]

/-- **The masks' part takes every value**, for mask coefficients in `E` with two cells. -/
theorem maskMessages_surjective (level : Level) (hmask : level.maskLen = 2) (alphas : List E)
    (target : List E) (htarget : target.length = 2 * level.fold + 1) :
    ∃ sigma : List (List E), SigmaShape level sigma ∧ maskMessages level alphas sigma = target := by
  obtain ⟨a, b, hab⟩ := phi_surjective level.fold (alphas.getD · 0) target htarget
  refine ⟨(List.range (level.fold + 1)).map fun t ↦ [a t, b t], ⟨by simp, fun s hs ↦ ?_⟩, ?_⟩
  · obtain ⟨t, _, rfl⟩ := List.mem_map.mp hs; simp [hmask]
  · rw [maskMessages_two level hmask, ← hab]
    refine phi_congr _ _ _ _ _ _ (fun t ht ↦ ?_) (fun t ht ↦ ?_) <;>
      simp [List.getD_eq_getElem?_getD, Nat.lt_succ_of_le ht]

/-- **Level `0`'s masks' part takes every value**, for mask coefficients in `K` with six cells. -/
theorem maskMessagesK_surjective (level : Level) (hmask : level.maskLen = 6) (alphas : List E)
    (target : List E) (htarget : target.length = 2 * level.fold + 1) :
    ∃ sigma : List (List K), SigmaShape level sigma ∧
      maskMessagesK level alphas sigma = target := by
  obtain ⟨a, b, hab⟩ := phi_surjective level.fold (alphas.getD · 0) target htarget
  refine ⟨(List.range (level.fold + 1)).map fun t ↦
      [(a t).c0, (a t).c1, (a t).c2, (b t).c0, (b t).c1, (b t).c2], ⟨by simp, fun s hs ↦ ?_⟩, ?_⟩
  · obtain ⟨t, _, rfl⟩ := List.mem_map.mp hs; simp [hmask]
  · rw [maskMessagesK, ← hab]
    refine phi_congr _ _ _ _ _ _ (fun t ht ↦ ?_) (fun t ht ↦ ?_) <;>
      exact E.ext_c (by simp [List.getD_eq_getElem?_getD, Nat.lt_succ_of_le ht])
        (by simp [List.getD_eq_getElem?_getD, Nat.lt_succ_of_le ht])
        (by simp [List.getD_eq_getElem?_getD, Nat.lt_succ_of_le ht])

/-- **The shift of a level's masks**: for `ℓ_i` fold challenges and every target of `2ℓ_i + 1`
scalars, there are mask coefficients `δσ` in `E` that add exactly the target to the messages of
the rounds, whatever the message, the seeds, the mask coefficients `σ`, `ε` and the claim
weights. -/
theorem exists_mask_shift (level : Level) (hmask : level.maskLen = 2) (alphas : List E)
    (halphas : alphas.length = level.fold) (target : List E)
    (htarget : target.length = 2 * level.fold + 1) :
    ∃ delta : List (List E), SigmaShape level delta ∧
      ∀ (message : Array E) (seeds sigma : List (List E)), SeedShape level seeds →
        SigmaShape level sigma → ∀ (claimWeight : E → List E) (epsilon : E),
        sendsWith (Prover.sumcheckRounds level
            (levelLanes level message ⟨seeds, addSigma sigma delta⟩)
            fun e ↦ laneWeights level (claimWeight e)) (epsilon :: alphas) =
          List.zipWith (· + ·)
            (sendsWith (Prover.sumcheckRounds level (levelLanes level message ⟨seeds, sigma⟩)
              fun e ↦ laneWeights level (claimWeight e)) (epsilon :: alphas))
            target := by
  obtain ⟨delta, hdelta, hd⟩ := maskMessages_surjective level hmask alphas target htarget
  refine ⟨delta, hdelta, fun message seeds sigma hseeds hsigma claimWeight epsilon ↦ ?_⟩
  rw [sendsWith_sumcheckRounds level (Or.inl hmask) message seeds _ hseeds
      (addSigma_shape level sigma delta hsigma hdelta) claimWeight epsilon alphas halphas,
    sendsWith_sumcheckRounds level (Or.inl hmask) message seeds sigma hseeds hsigma claimWeight
      epsilon alphas halphas, zipWith_add_assoc, ← hd]
  congr 1
  rw [maskMessages_two level hmask, maskMessages_two level hmask, maskMessages_two level hmask,
    ← phi_add]
  exact phi_congr _ _ _ _ _ _ (fun t _ ↦ addSigma_cell level sigma delta hsigma hdelta t 0)
    (fun t _ ↦ addSigma_cell level sigma delta hsigma hdelta t 1)

/-- **The shift of level `0`'s masks**, with `δσ` in `K`: as `exists_mask_shift`, on the lanes of
the words in `K`. -/
theorem exists_mask_shift_first (level : Level) (hmask : level.maskLen = 6) (alphas : List E)
    (halphas : alphas.length = level.fold) (target : List E)
    (htarget : target.length = 2 * level.fold + 1) :
    ∃ delta : List (List K), SigmaShape level delta ∧
      ∀ (message : Array K) (seeds sigma : List (List K)), SeedShape level seeds →
        SigmaShape level sigma → ∀ (claimWeight : E → List E) (epsilon : E),
        sendsWith (Prover.sumcheckRounds level
            ((levelLanes level message ⟨seeds, addSigma sigma delta⟩).map (·.map ofK))
            fun e ↦ laneWeights level (claimWeight e)) (epsilon :: alphas) =
          List.zipWith (· + ·)
            (sendsWith (Prover.sumcheckRounds level
              ((levelLanes level message ⟨seeds, sigma⟩).map (·.map ofK))
              fun e ↦ laneWeights level (claimWeight e)) (epsilon :: alphas))
            target := by
  obtain ⟨delta, hdelta, hd⟩ := maskMessagesK_surjective level hmask alphas target htarget
  refine ⟨delta, hdelta, fun message seeds sigma hseeds hsigma claimWeight epsilon ↦ ?_⟩
  rw [sendsWith_sumcheckRounds_first level hmask message seeds _ hseeds
      (addSigma_shape level sigma delta hsigma hdelta) claimWeight epsilon alphas halphas,
    sendsWith_sumcheckRounds_first level hmask message seeds sigma hseeds hsigma claimWeight
      epsilon alphas halphas, zipWith_add_assoc, ← hd]
  congr 1
  rw [maskMessagesK, maskMessagesK, maskMessagesK, ← phi_add]
  refine phi_congr _ _ _ _ _ _ (fun t _ ↦ ?_) (fun t _ ↦ ?_) <;>
    simp only [addSigma_cell level sigma delta hsigma hdelta] <;>
    exact E.ext_c (by simp) (by simp) (by simp)

/-! ## The seeds do not enter the rounds -/

/-- The claim weights of a level are zero on the seed and mask cells. -/
private theorem laneWeights_seedMask (level : Level) (message : List E) (e : ℕ)
    (he : 2 ^ level.mainVars ≤ e) (he' : e < 2 ^ level.mainVars + level.seedMaskLen) (u : ℕ) :
    ((laneWeights level message).getD u []).getD e 0 = 0 := by
  by_cases hu : u < 2 ^ level.fold
  · rw [laneWeights, messageLanes_getD _ _ _ _ hu, getD_three]
    simp only [List.length_map, List.length_range, List.length_replicate]
    rw [ite_eq_right (by omega), ite_eq_left (by omega),
      List.getD_eq_getElem _ _ (by rw [List.length_replicate]; omega), List.getElem_replicate]
  · rw [laneWeights, getD_messageLanes_of_le _ _ _ _ (by omega), List.getD_nil]

/-- A cell of a level's lanes that is not a seed cell does not depend on the seeds. -/
private theorem laneCell_seeds (level : Level) (message : Array E) (seeds seeds' sigma : List (List E))
    (hseeds : SeedShape level seeds) (hseeds' : SeedShape level seeds') (e : ℕ)
    (he : e < 2 ^ level.mainVars ∨ 2 ^ level.mainVars + level.seedLen ≤ e) :
    laneCell level message seeds sigma e = laneCell level message seeds' sigma e := by
  funext u
  by_cases hu : u < 2 ^ level.fold
  · have hsplit : ∀ s : List (List E), (s.getD u []).length = level.seedLen →
        (levelLanes level message ⟨s, sigma⟩).getD u [] =
          (List.range (2 ^ level.mainVars)).map
              (fun row ↦ message.getD (level.messageIndex u row) 0) ++ s.getD u [] ++
            (laneMask level.fold u sigma ++ (List.range level.auxLen).map
              fun h ↦ message.getD (level.messageIndex u (2 ^ level.mainVars + h)) 0) := by
      intro s _
      rw [levelLanes, messageLanes_getD _ _ _ _ hu]
      simp only [List.append_assoc]
    rw [laneCell, laneCell, hsplit seeds (hseeds u hu), hsplit seeds' (hseeds' u hu)]
    rcases he with he | he
    · rw [List.append_assoc, List.append_assoc, List.getD_append _ _ _ _ (by simpa using he),
        List.getD_append _ _ _ _ (by simpa using he)]
    · have key : ∀ s : List (List E), (s.getD u []).length = level.seedLen → ∀ rest : List E,
          ((List.range (2 ^ level.mainVars)).map
              (fun row ↦ message.getD (level.messageIndex u row) 0) ++ s.getD u [] ++ rest).getD
            e 0 = rest.getD (e - (2 ^ level.mainVars + level.seedLen)) 0 := by
        intro s hs rest
        rw [List.getD_append_right _ _ _ _ (by
            rw [List.length_append, List.length_map, List.length_range, hs]; exact he),
          List.length_append, List.length_map, List.length_range, hs]
      rw [key seeds (hseeds u hu), key seeds' (hseeds' u hu)]
  · rw [laneCell, laneCell, levelLanes, levelLanes, getD_messageLanes_of_le _ _ _ _ (by omega),
      getD_messageLanes_of_le _ _ _ _ (by omega)]

/-- **The messages of a level's rounds do not depend on the seeds**: the claim weights and the
mask weight are zero on the seed cells. -/
theorem sendsWith_sumcheckRounds_seeds (level : Level)
    (hmask : level.maskLen = 2 ∨ level.maskLen = 6) (message : Array E)
    (seeds seeds' sigma : List (List E)) (hseeds : SeedShape level seeds)
    (hseeds' : SeedShape level seeds') (hsigma : SigmaShape level sigma)
    (claimWeight : E → List E) (epsilon : E) (alphas : List E)
    (halphas : alphas.length = level.fold) :
    sendsWith (Prover.sumcheckRounds level (levelLanes level message ⟨seeds, sigma⟩)
        fun e ↦ laneWeights level (claimWeight e)) (epsilon :: alphas) =
      sendsWith (Prover.sumcheckRounds level (levelLanes level message ⟨seeds', sigma⟩)
        fun e ↦ laneWeights level (claimWeight e)) (epsilon :: alphas) := by
  rw [sends_formula level hmask message seeds sigma hseeds hsigma claimWeight epsilon alphas
      halphas,
    sends_formula level hmask message seeds' sigma hseeds' hsigma claimWeight epsilon alphas
      halphas]
  refine congrArg _ (pairs_congr _ _ _ fun m hm c ↦ ?_)
  rw [roundValue_flat _ _ _ _ _ _ hm, roundValue_flat _ _ _ _ _ _ hm]
  refine congrArg (fun x ↦ epsilon * x + _) (Finset.sum_congr rfl fun e _ ↦ ?_)
  by_cases he : e < 2 ^ level.mainVars ∨ 2 ^ level.mainVars + level.seedLen ≤ e
  · rw [laneCell_seeds level message seeds seeds' _ hseeds hseeds' e he]
  · have hz : (fun u ↦ ((laneWeights level (claimWeight epsilon)).getD u []).getD e 0) =
        fun _ ↦ 0 := funext fun u ↦
      laneWeights_seedMask level _ e (by omega) (by simp only [Level.seedMaskLen]; omega) u
    rw [hz, roundValue_zero, roundValue_zero]

end

end LeanPcs.Mask
