/-
  LeanVM.Guest.B1.Opening.FoldAlg

  The algebra of a query's fold and of the final check: the Spec's `foldRow` as the row's dot
  product with the level's eq table, and `novel_eval`'s tree.
-/

module

public import Statement.Verifier.Whir
import LeanVM.Protocol.Keccak.Multilinear
public import Mathlib.Algebra.BigOperators.Intervals
public import Common.FieldLaws

/-!
# A query's fold, algebraically

`foldRow` (`Statement/Verifier/Whir.lean`) folds adjacent lanes `(v₀, v₁)` to
`(1 + α)·v₀ + α·v₁`, round `j` by `α_j`, which is `multilinearEval`. On a row of `2^n` lanes it is
the row's dot product with the eq table `eqKernel alphas` (`foldRow_eq_sum`), the sum the guest
runs (`opening_query`, `level0_fold`): `dotRun_eq` reads its running sum, `dotRun_live` the one
that leaves out lanes known to be zero.

`novel_eval` folds the coefficients the lowest bit first (`nvPair`, `nvTree`, `novelSum`); the
unnormalized subspace chain is `wsChain`.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Protocol.Verifier Finset

@[expose] public section

/-! ## The row's fold as a dot product -/

theorem foldLanes_eq_foldPairs (α : E) : ∀ l : List E, foldLanes α l = foldPairs α l
  | v₀ :: v₁ :: rest => by
    rw [foldLanes, foldPairs, foldLanes_eq_foldPairs α rest]
    congr 1
    ring
  | [] => rfl
  | [_] => rfl

theorem foldRow_eq_multilinearEval (values alphas : List E) :
    foldRow values alphas = multilinearEval values alphas := by
  have h : (fun values alpha ↦ foldLanes alpha values) = fun cur r ↦ foldPairs r cur := by
    funext v a
    exact foldLanes_eq_foldPairs a v
  rw [foldRow, multilinearEval, h]

/-- **A row's fold is its dot product with the eq table**: on `2^|alphas|` lanes, `foldRow` is
`Σ_l eqKernel(alphas)_l·v_l`. -/
theorem foldRow_eq_sum (values alphas : List E) (h : values.length = 2 ^ alphas.length) :
    foldRow values alphas =
      ∑ l ∈ range (2 ^ alphas.length), (eqKernel alphas).getD l 0 * values.getD l 0 := by
  rw [foldRow_eq_multilinearEval, LeanVM.Protocol.KeccakGkr.multilinearEval_eq alphas values h]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  rw [LeanVM.Protocol.KeccakGkr.eqKernel_getD, ite_eq_left (Finset.mem_range.mp hl)]

/-- **The guest's running dot product**: `acc 0 = w 0·v 0`, `acc (l + 1) = acc l + w (l + 1)·v (l + 1)`
for `l + 1 < n`; then `acc (n - 1) = Σ_(l < n) w l·v l`. -/
theorem dotRun_eq {w v acc : ℕ → E} {n : ℕ} (hn : 1 ≤ n) (h0 : acc 0 = w 0 * v 0)
    (hs : ∀ l, l + 1 < n → acc (l + 1) = acc l + w (l + 1) * v (l + 1)) :
    acc (n - 1) = ∑ l ∈ range n, w l * v l := by
  suffices H : ∀ m < n, acc m = ∑ l ∈ range (m + 1), w l * v l by
    rw [H (n - 1) (by omega), Nat.sub_add_cancel hn]
  intro m hm
  induction m with
  | zero => rw [h0, zero_add, Finset.sum_range_one]
  | succ m ih => rw [hs m hm, ih (by omega), Finset.sum_range_succ _ (m + 1)]

/-- **The running dot product over the live lanes**: of `N ≥ 1` lanes the first `L ≤ N` are live, the
others zero; a running sum over the live ones ends at the dot product of all `N`. -/
theorem dotRun_live {w v acc : ℕ → E} {L N : ℕ} (hL : 1 ≤ L) (hLN : L ≤ N)
    (hdead : ∀ l, L ≤ l → l < N → v l = 0) (h0 : acc 0 = w 0 * v 0)
    (hs : ∀ l, l + 1 < L → acc (l + 1) = acc l + w (l + 1) * v (l + 1)) :
    acc (L - 1) = ∑ l ∈ range N, w l * v l := by
  rw [dotRun_eq hL h0 hs, ← Finset.sum_range_add_sum_Ico _ hLN,
    Finset.sum_eq_zero (s := Ico L N) fun l hl ↦ by
      rw [hdead l (Finset.mem_Ico.mp hl).1 (Finset.mem_Ico.mp hl).2, mul_zero], add_zero]

/-! ## `novel_eval` -/

/-- One level of `novel_eval`: the pairs `lo + w·hi`, an odd last value kept. -/
def nvPair (w : E) : List E → List E
  | lo :: hi :: rest => (lo + w * hi) :: nvPair w rest
  | l => l

/-- Levels `i .. i + c` of `novel_eval`, level `i` folding by `ws i`. -/
def nvTree (ws : ℕ → E) : ℕ → ℕ → List E → List E
  | 0, _, l => l
  | c + 1, i, l => nvTree ws c (i + 1) (nvPair (ws i) l)

/-- **`novel_eval(hs, ws, n, nbits)`**: the first `n` coefficients folded the lowest bit first,
`nbits` levels, level `i` by `ws i`: `Σ_(c < n) hs_c Π_(i < nbits, c_i = 1) ws_i` for
`n ≤ 2^nbits`. -/
def novelSum (hs : List E) (ws : ℕ → E) (n nbits : ℕ) : E :=
  (nvTree ws nbits 0 (hs.take n)).headD 0

/-- The guest's unnormalized subspace chain at `x` (`opening_query`'s `ws`): `W_0 = x`,
`W_(i+1) = W_i·(W_i + vs_i)`. -/
def wsChain (vs : List K) (x : E) : ℕ → E
  | 0 => x
  | i + 1 => wsChain vs x i * (wsChain vs x i + ofK (vs.getD i 0))

end
end LeanVM.Guest.B1
