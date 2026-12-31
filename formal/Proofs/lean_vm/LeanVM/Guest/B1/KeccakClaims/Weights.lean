/-
  LeanVM.Guest.B1.KeccakClaims.Weights

  `keccak_claims`' expressions are the statement's weights and claims.
-/

module

public import Spec.Verifier.Lib
import LeanVM.Protocol.Keccak.Multilinear
import LeanVM.Protocol.Keccak.Rmfe
import Mathlib.Data.List.GetD
import LeanVM.Facts.LayoutNumbers

/-!
# `keccak_claims`' weights

`keccak_claims(r_word, words, weights)` (`LeanVM/Guest/Program/`) takes the challenge `rWord`; place
`p` of `words` and `weights` holds word `p`, the output words then the input words. The guest
writes `kcPw rWord p` at place `p`, each power the one before times `rWord`, and sums the output words and
the input words under them (`kcOut`, `kcIn`).

* `kcPw_eq`: the weight at place `p` is `rWord^p`, the statement's (`powers`);
* `kcOut_eq`, `kcIn_eq`: the sums are the statement's `dot`s.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr
open Finset

@[expose] public section

/-! ## The guest's expressions -/

/-- The weight the guest writes at place `p`: `1`, then `rWord`, then the weight before times `rWord`. -/
def kcPw (rWord : E) : ℕ → E
  | 0 => 1
  | 1 => rWord
  | n + 2 => kcPw rWord (n + 1) * rWord

/-- A sum as the guest adds it, from its first term. -/
def kcSum : List E → E
  | [] => 0
  | a :: as => as.foldl (· + ·) a

/-- The output words' sum (the first `keccakOutputWords` places): the first word, its weight `1`, then each word times
its weight. -/
def kcOut (rWord : E) (xs : List E) : E :=
  kcSum (xs.getD 0 0 :: (List.range' 1 lit% (keccakOutputWords - 1)).map fun p ↦ kcPw rWord p * xs.getD p 0)

/-- The input words' sum (the `keccakInputWords` places after them): each word times its weight. -/
def kcIn (rWord : E) (xs : List E) : E :=
  kcSum ((List.range' lit% keccakOutputWords lit% keccakInputWords).map fun p ↦ kcPw rWord p * xs.getD p 0)

/-! ## The weights -/

/-- **The weight at place `p` is `rWord^p`.** -/
theorem kcPw_eq (rWord : E) : ∀ p, kcPw rWord p = rWord ^ p
  | 0 => (pow_zero rWord).symm
  | 1 => (pow_one rWord).symm
  | n + 2 => by rw [kcPw, kcPw_eq rWord (n + 1), ← pow_succ]

/-- **The weights the guest writes** are the statement's: the powers of `rWord`. -/
theorem kcPw_getD (rWord : E) {p : ℕ} (hp : p < keccakOutputWords + keccakInputWords) :
    kcPw rWord p = (powers rWord (keccakOutputWords + keccakInputWords)).getD p 0 := by
  rw [powers_getD rWord hp, kcPw_eq]

/-! ## The sums -/

private theorem kcSum_eq : ∀ l : List E, kcSum l = l.sum
  | [] => rfl
  | a :: as => by
    rw [kcSum, List.sum_cons]
    suffices h : ∀ c : E, as.foldl (· + ·) c = c + as.sum from h a
    induction as with
    | nil => simp
    | cons x l ih => intro c; rw [List.foldl_cons, ih, List.sum_cons, add_assoc]

private theorem sum_range' (f : ℕ → E) (a n : ℕ) :
    ((List.range' a n).map f).sum = ∑ i ∈ range n, f (a + i) := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range'_concat, List.map_append, List.sum_append, ih, sum_range_succ]; simp

/-- The statement's weights: one per word. -/
theorem kcPowers_length (rWord : E) :
    (powers rWord (keccakOutputWords + keccakInputWords)).length = keccakOutputWords + keccakInputWords :=
  powers_length rWord _

private theorem getD_take_lt (l : List E) {n j : ℕ} (h : j < n) : (l.take n).getD j 0 = l.getD j 0 := by
  simp [List.getD_eq_getElem?_getD, h]

private theorem getD_drop (l : List E) (n j : ℕ) : (l.drop n).getD j 0 = l.getD (n + j) 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop]

/-- **The output words' sum is the statement's**: `dot` of the first `keccakOutputWords` powers
and the output words, read before the input words. -/
theorem kcOut_eq (rWord : E) {outs ins : List E} (ho : outs.length = keccakOutputWords) :
    kcOut rWord (outs ++ ins) =
      dot ((powers rWord (keccakOutputWords + keccakInputWords)).take keccakOutputWords) outs := by
  have hl : ((powers rWord (keccakOutputWords + keccakInputWords)).take keccakOutputWords).length =
      keccakOutputWords := by rw [List.length_take, kcPowers_length]; rfl
  have hO : keccakOutputWords = lit% keccakOutputWords := rfl
  have hI : keccakInputWords = lit% keccakInputWords := rfl
  have hw : ∀ j < lit% keccakOutputWords,
      ((powers rWord (keccakOutputWords + keccakInputWords)).take keccakOutputWords).getD j 0 =
        rWord ^ j := fun j hj ↦ by
    rw [getD_take_lt _ (by exact hj), powers_getD rWord (by omega)]
  have hx : ∀ j < lit% keccakOutputWords, (outs ++ ins).getD j 0 = outs.getD j 0 := fun j hj ↦
    List.getD_append _ _ _ _ (by rw [ho]; exact hj)
  rw [dot_eq _ _ (hl.trans ho.symm), hl]
  change _ = ∑ j ∈ range (lit% (keccakOutputWords - 1) + 1), _
  rw [sum_range_succ', kcOut, kcSum_eq, List.sum_cons, sum_range', add_comm]
  refine congrArg₂ (· + ·) (sum_congr rfl fun i hi ↦ ?_) ?_
  · have := mem_range.mp hi
    rw [hw _ (by omega), hx _ (by omega), kcPw_eq, add_comm 1 i]
  · rw [hw 0 (by omega), hx 0 (by omega), pow_zero, one_mul]

/-- **The input words' sum is the statement's**: `dot` of the powers from `keccakOutputWords` and
the input words, read after the output words. -/
theorem kcIn_eq (rWord : E) {outs ins : List E} (ho : outs.length = keccakOutputWords)
    (hi : ins.length = keccakInputWords) :
    kcIn rWord (outs ++ ins) =
      dot ((powers rWord (keccakOutputWords + keccakInputWords)).drop keccakOutputWords) ins := by
  have hO : keccakOutputWords = lit% keccakOutputWords := rfl
  have hI : keccakInputWords = lit% keccakInputWords := rfl
  have hl : ((powers rWord (keccakOutputWords + keccakInputWords)).drop keccakOutputWords).length =
      keccakInputWords := by rw [List.length_drop, kcPowers_length]; rfl
  rw [dot_eq _ _ (hl.trans hi.symm), hl, kcIn, kcSum_eq, sum_range']
  refine sum_congr rfl fun v hv ↦ ?_
  have := mem_range.mp hv
  rw [getD_drop, powers_getD rWord (by omega), kcPw_eq, List.getD_append_right _ _ _ _ (by omega), ho, hO,
    Nat.add_sub_cancel_left]

end
end LeanVM.Guest.B1.VerifySub
