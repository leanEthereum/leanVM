/-
  Guest.Functions.KeccakClaims.Weights

  `keccak_claims`' expressions are the statement's weights and claims.
-/

module

public import Spec.Zkvm.Verifier.Lib
import Zkvm.Piop.Keccak.Multilinear
import Iop.Verifier.EqKernel
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring

/-!
# `keccak_claims`' weights

`keccak_claims(fs0, words, weights)` (`guests/lean_ethereum.py`) squeezes `keccakWordBits`
challenges `rs`; the equality table of the low five (`eqtree_frame`, `kcLow`) and the top two's
quarter weights (`kcQuarter`) give word index `e`'s weight. Place `p` of `words` and `weights`
holds word index `kcIdx p`: the output words from `0`, the input words from `keccakInputBase`.
The guest writes `kcWt rs p` at place `p` and sums the words quarter by quarter (`kcOut`, `kcIn`).

* `kc_eq`: the quarter weight times the low table's entry is `eqKernel rs`;
* `kcWt_eq`: the weights written are the statement's output words' then input words';
* `kcOut_eq`, `kcIn_eq`: the sums are the statement's `dot`s.
-/

namespace LeanVM.Guest.Functions.VerifySub

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr
open Finset
open Iop
open Common.Parameters

@[expose] public section

/-! ## The guest's expressions -/

/-- A challenge's factor of an equality weight: `r` at a set bit, `1 + r` at a clear one. -/
def kcFac (b : Bool) (r : E) : E := if b then r else 1 + r

/-- Entry `i` of the equality table of the low five challenges, as `eqtree_frame` multiplies it. -/
def kcLow (rs : List E) (i : ℕ) : E :=
  (List.range' 1 4).foldl (fun a t ↦ a * kcFac (i.testBit t) (rs.getD t 0)) (kcFac (i.testBit 0) (rs.getD 0 0))

/-- Quarter `q`'s weight: the equality weight of the top two challenges at `q`. -/
def kcQuarter (rs : List E) (q : ℕ) : E := kcFac (q.testBit 0) (rs.getD 5 0) * kcFac (q.testBit 1) (rs.getD 6 0)

/-- The word index at place `p` of `words` and `weights`: the output words from `0`, the input
words from `keccakInputBase`. -/
def kcIdx (p : ℕ) : ℕ := if p < keccakOutputWords then p else keccakInputBase + (p - keccakOutputWords)

/-- The weight the guest writes at place `p`: its quarter's weight times its low entry. -/
def kcWt (rs : List E) (p : ℕ) : E := kcQuarter rs (kcIdx p / 32) * kcLow rs (kcIdx p % 32)

/-- A sum as the guest adds it, from its first term. -/
def kcSum : List E → E
  | [] => 0
  | a :: as => as.foldl (· + ·) a

/-- A quarter's part of a claim on the words `xs`, over the places `ps`. -/
def kcPart (rs xs : List E) (ps : List ℕ) : E :=
  kcSum (ps.map fun p ↦ kcLow rs (kcIdx p % 32) * xs.getD p 0)

/-- The output words' sum, on quarters `0` (places `0 … 31`) and `1` (places `32 … 34`). -/
def kcOut (rs xs : List E) : E :=
  kcQuarter rs 0 * kcPart rs xs (List.range' 0 32) + kcQuarter rs 1 * kcPart rs xs (List.range' 32 3)

/-- The input words' sum, on quarters `1` (places `35 … 50`) and `2` (places `51 … 55`). -/
def kcIn (rs xs : List E) : E :=
  kcQuarter rs 1 * kcPart rs xs (List.range' 35 16) + kcQuarter rs 2 * kcPart rs xs (List.range' 51 5)

/-! ## The equality table -/

private theorem kcFac_eq (e t : ℕ) (r : E) :
    kcFac (e.testBit t) r = if e / 2 ^ t % 2 = 1 then r else 1 + r := by
  simp only [kcFac, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]

/-- **The quarter weight times the low table's entry is the equality weight.** -/
theorem kc_eq {rs : List E} (h : rs.length = keccakWordBits) {e : ℕ} (he : e < 2 ^ keccakWordBits) :
    kcQuarter rs (e / 32) * kcLow rs (e % 32) = (eqKernel rs).getD e 0 := by
  rw [eqKernel_getD, h, ite_eq_left he]
  match rs, h with
  | [r0, r1, r2, r3, r4, r5, r6], _ =>
    simp only [kcLow, kcQuarter, List.range', List.foldl, List.getD_cons_zero, List.getD_cons_succ, kcFac_eq,
      eqAt_cons, eqAt_nil]
    have e0 : (e % 32 / 2 ^ 0 % 2 = 1) = (e % 2 = 1) := by congr 1; omega
    have e1 : (e % 32 / 2 ^ 1 % 2 = 1) = (e / 2 % 2 = 1) := by congr 1; omega
    have e2 : (e % 32 / 2 ^ 2 % 2 = 1) = (e / 2 / 2 % 2 = 1) := by congr 1; omega
    have e3 : (e % 32 / 2 ^ 3 % 2 = 1) = (e / 2 / 2 / 2 % 2 = 1) := by congr 1; omega
    have e4 : (e % 32 / 2 ^ 4 % 2 = 1) = (e / 2 / 2 / 2 / 2 % 2 = 1) := by congr 1; omega
    have e5 : (e / 32 / 2 ^ 0 % 2 = 1) = (e / 2 / 2 / 2 / 2 / 2 % 2 = 1) := by congr 1; omega
    have e6 : (e / 32 / 2 ^ 1 % 2 = 1) = (e / 2 / 2 / 2 / 2 / 2 / 2 % 2 = 1) := by congr 1; omega
    simp only [e0, e1, e2, e3, e4, e5, e6]
    ring

private theorem eqKernel_length' {rs : List E} (h : rs.length = keccakWordBits) : (eqKernel rs).length = 128 := by
  rw [eqKernel_length, h]; rfl

private theorem getD_take_lt (l : List E) {n j : ℕ} (h : j < n) : (l.take n).getD j 0 = l.getD j 0 := by
  simp [List.getD_eq_getElem?_getD, h]

private theorem getD_drop' (l : List E) (n j : ℕ) : (l.drop n).getD j 0 = l.getD (n + j) 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop]

/-- **The weights the guest writes** are the statement's output words' (`eqKernel rs` from `0`),
then its input words' (from `keccakInputBase`). -/
theorem kcWt_eq {rs : List E} (h : rs.length = keccakWordBits) {p : ℕ}
    (hp : p < keccakOutputWords + keccakInputWords) :
    kcWt rs p = ((eqKernel rs).take keccakOutputWords ++
      ((eqKernel rs).drop keccakInputBase).take keccakInputWords).getD p 0 := by
  have hW := eqKernel_length' h
  have hO : keccakOutputWords = 35 := rfl
  have hI : keccakInputWords = 21 := rfl
  have hB : keccakInputBase = 48 := rfl
  rw [hO, hI] at hp
  rw [kcWt, kcIdx, hO, hI, hB]
  by_cases h35 : p < 35
  · rw [ite_eq_left h35, List.getD_append _ _ _ _ (by simp [hW]; omega), getD_take_lt _ h35,
      kc_eq h (by unfold keccakWordBits; omega)]
  · rw [ite_eq_right h35, List.getD_append_right _ _ _ _ (by simp [hW]; omega), List.length_take, hW,
      show min 35 128 = 35 from rfl, getD_take_lt _ (by omega), getD_drop',
      kc_eq h (by unfold keccakWordBits; omega)]

/-! ## The sums -/

private theorem kcSum_eq : ∀ l : List E, kcSum l = l.sum
  | [] => rfl
  | a :: as => by
    rw [kcSum, List.sum_cons]
    suffices h : ∀ c : E, as.foldl (· + ·) c = c + as.sum from h a
    induction as with
    | nil => simp
    | cons x l ih => intro c; rw [List.foldl_cons, ih, List.sum_cons, add_assoc]

private theorem listSum_range (f : ℕ → E) : ∀ n, ((List.range n).map f).sum = ∑ i ∈ range n, f i
  | 0 => by simp
  | n + 1 => by rw [List.range_succ, List.map_append, List.sum_append, listSum_range f n, sum_range_succ]; simp

private theorem kcPart_eq (rs xs : List E) (a n : ℕ) :
    kcPart rs xs (List.range' a n) = ∑ i ∈ range n, kcLow rs (kcIdx (a + i) % 32) * xs.getD (a + i) 0 := by
  rw [kcPart, kcSum_eq, List.range'_eq_map_range, List.map_map, listSum_range]
  rfl

/-- **The output words' sum is the statement's**: `dot` of the first `keccakOutputWords` equality
weights and the output words, read before the input words. -/
theorem kcOut_eq {rs : List E} (h : rs.length = keccakWordBits) {outs ins : List E}
    (ho : outs.length = keccakOutputWords) :
    kcOut rs (outs ++ ins) = dot ((eqKernel rs).take keccakOutputWords) outs := by
  have hW := eqKernel_length' h
  have hO : keccakOutputWords = 35 := rfl
  rw [hO] at ho ⊢
  have hx : ∀ j < 35, (outs ++ ins).getD j 0 = outs.getD j 0 := fun j hj ↦
    List.getD_append _ _ _ _ (by omega)
  have hidx : ∀ j < 35, kcIdx j = j := fun j hj ↦ by rw [kcIdx, ite_eq_left (by exact hj)]
  rw [dot_eq _ _ (by simp [hW, ho]), List.length_take, hW, show min 35 128 = 32 + 3 from rfl, sum_range_add,
    kcOut, kcPart_eq, kcPart_eq, mul_sum, mul_sum]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine sum_congr rfl fun i hi ↦ ?_
    have := mem_range.mp hi
    rw [zero_add, hidx i (by omega), hx i (by omega), getD_take_lt _ (by omega : i < 35),
      ← kc_eq h (by unfold keccakWordBits; omega), show i / 32 = 0 by omega]
    ring
  · refine sum_congr rfl fun i hi ↦ ?_
    have := mem_range.mp hi
    rw [hidx _ (by omega), hx _ (by omega), getD_take_lt _ (by omega : 32 + i < 35),
      ← kc_eq h (by unfold keccakWordBits; omega), show (32 + i) / 32 = 1 by omega]
    ring

/-- **The input words' sum is the statement's**: `dot` of the equality weights from
`keccakInputBase` and the input words, read after the output words. -/
theorem kcIn_eq {rs : List E} (h : rs.length = keccakWordBits) {outs ins : List E}
    (ho : outs.length = keccakOutputWords) (hi : ins.length = keccakInputWords) :
    kcIn rs (outs ++ ins) = dot (((eqKernel rs).drop keccakInputBase).take keccakInputWords) ins := by
  have hW := eqKernel_length' h
  have hO : keccakOutputWords = 35 := rfl
  have hI : keccakInputWords = 21 := rfl
  have hB : keccakInputBase = 48 := rfl
  rw [hO] at ho
  rw [hI] at hi ⊢
  rw [hB]
  have hx : ∀ v, (outs ++ ins).getD (35 + v) 0 = ins.getD v 0 := fun v ↦ by
    rw [List.getD_append_right _ _ _ _ (by omega), ho, Nat.add_sub_cancel_left]
  have hidx : ∀ v, kcIdx (35 + v) = 48 + v := fun v ↦ by
    rw [kcIdx, ite_eq_right (by rw [hO]; omega), hO, hB, Nat.add_sub_cancel_left]
  rw [dot_eq _ _ (by simp [hW, hi]), List.length_take, List.length_drop, hW,
    show min 21 (128 - 48) = 16 + 5 from rfl, sum_range_add, kcIn, kcPart_eq, kcPart_eq, mul_sum, mul_sum]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine sum_congr rfl fun v hv ↦ ?_
    have := mem_range.mp hv
    rw [hidx, hx, getD_take_lt _ (by omega : v < 21), getD_drop',
      ← kc_eq h (by unfold keccakWordBits; omega), show (48 + v) / 32 = 1 by omega]
    ring
  · refine sum_congr rfl fun v hv ↦ ?_
    have := mem_range.mp hv
    rw [show 51 + v = 35 + (16 + v) by omega, hidx, hx, getD_take_lt _ (by omega : 16 + v < 21), getD_drop',
      ← kc_eq h (by unfold keccakWordBits; omega), show (48 + (16 + v)) / 32 = 2 by omega]
    ring

end
end LeanVM.Guest.Functions.VerifySub
