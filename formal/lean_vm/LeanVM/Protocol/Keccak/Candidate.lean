/-
  LeanVM.Protocol.Keccak.Candidate

  A candidate `q_keccak` column and what the reduction says of it: its states per step, the
  claims the reduction starts from and ends with, and a multilinear zero test for its first
  challenges.
-/

module

public import LeanVM.Protocol.Keccak.LayerSum
import LeanVM.ToMathlib.Finset

/-!
# Candidates

A candidate's `q_keccak` column is read as `col : ℕ → K` (word `n`, `0` past the end): word
`x + 2^h·slot` is lane `slot` of step `x`'s input state (slots `0..24`; `doc/leanvm`
§`keccak:statement`).

* `inState col x`: the committed input at step `x`; `statesAt col d`: the states `24 - d` rounds
  into the permutation, as bits (depth `d`); `statesAt_round`: depth `d` is round `24 - d - 1` of
  depth `d + 1` (`afterRound`), so a layer's specification applies (`claimTrue_round`).
* The statements: `outClaimsTrue` (the table's `34` output-word claims at `inst`, against the
  output words of `keccakF1600` of the inputs); `slicesTrue`: the claims the reduction leaves on
  `q_keccak`.
* `ZeroOn δ acc n`: the multilinear extension of the table `δ` on `n` bits, with its first
  `|acc|` coordinates bound to `acc`, is identically zero; `zeroOn_escape`: a coordinate drawn
  uniformly makes a nonzero partial extension zero with probability at most `1/|E|`. This is the
  escape of the output-word challenges, which combine the `34` word claims.
-/

namespace LeanVM.Protocol.KeccakGkr

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Front
open Finset
open scoped ENNReal

@[expose] public section

variable (h : ℕ)

/-! ## States -/

/-- The committed input at step `x`: slots `0 .. 24`. -/
def inState (col : ℕ → K) (x : ℕ) : KeccakState :=
  Vector.ofFn fun l : Fin 25 ↦ K.lane (col (x + 2 ^ h * l))

/-- The state `e` rounds into the permutation at step `x`. -/
def stepState (col : ℕ → K) (e x : ℕ) : KeccakState := roundsFrom 0 e (inState h col x)

/-- The states at depth `d` (`24 - d` rounds into the permutation), as bits. -/
def statesAt (col : ℕ → K) (d : ℕ) : States := fun x j ↦ sbit (stepState h col (24 - d) x) j

theorem statesAt_round (col : ℕ → K) {d : ℕ} (hd : d < 24) (x j : ℕ) (hj : j < 1600) :
    statesAt h col d x j = afterRound (statesAt h col (d + 1)) d x j := by
  have e : 24 - d = (24 - (d + 1)) + 1 := by omega
  rw [statesAt, stepState, e, roundsFrom_succ (by omega), sbit_round _ _ hj, afterRound, layerRC,
    show 24 - d - 1 = 0 + (24 - (d + 1)) by omega]
  rfl

theorem claimTrue_round (col : ℕ → K) {d : ℕ} (hd : d < 24) (P : ℕ) (c : KeccakClaim) :
    ClaimTrue (statesAt h col d) P c ↔ ClaimTrue (afterRound (statesAt h col (d + 1)) d) P c := by
  unfold ClaimTrue
  rw [claimSum_congr P (fun x j hj ↦ statesAt_round h col hd x j hj)]

/-- The permutation's output is the state `24` rounds in. -/
theorem stepState_24 (col : ℕ → K) (x : ℕ) :
    stepState h col 24 x = keccakF1600 (inState h col x) := by
  rw [stepState, roundsFrom, List.drop_zero, List.take_of_length_le (by decide)]
  rfl

/-! ## The statements -/

/-- The multilinear extension over the steps of a `K`-valued function, at `pt`. -/
def stepMle (pt : List E) (f : ℕ → K) : E := ∑ x ∈ range (2 ^ h), eqAt pt x * ofK (f x)

/-- Lane `l` of a state as a word. -/
def laneWord (a : KeccakState) (l : ℕ) : K := K.ofLane (Keccak.lane a l)

/-- Output word `w` of a state (`keccakOutputWord`: a lane, or a piece from `w = 25` on) as a
word. -/
def outWord (a : KeccakState) (w : ℕ) : K := K.ofBits (keccakOutputWord a w)

/-- **The table's output-word claims** at `inst`: word `w` of `keccakF1600` of each step's
input. -/
def outClaimsTrue (col : ℕ → K) (inst output : List E) : Prop :=
  ∀ w < keccakOutputWords,
    stepMle h inst (fun x ↦ outWord (keccakF1600 (inState h col x)) w) = output.getD w 0

/-- The `64` bit-slice claims hold: slice `i`'s multilinear extension at `point` is `slices[i]`,
the column read with the step bits low and the five slot bits high. -/
def slicesTrue (col : ℕ → K) (point slices : List E) : Prop :=
  point.length = h + 5 ∧ slices.length = 64 ∧ ∀ i < 64,
    slices.getD i 0 = ∑ n ∈ range (2 ^ (h + 5)), eqAt point n * bitE ((col n).toBitVec.getLsbD i)

theorem lane_inState (col : ℕ → K) (x : ℕ) {l : ℕ} (hl : l < 25) :
    Keccak.lane (inState h col x) l = K.lane (col (x + 2 ^ h * l)) := by
  rw [lane_eq _ hl, inState, Vector.getElem_ofFn]

/-! ## A multilinear zero test -/

/-- The table `δ` with its first `|acc|` coordinates bound to `acc`, at the remaining index `v`. -/
def foldT (δ : ℕ → E) (acc : List E) (v : ℕ) : E :=
  ∑ w ∈ range (2 ^ acc.length), eqAt acc w * δ (w + 2 ^ acc.length * v)

/-- The multilinear extension of `δ` on `n` bits, its first coordinates bound to `acc`, is
identically zero. -/
def ZeroOn (δ : ℕ → E) (acc : List E) (n : ℕ) : Prop :=
  ∀ v < 2 ^ (n - acc.length), foldT δ acc v = 0

theorem foldT_nil (δ : ℕ → E) (v : ℕ) : foldT δ [] v = δ v := by simp [foldT]

theorem foldT_snoc (δ : ℕ → E) (acc : List E) (c : E) (v : ℕ) :
    foldT δ (acc ++ [c]) v = (1 + c) * foldT δ acc (2 * v) + c * foldT δ acc (2 * v + 1) := by
  unfold foldT
  rw [List.length_append, List.length_singleton, pow_succ, mul_comm (2 ^ acc.length) 2,
    Finset.sum_range_mul 2 (2 ^ acc.length), Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add, Finset.mul_sum, Finset.mul_sum]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun w hw ↦ ?_
    have hw' := Finset.mem_range.1 hw
    rw [eqAt_append, Nat.mul_zero, Nat.zero_add, Nat.div_eq_of_lt hw']
    simp only [eqAt_cons, eqAt_nil, Nat.zero_mod, zero_ne_one, ite_false, mul_one]
    rw [show w + 2 * 2 ^ acc.length * v = w + 2 ^ acc.length * (2 * v) by ring]
    ring
  · refine Finset.sum_congr rfl fun w hw ↦ ?_
    have hw' := Finset.mem_range.1 hw
    have hd : (2 ^ acc.length * 1 + w) / 2 ^ acc.length = 1 := by
      rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hw']
    rw [eqAt_append, hd, eqAt_mod acc (2 ^ acc.length * 1 + w), Nat.add_comm,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hw']
    simp only [eqAt_cons, eqAt_nil, Nat.one_mod, ite_true, mul_one]
    rw [show w + 2 ^ acc.length + 2 * 2 ^ acc.length * v =
      w + 2 ^ acc.length * (2 * v + 1) by ring]
    ring

theorem zeroOn_nil (δ : ℕ → E) (n : ℕ) : ZeroOn δ [] n ↔ ∀ v < 2 ^ n, δ v = 0 := by
  simp [ZeroOn, foldT_nil]

theorem zeroOn_full (δ : ℕ → E) {acc : List E} {n : ℕ} (h : acc.length = n) :
    ZeroOn δ acc n ↔ ∑ w ∈ range (2 ^ n), eqAt acc w * δ w = 0 := by
  rw [ZeroOn, h, Nat.sub_self]
  simp [foldT, h]

/-- **The zero test's escape**: a coordinate drawn uniformly makes a nonzero partial extension
zero at one value at most. -/
theorem zeroOn_escape (δ : ℕ → E) {n : ℕ} {acc : List E} (hacc : acc.length < n)
    (hne : ¬ ZeroOn δ acc n) :
    avgE (fun c ↦ indE (ZeroOn δ (acc ++ [c]) n)) ≤ errE 1 := by
  obtain ⟨v, hv, hfv⟩ : ∃ v < 2 ^ (n - acc.length), foldT δ acc v ≠ 0 := by
    by_contra hall
    exact hne fun v hv ↦ by_contra fun h0 ↦ hall ⟨v, hv, h0⟩
  have hm : n - acc.length = (n - (acc.length + 1)) + 1 := by omega
  have hv2 : v / 2 < 2 ^ (n - (acc.length + 1)) := by
    rw [hm, pow_succ] at hv; omega
  -- the pair at `v / 2` is not zero, so its fold is a nonzero affine function of `c`
  let a0 := foldT δ acc (2 * (v / 2))
  let a1 := foldT δ acc (2 * (v / 2) + 1)
  have hpair : ¬ (a0 = 0 ∧ a1 = 0) := by
    rintro ⟨h0, h1⟩
    rcases Nat.mod_two_eq_zero_or_one v with hv0 | hv0
    · exact hfv (by rw [show v = 2 * (v / 2) by omega]; exact h0)
    · exact hfv (by rw [show v = 2 * (v / 2) + 1 by omega]; exact h1)
  open Polynomial in
  have hne' : (C a0 + C (a0 + a1) * X : E[X]) ≠ 0 := by
    intro he
    refine hpair ⟨?_, ?_⟩
    · have := congrArg (·.coeff 0) he; simpa using this
    · have h0 : a0 = 0 := by have := congrArg (·.coeff 0) he; simpa using this
      have := congrArg (·.coeff 1) he
      simp at this
      rw [h0, zero_add] at this; exact this
  open Polynomial in
  refine (avgE_mono fun c ↦ indE_mono fun hc ↦ ?_).trans
    (sz_escape hne' (q := 0) (d := 1) (natDegree_add_le_of_degree_le
      ((natDegree_C _).trans_le (by norm_num)) ((natDegree_C_mul_le _ _).trans (by simp)))
      (by simp))
  have := hc (v / 2) (by rw [List.length_append, List.length_singleton]; exact hv2)
  rw [foldT_snoc] at this
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_zero]
  rw [← this]
  ring

end
end LeanVM.Protocol.KeccakGkr
