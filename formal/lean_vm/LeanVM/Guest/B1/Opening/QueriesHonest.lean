/-
  LeanVM.Guest.B1.Opening.QueriesHonest

  The honest values of a deeper position's row, leaf hash and fold in `opening_queries`, by index:
  what the completeness direction builds its valuation from.
-/

module

public import LeanVM.Guest.B1.Opening.QueriesLeaf
public import LeanVM.Facts.MerkleLeaf
public import Statement.Verifier.Whir
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Conv
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Data.Nat.Basic

/-!
# A deeper position's honest values

`QD` is what an honest deeper position's row is made of: the shape, its first value, the row's `K`
words, the position `q` and the fold rounds. Its values from `b` are the list `vals`, piece by
piece as `oqLoop0A` numbers them:

* the row's cells (`cell`: `E.ofLimbs` of two words);
* the leaf hash (`leafVals`): its token run, free words (`0`); the last block's padding values;
  the leaf's digest, its two halves;
* the point, the position's word;
* the fold (`foldVals`): round `j`'s `α, β, β·x, t`, its outputs `t·lo`, `hi + t·lo`
  (`roundVals`); the value the last lane (`foldVal`).

`val i` is `vals`' entry `i - b`.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Guest.Value.Keccak
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-! ## Lists by blocks -/

/-- The offsets of the blocks `f 0, f 1, …` laid end to end. -/
def offOf {α : Type} (f : ℕ → List α) : ℕ → ℕ
  | 0 => 0
  | j + 1 => offOf f j + (f j).length

theorem length_flatMap_range_of {α : Type} (f : ℕ → List α) :
    ∀ n, ((List.range n).flatMap f).length = offOf f n
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.flatMap_append, List.length_append, length_flatMap_range_of f n]
    simp [offOf]

theorem offOf_mono {α : Type} (f : ℕ → List α) {i : ℕ} : ∀ {n : ℕ}, i ≤ n → offOf f i ≤ offOf f n
  | 0, h => by rw [Nat.le_zero.mp h]
  | n + 1, h => by
    rcases Nat.lt_or_ge i (n + 1) with h' | h'
    · have := offOf_mono f (i := i) (n := n) (by omega); simp only [offOf]; omega
    · rw [show i = n + 1 by omega]

theorem getD_flatMap_range_of {α : Type} (f : ℕ → List α) (d : α) :
    ∀ (n j r : ℕ), j < n → r < (f j).length →
      ((List.range n).flatMap f).getD (offOf f j + r) d = (f j).getD r d
  | 0, _, _, hj, _ => absurd hj (Nat.not_lt_zero _)
  | n + 1, j, r, hj, hr => by
    rw [List.range_succ, List.flatMap_append]
    have hl := length_flatMap_range_of f n
    rcases Nat.lt_or_ge j n with h | h
    · have h1 : offOf f (j + 1) ≤ offOf f n := offOf_mono f h
      simp only [offOf] at h1
      rw [List.getD_append _ _ _ _ (by rw [hl]; omega)]
      exact getD_flatMap_range_of f d n j r h hr
    · obtain rfl : j = n := by omega
      rw [List.getD_append_right _ _ _ _ (by rw [hl]; omega), hl, Nat.add_sub_cancel_left]
      simp

theorem offOf_const {α : Type} (f : ℕ → List α) {c : ℕ} (hf : ∀ j, (f j).length = c) :
    ∀ j, offOf f j = c * j
  | 0 => rfl
  | j + 1 => by rw [offOf, offOf_const f hf j, hf, Nat.mul_succ]

theorem length_flatMap_const {α : Type} (f : ℕ → List α) {c : ℕ} (hf : ∀ j, (f j).length = c)
    (n : ℕ) : ((List.range n).flatMap f).length = c * n := by
  rw [length_flatMap_range_of, offOf_const f hf]

theorem getD_flatMap_const {α : Type} (f : ℕ → List α) {c : ℕ} (hf : ∀ j, (f j).length = c)
    (d : α) {n j r : ℕ} (hj : j < n) (hr : r < c) :
    ((List.range n).flatMap f).getD (c * j + r) d = (f j).getD r d := by
  rw [← offOf_const f hf j]
  exact getD_flatMap_range_of f d n j r hj (by rw [hf]; exact hr)


/-! ## An honest query -/

/-- An honest deeper position's row: its shape, first value, row, position and rounds. -/
structure QD where
  s : Oq
  b : ℕ
  row : List K
  q : ℕ
  rounds : List FoldRound

namespace QD

variable (d : QD)

/-- The first value after the row: the leaf hash's. -/
def k1 : ℕ := oqK1 d.s d.b
/-- The first value after the leaf hash: the point. -/
def ch : ℕ := oqCh d.s d.b
/-- The fold's start. -/
def fo : ℕ := d.ch + 1
/-- The fold's value. -/
def v : ℕ := oqVal d.s d.fo
/-- The first value after the fold. -/
def e : ℕ := d.v + 1

/-- The point: the position's word. -/
def x : E := eOfNat d.q

/-- The row's hinted cell `j`: two words of `K`. -/
def cell (j : ℕ) : E := E.ofLimbs (d.row.getD (2 * j) 0) (d.row.getD (2 * j + 1) 0)

/-- The row's values. -/
def rowVals : List E := (List.range d.s.I).map d.cell

/-! ### The leaf hash -/

/-- The leaf's digest. -/
def leaf : Digest256 := merkleLeafDigest d.row

/-- The last block's values before it (`oqLastT`): both paddings in one cell, or the copy of the
leaf's cell `lastAt + 6` and the two padding constants. -/
def lastVals : List E :=
  if d.s.ncells = d.s.lastAt + 8 then [oqW81 d.s] else [d.cell (d.s.lastAt + 6), word 1 0, oqW80 d.s]

/-- The leaf hash's values: its token run, which nothing reads but its `KECCAK`s (free, `0`), the
last block's values, the leaf's digest. -/
def leafVals : List E :=
  List.replicate (d.s.B + 1) 0 ++ d.lastVals ++ [(digestHalves d.leaf).1, (digestHalves d.leaf).2]

/-! ### The fold -/

/-- Round `j`'s challenges. -/
def rd (j : ℕ) : FoldRound := d.rounds.getD j ⟨0, 0⟩

/-- Round `j`'s combiner `t = α + β·x`. -/
def t (j : ℕ) : E := (d.rd j).alpha + (d.rd j).beta * d.x

/-- Round `0`'s lanes `(lo, hi)` for its output `m`: two cells. -/
def lane0 (m : ℕ) : E × E := (d.cell (2 * m), d.cell (2 * m + 1))

/-- Lane `m` after round `j`. -/
def acc : ℕ → ℕ → E
  | 0, m => (d.lane0 m).2 + d.t 0 * (d.lane0 m).1
  | j + 1, m => acc j (2 * m + 1) + d.t (j + 1) * acc j (2 * m)

/-- The `lo` lane round `j` reads for its output `m`. -/
def loV (j m : ℕ) : E := if j = 0 then (d.lane0 m).1 else d.acc (j - 1) (2 * m)

/-- Round `j`'s values. -/
def roundVals (j : ℕ) : List E :=
  [(d.rd j).alpha, (d.rd j).beta, (d.rd j).beta * d.x, d.t j] ++
  (List.range (2 ^ (d.s.folds - 1 - j))).flatMap fun m ↦ [d.t j * d.loV j m, d.acc j m]

/-- The fold's value: the last lane. -/
def foldVal : E := d.acc (d.s.folds - 1) 0

/-- The fold's values. -/
def foldVals : List E := (List.range d.s.folds).flatMap d.roundVals

/-! ### The query -/

/-- **The values from `b`.** -/
def vals : List E :=
  d.rowVals ++ d.leafVals ++ [d.x] ++ d.foldVals

/-- **The honest value of index `i`.** -/
def val (i : ℕ) : E := if d.b ≤ i then d.vals.getD (i - d.b) 0 else 0

/-- The honest valuation on the values. -/
abbrev Hv (σ : Val) : Prop := ∀ i, d.b ≤ i → i < d.e → σ (.n i) = d.val i

end QD

namespace QD

variable (d : QD)

/-! ## The pieces' places -/

theorem vals_eq : d.vals = d.rowVals ++ (d.leafVals ++ ([d.x] ++ d.foldVals)) := by
  simp only [vals, List.append_assoc]

theorem rowVals_length : d.rowVals.length = d.s.I := by simp [rowVals]

theorem lastVals_length : d.lastVals.length = d.s.lastN := by
  unfold lastVals Oq.lastN; split <;> rfl

theorem leafVals_length : d.leafVals.length = d.s.chainLen := by
  simp only [leafVals, List.length_append, List.length_replicate, lastVals_length,
    List.length_cons, List.length_nil, Oq.chainLen]

theorem roundVals_length (j : ℕ) :
    (d.roundVals j).length = 4 + 2 * 2 ^ (d.s.folds - 1 - j) := by
  unfold roundVals
  rw [List.length_append, length_flatMap_const _ (c := 2) (fun _ ↦ rfl)]
  simp

theorem oqRK_eq (F : ℕ) : ∀ j, oqRK d.s F j = F + offOf d.roundVals j
  | 0 => rfl
  | j + 1 => by
    rw [oqRK, oqRK_eq F j, offOf, roundVals_length]
    omega

/-- The last round takes six values. -/
theorem offOf_last (hf : 1 ≤ d.s.folds) :
    offOf d.roundVals d.s.folds = offOf d.roundVals (d.s.folds - 1) + 6 := by
  conv_lhs => rw [show d.s.folds = d.s.folds - 1 + 1 by omega]
  rw [offOf, roundVals_length]
  simp

theorem k1_eq : d.k1 = d.b + d.rowVals.length := by
  rw [rowVals_length]; rfl

theorem ch_eq : d.ch = d.k1 + d.leafVals.length := by
  rw [leafVals_length]; rfl

theorem v_eq (hf : 1 ≤ d.s.folds) : d.v + 1 = d.fo + offOf d.roundVals d.s.folds := by
  rw [d.offOf_last hf]
  simp only [v, oqVal, oqAcc, oqRO, oqRK_eq]
  omega

theorem fo_eq : d.fo = d.ch + 1 := rfl

theorem val_add (o : ℕ) : d.val (d.b + o) = d.vals.getD o 0 := by
  simp [val]

/-- The walk's start, from `b`. -/
theorem ch_off : d.ch = d.b + (d.rowVals.length + d.leafVals.length) := by
  rw [ch_eq, k1_eq]; omega

theorem val_row {j : ℕ} (hj : j < d.s.I) : d.val (d.b + j) = d.cell j := by
  rw [val_add, vals_eq, List.getD_append _ _ _ _ (by rw [rowVals_length]; exact hj)]
  simp [rowVals, List.getD_eq_getElem?_getD, hj]

theorem val_leaf {i : ℕ} (hi : i < d.s.chainLen) : d.val (d.k1 + i) = d.leafVals.getD i 0 := by
  have hl := d.leafVals_length
  rw [k1_eq, Nat.add_assoc, val_add, vals_eq,
    List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left,
    List.getD_append _ _ _ _ (by omega)]

/-- The point. -/
theorem val_x : d.val d.ch = d.x := by
  rw [ch_off, show d.b + (d.rowVals.length + d.leafVals.length) =
      d.b + (d.rowVals.length + (d.leafVals.length + 0)) by omega, val_add, vals_eq]
  repeat rw [List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left]
  rfl

/-- The fold's values, from its start. -/
theorem val_foldVals (o : ℕ) : d.val (d.fo + o) = d.foldVals.getD o 0 := by
  rw [fo_eq, ch_off, show d.b + (d.rowVals.length + d.leafVals.length) + 1 + o =
      d.b + (d.rowVals.length + (d.leafVals.length + (1 + o))) by omega, val_add, vals_eq]
  repeat rw [List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left]
  rw [List.getD_append_right _ _ _ _ (by simp), List.length_singleton, Nat.add_sub_cancel_left]

theorem val_round {j o : ℕ} (hj : j < d.s.folds) (ho : o < (d.roundVals j).length) :
    d.val (oqRK d.s d.fo j + o) = (d.roundVals j).getD o 0 := by
  rw [oqRK_eq, Nat.add_assoc, val_foldVals, foldVals]
  exact getD_flatMap_range_of _ 0 _ _ _ hj ho

theorem val_v (hf1 : 1 ≤ d.s.folds) : d.val d.v = d.foldVal := by
  have e : d.v = oqRK d.s d.fo (d.s.folds - 1) + 5 := by simp only [v, oqVal, oqAcc, oqRO]
  rw [e, val_round d (by omega) (by rw [roundVals_length, Nat.sub_self, pow_zero]; omega)]
  simp [roundVals, foldVal]

end QD

end
end LeanVM.Guest.B1
