/-
  LeanVM.Guest.B1.Opening.QueriesHonest

  The honest values of a deeper position's row, leaf hash and fold in `opening_queries`, by index:
  what the completeness direction builds its valuation from.
-/

module

public import LeanVM.Guest.B1.Opening.QueriesLeaf
public import LeanVM.Guest.B1.Opening.LeafRun
public import LeanVM.Facts.MerkleLeaf
public import Spec.Verifier.Whir
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Conv
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Data.Nat.Basic

/-!
# A deeper position's honest values

`QD` is what an honest deeper position's row is made of: the shape, its first value, whether it
emits the padding run, the row's `K` words and the level's challenges. Its values from `b` are the
list `vals`, piece by piece as `oqLoop0A` numbers them:

* the row's cells (`cell`: `E.ofLimbs` of two words, the top limb zero);
* the halves of the cells the leaf hash's blocks share (`halfL`);
* the padding run `1, 0, 0, 0, 0` when emitted;
* the leaf hash: per block the XORed inputs and the permutation's output (`leafV`);
* the lanes (`splitVals`): per pair of lanes the ten values of `oqSplitT` (`splitL`);
* the dot product with the eq table (`dotVals`): the entries, the products and the sums, the last
  sum the fold's value.

`val i` is `vals`' entry `i - b`.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value
open LeanVM.Core.Value.Keccak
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

/-- An honest deeper position's row: its shape, first value, padding run, row and the level's
challenges. -/
structure QD where
  s : Oq
  b : ℕ
  emit : Bool
  pr : ℕ
  row : List K
  alphas : List E

namespace QD

variable (d : QD)

/-- The padding run's first value. -/
def prV : ℕ := oqPr d.s d.b d.emit d.pr
/-- The first value after the row. -/
def k1 : ℕ := oqK1 d.s d.b
/-- The first value after the halves of the cells the leaf hash's blocks share. -/
def k2 : ℕ := oqK2 d.s d.b
/-- The first value of the leaf hash. -/
def kL : ℕ := oqKL d.s d.b d.emit
/-- The first value after the leaf hash: the lanes. -/
def ch : ℕ := oqCh d.s d.b d.emit
/-- The dot product's first value. -/
def D : ℕ := d.ch + 10 * (d.s.I / 2)
/-- The fold's value: the dot product's last sum. -/
def v : ℕ := dotAcc d.D (d.s.I - 1)
/-- The first value after the fold. -/
def e : ℕ := d.v + 1

/-- The row's hinted cell `j`: two words of `K`, the top limb zero. -/
def cell (j : ℕ) : E := E.ofLimbs (d.row.getD (2 * j) 0) (d.row.getD (2 * j + 1) 0) 0

/-- The row's values. -/
def rowVals : List E := (List.range d.s.ncells).map d.cell

/-- The values of the halves of the leaf's shared cell `j` (`halfT`). -/
def halfL (j : ℕ) : List E :=
  let c := d.cell (17 * j + 8)
  [lowHalf c, highHalf c, word 0 1, word 0 1 * highHalf c]

/-- The values of the shared cells' halves. -/
def halfVals : List E := (List.range (d.s.B / 2)).flatMap d.halfL

/-- The padding run's values, when emitted. -/
def padVals : List E := if d.emit then [word 1 0, word 0 0, word 0 0, word 0 0, word 0 0] else []

/-! ### The leaf hash -/

/-- The padded message cell `m` of the leaf hash. -/
def P (m : ℕ) : E :=
  if m < d.s.ncells then d.cell m
  else if m = d.s.ncells then (if m = d.s.lc then oqW81 d.s else word 1 0) else oqW80 d.s

/-- The word `c < 9` of block `k` of the leaf hash: the padded cell, or the half of a shared one. -/
def W (k c : ℕ) : E :=
  if k % 2 = 1 ∧ c = 0 then highHalf (d.P (17 * (k / 2) + 8))
  else if k % 2 = 0 ∧ c = 8 ∧ k + 1 < d.s.B then lowHalf (d.P (17 * (k / 2) + 8))
  else d.P (17 * k / 2 + c)

/-- The leaf hash's state before block `k`, as the cells block `k - 1` writes (`leafOutCell`). -/
def leafO : ℕ → Fin 13 → E
  | 0, _ => 0
  | k + 1, c => leafOutCell (absorbFlags 8 d.s.B k) (keccakF1600 (stateOfCells (fun c' ↦
      if k = 0 then (if c'.val < 9 then d.W 0 c'.val else 0)
      else if c'.val < 9 then leafO k c' + d.W k c'.val else leafO k c')
      (inLayout k))) c.val

/-- The cells the leaf's block `k` reads. -/
def leafI (k : ℕ) (c : Fin 13) : E :=
  if k = 0 then (if c.val < 9 then d.W 0 c.val else 0)
  else if c.val < 9 then d.leafO k c + d.W k c.val else d.leafO k c

/-- The leaf hash's value at offset `i`: block `0`'s outputs, then per block the XORed inputs (the
last's padding constant before its cell `8`) and the outputs. -/
def leafV (i : ℕ) : E :=
  if i < 13 then d.leafO 1 (Fin.ofNat 13 i)
  else
    let k := min ((i - 13) / 22 + 1) (d.s.B - 1)
    let r := i - (13 + (k - 1) * 22)
    if k + 1 = d.s.B then
      (if r < 8 then d.leafI k (Fin.ofNat 13 r)
        else if r = 8 then d.P d.s.lc
        else if r = 9 then d.leafI k 8
        else d.leafO (k + 1) (Fin.ofNat 13 (r - 10)))
    else
      (if r < 9 then d.leafI k (Fin.ofNat 13 r) else d.leafO (k + 1) (Fin.ofNat 13 (r - 9)))

/-- The leaf hash's values. -/
def leafVals : List E := (List.range d.s.chainLen).map d.leafV

/-- The leaf's digest. -/
def leaf : Digest256 := merkleLeafDigest d.row

/-! ### The lanes and the dot product -/

/-- Pair `p`'s ten values (`oqSplitT`): the middle cell's limbs `lo` and `hi`, then the lanes
`c₀ + y²·lo` and `hi + y·c₂`. -/
def splitL (p : ℕ) : List E :=
  let lo := ofK (d.row.getD (6 * p + 2) 0)
  let hi := ofK (d.row.getD (6 * p + 3) 0)
  [lo, d.cell (3 * p + 1) + lo, yInvW, hi, word 0 0 1, word 0 0 1 * lo,
    d.cell (3 * p) + word 0 0 1 * lo, word 0 1, word 0 1 * d.cell (3 * p + 2),
    hi + word 0 1 * d.cell (3 * p + 2)]

/-- The lanes' values. -/
def splitVals : List E := (List.range (d.s.I / 2)).flatMap d.splitL

/-- Lane `l`'s value. -/
def lane (l : ℕ) : E := (d.splitL (l / 2)).getD (if l % 2 = 0 then 6 else 9) 0

/-- The eq table's entry `l`. -/
def eqE (l : ℕ) : E := (eqKernel d.alphas).getD l 0

/-- The dot product's sum after step `l`. -/
def dacc : ℕ → E
  | 0 => d.eqE 0 * d.lane 0
  | l + 1 => dacc l + d.eqE (l + 1) * d.lane (l + 1)

/-- The dot product's value at offset `o` (`dotStepT`): step `l > 0` from `3l - 1` loads the entry,
multiplies and adds; step `0` loads and multiplies. -/
def dotV (o : ℕ) : E :=
  if o = 0 then d.eqE 0
  else
    let l := (o + 1) / 3
    [d.eqE l, d.eqE l * d.lane l, d.dacc l].getD ((o + 1) % 3) 0

/-- The dot product's values. -/
def dotVals : List E := (List.range (3 * d.s.I - 1)).map d.dotV

/-! ### The query -/

/-- **The values from `b`.** -/
def vals : List E :=
  d.rowVals ++ d.halfVals ++ d.padVals ++ d.leafVals ++ d.splitVals ++ d.dotVals

/-- **The honest value of index `i`.** -/
def val (i : ℕ) : E := if d.b ≤ i then d.vals.getD (i - d.b) 0 else 0

/-- The honest valuation on the values. -/
abbrev Hv (σ : Val) : Prop := ∀ i, d.b ≤ i → i < d.e → σ (.n i) = d.val i

end QD

namespace QD

variable (d : QD)

/-! ## The pieces' places -/

theorem vals_eq : d.vals =
    d.rowVals ++ (d.halfVals ++ (d.padVals ++ (d.leafVals ++ (d.splitVals ++ d.dotVals)))) := by
  simp only [vals, List.append_assoc]

theorem rowVals_length : d.rowVals.length = d.s.ncells := by simp [rowVals]

theorem halfL_length (j : ℕ) : (d.halfL j).length = 4 := rfl

theorem halfVals_length : d.halfVals.length = 4 * (d.s.B / 2) :=
  length_flatMap_const _ d.halfL_length _

theorem padVals_length : d.padVals.length = if d.emit then 5 else 0 := by
  unfold padVals; split <;> rfl

theorem leafVals_length : d.leafVals.length = d.s.chainLen := by simp [leafVals]

theorem splitL_length (p : ℕ) : (d.splitL p).length = 10 := rfl

theorem splitVals_length : d.splitVals.length = 10 * (d.s.I / 2) :=
  length_flatMap_const _ d.splitL_length _

theorem k1_eq : d.k1 = d.b + d.rowVals.length := by
  rw [rowVals_length]; rfl

theorem k2_eq : d.k2 = d.k1 + d.halfVals.length := by
  rw [halfVals_length]; rfl

theorem kL_eq : d.kL = d.k2 + d.padVals.length := by
  rw [padVals_length]; rfl

theorem ch_eq : d.ch = d.kL + d.leafVals.length := by
  rw [leafVals_length]; rfl

theorem val_add (o : ℕ) : d.val (d.b + o) = d.vals.getD o 0 := by
  simp [val]

/-- The lanes' start, from `b`. -/
theorem ch_off :
    d.ch = d.b + (d.rowVals.length + (d.halfVals.length + (d.padVals.length + d.leafVals.length))) := by
  rw [ch_eq, kL_eq, k2_eq, k1_eq]; omega

theorem val_row {j : ℕ} (hj : j < d.s.ncells) : d.val (d.b + j) = d.cell j := by
  rw [val_add, vals_eq, List.getD_append _ _ _ _ (by rw [rowVals_length]; exact hj)]
  simp [rowVals, List.getD_eq_getElem?_getD, hj]

/-- The values of the shared cell `j`'s halves. -/
theorem val_half {j r : ℕ} (hj : j < d.s.B / 2) (hr : r < 4) : d.val (d.k1 + 4 * j + r) = (d.halfL j).getD r 0 := by
  have hl := d.halfVals_length
  rw [k1_eq, show d.b + d.rowVals.length + 4 * j + r = d.b + (d.rowVals.length + (4 * j + r)) by omega, val_add,
    vals_eq, List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left, List.getD_append _ _ _ _ (by omega)]
  exact getD_flatMap_const _ d.halfL_length 0 hj hr

theorem val_pad (he : d.emit = true) {i : ℕ} (hi : i < 5) :
    d.val (d.k2 + i) = [word 1 0, word 0 0, word 0 0, word 0 0, word 0 0].getD i 0 := by
  have hl : d.padVals.length = 5 := by rw [padVals_length, he]; rfl
  rw [k2_eq, k1_eq, show d.b + d.rowVals.length + d.halfVals.length + i =
      d.b + (d.rowVals.length + (d.halfVals.length + i)) by omega, val_add, vals_eq,
    List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left,
    List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left,
    List.getD_append _ _ _ _ (by omega)]
  simp [padVals, he]

theorem val_leaf {i : ℕ} (hi : i < d.s.chainLen) : d.val (d.kL + i) = d.leafV i := by
  have hl := d.leafVals_length
  rw [kL_eq, k2_eq, k1_eq, show d.b + d.rowVals.length + d.halfVals.length + d.padVals.length + i =
      d.b + (d.rowVals.length + (d.halfVals.length + (d.padVals.length + i))) by omega, val_add, vals_eq]
  repeat rw [List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left]
  rw [List.getD_append _ _ _ _ (by omega)]
  simp [leafVals, List.getD_eq_getElem?_getD, hi]

/-- Pair `p`'s values. -/
theorem val_split {p r : ℕ} (hp : p < d.s.I / 2) (hr : r < 10) :
    d.val (d.ch + 10 * p + r) = (d.splitL p).getD r 0 := by
  have hl := d.splitVals_length
  rw [ch_off, show d.b + (d.rowVals.length + (d.halfVals.length + (d.padVals.length + d.leafVals.length))) +
      10 * p + r =
      d.b + (d.rowVals.length + (d.halfVals.length + (d.padVals.length + (d.leafVals.length + (10 * p + r))))) by omega,
    val_add, vals_eq]
  repeat rw [List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left]
  rw [List.getD_append _ _ _ _ (by omega)]
  exact getD_flatMap_const _ d.splitL_length 0 hp hr

/-- The dot product's values. -/
theorem val_dot {o : ℕ} (ho : o < 3 * d.s.I - 1) : d.val (d.D + o) = d.dotV o := by
  have hl := d.splitVals_length
  rw [D, ch_off, show d.b + (d.rowVals.length + (d.halfVals.length + (d.padVals.length + d.leafVals.length))) +
      10 * (d.s.I / 2) + o = d.b + (d.rowVals.length + (d.halfVals.length + (d.padVals.length + (d.leafVals.length +
      (d.splitVals.length + o))))) by omega, val_add, vals_eq]
  repeat rw [List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left]
  simp [dotVals, List.getD_eq_getElem?_getD, ho]

/-- Lane `l`'s value. -/
theorem val_lane (hf1 : 1 ≤ d.s.folds) {l : ℕ} (hl : l < d.s.I) :
    d.val (oqLane d.ch l) = d.lane l := by
  have hp : l / 2 < d.s.I / 2 := by
    have : d.s.I % 2 = 0 := by
      rw [show d.s.I = 2 ^ d.s.folds from rfl, show d.s.folds = d.s.folds - 1 + 1 by omega,
        pow_succ]
      omega
    omega
  unfold oqLane lane
  split <;> exact d.val_split hp (by omega)

end QD

end
end LeanVM.Guest.B1
