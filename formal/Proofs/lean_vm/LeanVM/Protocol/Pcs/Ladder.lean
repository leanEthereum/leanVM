/-
  LeanVM.Protocol.Pcs.Ladder

  The levels of a leanPCS opening at the rate exponent `1`, in closed form, for every size.
-/

module

public import Common.FieldLaws
public import Spec.Schemes.LeanPcsVerifier

/-!
# leanPCS's levels at the rate exponent `1`

`LeanPcs.ladder n 1` is tabulated: its shape is computed (`ladderShape`) and its query counts and
fold grinds read from tables. For `16 ≤ n ≤ 32` it is `levelsOf n` (**`ladder_eq`**, one kernel
check of the seventeen sizes): `levelCount n = (n - 2) / 5` levels, level `i` folding `levelFold i`
variables (`6` then `5`) at the rate exponent `levelRate i` (`1`, then `4 i - 1`), with
`levelQueries n i` queries and a fold grind of `levelFoldGrind n i` bits, the tables' entries.

What a run of the opening meets, in these terms:

* `levelVars n i`: the variables left after level `i`'s folds, `residualVars n` after the last
  (`levelVars_last`), the final polynomial's;
* `levelDepth n i`: the height of the tree level `i` opens, the bits of its query positions
  (`levelHeight_zero`, `levelHeight_succ`: the heights the program commits to);
* `levelWidth i`: the words of a leaf of that tree, `64` then `96`;
* `level_bounds`: every level's counts within fixed bounds, decided once.
-/

@[expose] public section

namespace LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier

/-! ## The closed form -/

/-- The levels of `2^n` words. -/
def levelCount (n : ℕ) : ℕ := (n - 2) / 5

/-- The variables level `i` folds: the lanes at level `0`, then `subsequentFold`. -/
def levelFold (i : ℕ) : ℕ := if i = 0 then Whir.initialFold else subsequentFold

/-- The rate exponent of level `i` at the rate exponent `1`. -/
def levelRate (i : ℕ) : ℕ := if i = 0 then 1 else 4 * i - 1

/-- The queries of level `i`, the table's entry. -/
def levelQueries (n i : ℕ) : ℕ :=
  ((queryTable.getD 0 []).getD (n - minVariables) []).getD i 0

/-- The bits of the fold grind of level `i`, the table's entry. -/
def levelFoldGrind (n i : ℕ) : ℕ :=
  ((foldGrindingTable.getD 0 []).getD (n - minVariables) []).getD i 0

/-- Level `i` of `2^n` words. -/
def levelAt (n i : ℕ) : Level :=
  ⟨⟨levelFold i, levelRate i, levelQueries n i⟩, levelFoldGrind n i⟩

/-- The levels of `2^n` words at the rate exponent `1`, in closed form. -/
def levelsOf (n : ℕ) : List Level := (List.range (levelCount n)).map (levelAt n)

/-- Whether `ladder n 1` is `levelsOf n`. -/
def ladderCheck (n : ℕ) : Bool := decide (ladder n 1 = some (levelsOf n))

theorem ladderCheck_all : (List.range' 16 17).all ladderCheck = true := by decide +kernel

/-- **The levels of `2^n` words at the rate exponent `1` are `levelsOf n`**, for `16 ≤ n ≤ 32`. -/
theorem ladder_eq {n : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) : ladder n 1 = some (levelsOf n) :=
  of_decide_eq_true
    (List.all_eq_true.mp ladderCheck_all n (List.mem_range'_1.mpr ⟨h16, by omega⟩))

theorem length_levelsOf (n : ℕ) : (levelsOf n).length = levelCount n := by
  simp [levelsOf]

/-- There are two to six levels. -/
theorem levelCount_bounds {n : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) :
    2 ≤ levelCount n ∧ levelCount n ≤ 6 := by
  unfold levelCount
  omega

/-- The levels start with level `0`. -/
theorem levelsOf_eq_cons {n : ℕ} (h16 : 16 ≤ n) :
    levelsOf n = levelAt n 0 :: (List.range' 1 (levelCount n - 1)).map (levelAt n) := by
  obtain ⟨k, hk⟩ : ∃ k, levelCount n = k + 1 := ⟨levelCount n - 1, by unfold levelCount; omega⟩
  rw [levelsOf, hk, List.range_succ_eq_map, List.map_cons, List.map_map, Nat.add_sub_cancel,
    List.range'_eq_map_range, List.map_map]
  refine congrArg _ (List.map_congr_left fun i _ ↦ ?_)
  simp only [Function.comp_apply, Nat.succ_eq_add_one, Nat.add_comm]

/-! ## What a run of the opening meets -/

/-- The variables left after the folds of level `i`. -/
def levelVars (n i : ℕ) : ℕ := n - 6 - 5 * i

/-- The variables of the final polynomial. -/
def residualVars (n : ℕ) : ℕ := (n - 2) % 5 + 1

/-- The height of the tree level `i` opens: the bits of its query positions. -/
def levelDepth (n i : ℕ) : ℕ := levelVars n i + levelRate i

/-- The words of a leaf of the tree level `i` opens. -/
def levelWidth (i : ℕ) : ℕ := if i = 0 then 2 ^ Whir.initialFold else 3 * 2 ^ subsequentFold

/-- Level `i`'s folds leave `levelVars n i` variables. -/
theorem levelVars_succ (n i : ℕ) : levelVars n (i + 1) = levelVars n i - levelFold (i + 1) := by
  simp only [levelVars, levelFold, subsequentFold, Nat.succ_ne_zero, ↓reduceIte]
  omega

theorem levelVars_zero (n : ℕ) : levelVars n 0 = n - levelFold 0 := by
  simp [levelVars, levelFold, Whir.initialFold]

/-- **The last level leaves the final polynomial's variables**, one to five of them. -/
theorem levelVars_last {n : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) :
    levelVars n (levelCount n - 1) = residualVars n ∧ 1 ≤ residualVars n ∧ residualVars n ≤ 5 := by
  unfold levelVars levelCount residualVars
  omega

/-- The height of the tree of level `0`, the commitment's. -/
theorem levelHeight_zero (n : ℕ) : levelHeight n (levelAt n 0).whir = levelDepth n 0 := by
  simp [levelHeight, levelAt, levelDepth, levelVars, levelFold, levelRate, Whir.initialFold]

/-- The height of the tree the program commits to after the folds of level `i`: level `i + 1`'s. -/
theorem levelHeight_succ (n i : ℕ) :
    levelHeight (levelVars n i) (levelAt n (i + 1)).whir = levelDepth n (i + 1) := by
  simp only [levelHeight, levelAt, levelDepth, levelVars, levelFold, levelRate, subsequentFold,
    Nat.succ_ne_zero, ↓reduceIte]
  omega

theorem levelWidth_zero : levelWidth 0 = 64 := rfl

theorem levelWidth_succ (i : ℕ) : levelWidth (i + 1) = 96 := rfl

/-- The width of the leaves the program commits to before level `i + 1`. -/
theorem width_levelAt_succ (n i : ℕ) :
    3 * 2 ^ (levelAt n (i + 1)).whir.fold = levelWidth (i + 1) := rfl

/-! ## Bounds -/

/-- Whether every level of `2^n` words has `1` to `292` queries, a fold grind of at most `16` bits,
and a tree of height `8` to `27`. -/
def levelBoundsCheck (n : ℕ) : Bool :=
  (List.range (levelCount n)).all fun i ↦
    decide (1 ≤ levelQueries n i ∧ levelQueries n i ≤ 292 ∧ levelFoldGrind n i ≤ 16 ∧
      8 ≤ levelDepth n i ∧ levelDepth n i ≤ 27)

theorem levelBoundsCheck_all : (List.range' 16 17).all levelBoundsCheck = true := by
  decide +kernel

/-- **Every level's counts are within fixed bounds**: `1` to `292` queries, a fold grind of at most
`16` bits, a tree of height `8` to `27`. -/
theorem level_bounds {n i : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) (hi : i < levelCount n) :
    1 ≤ levelQueries n i ∧ levelQueries n i ≤ 292 ∧ levelFoldGrind n i ≤ 16 ∧
      8 ≤ levelDepth n i ∧ levelDepth n i ≤ 27 :=
  of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp levelBoundsCheck_all n (List.mem_range'_1.mpr ⟨h16, by omega⟩)) i
    (List.mem_range.mpr hi))

end LeanPcs

end
