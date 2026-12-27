/-
  LeanVM.Guest.B1.LeanPcs.Shape

  The guest's `LEAN_PCS_*` shape tables are leanPCS's levels, for every size:
  one kernel check.
-/

module

public import LeanVM.Protocol.LeanPcs.Ladder
public import LeanVM.Guest.Data.Consts
public import LeanVM.Core.Compiled
public import LeanVM.Guest.GuestConst

/-!
# The guest's leanPCS shape tables

The guest runs every size of a leanPCS opening on one level code, which reads a size's levels from a
shape record (`lean_pcs_shape`, `LeanVM/Guest/Program/`). That record is written from the `LEAN_PCS_*` tables,
one row a size from `LEAN_PCS_MIN_VARIABLES`, a level's value at `size · LEAN_PCS_MAX_LEVELS + level`. The
tables are the deployed placeholders, as the source data holds them (`Data.arr_LEAN_PCS_*`); nothing here
is trusted.

A level's numbers that the verifier's levels fix are `LeanVM.Protocol.LeanPcs.Ladder`'s (`levelQueries`,
`levelFoldGrind`, `levelDepth`, `levelVars`, `levelWidth`). The guest's own are closed forms here:

* `levelCapDepth n i`: the depth of the cap level `i`'s paths are walked into;
* `levelPair n i`: the guest's index of the pair of that tree's depth and its cap's;
* `levelWindows n i`: the windows of `QW` levels a path walks below the cap;
* `levelSqueezes n i`: the words level `i`'s positions are squeezed from.

`SizeTables n` and `LevelTables n i` say that a size's and a level's rows of the tables are these numbers, within the bounds the guest's dispatches take. **`tablesCheck_all`** decides them for the seventeen sizes, and `sizeTables`, `levelTables`, `constTables` read them; a fact of one is read by its name (`(levelTables h16 h32 hi).pair_lt`, `constTables.fold_eq`).
-/

@[expose] public section

namespace LeanVM.Guest.B1.LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Guest LeanVM.Core _root_.LeanPcs

/-! ## The constants -/

/-- `QW`: the levels of a path's window. -/
abbrev qw : ℕ := guest_const% QW

/-- `LEAN_PCS_MIN_VARIABLES`. -/
abbrev leanPcsMinVars : ℕ := guest_const% LEAN_PCS_MIN_VARIABLES

/-- `LEAN_PCS_MAX_VARIABLES`. -/
abbrev leanPcsMaxVars : ℕ := guest_const% LEAN_PCS_MAX_VARIABLES

/-- `LEAN_PCS_MAX_LEVELS`: the rows of a size in the per-level tables. -/
abbrev leanPcsMaxLevels : ℕ := guest_const% LEAN_PCS_MAX_LEVELS

/-- `LEAN_PCS_FOLD_0`: level `0`'s fold rounds. -/
abbrev leanPcsFold0 : ℕ := guest_const% LEAN_PCS_FOLD_0

/-- `LEAN_PCS_FOLD`: a later level's fold rounds. -/
abbrev leanPcsFold : ℕ := guest_const% LEAN_PCS_FOLD

/-- `LEAN_PCS_GRIND_ARMS`: the fold grinds the guest dispatches on, from `0` bits. -/
abbrev leanPcsGrindArms : ℕ := guest_const% LEAN_PCS_GRIND_ARMS

/-- `LEAN_PCS_WINDOWS`: the most windows a path walks. -/
abbrev leanPcsWindows : ℕ := guest_const% LEAN_PCS_WINDOWS

/-- `LEAN_PCS_CAP_MIN`: the least depth of a cap. -/
abbrev leanPcsCapMin : ℕ := guest_const% LEAN_PCS_CAP_MIN

/-- `LEAN_PCS_CAPS`: the cap depths the guest dispatches on, from `LEAN_PCS_CAP_MIN`. -/
abbrev leanPcsCaps : ℕ := guest_const% LEAN_PCS_CAPS

/-- `LEAN_PCS_LEVEL_MU_MIN`: the least variables a level before the final one leaves. -/
abbrev leanPcsMuMin : ℕ := guest_const% LEAN_PCS_LEVEL_MU_MIN

/-- `LEAN_PCS_MUS`: the variable counts the guest dispatches on, from `LEAN_PCS_LEVEL_MU_MIN`. -/
abbrev leanPcsMus : ℕ := guest_const% LEAN_PCS_MUS

/-- `LEAN_PCS_YR_CAP`: the most variables of a final polynomial. -/
abbrev leanPcsYrCap : ℕ := guest_const% LEAN_PCS_YR_CAP

/-- `LEAN_PCS_PAIRS`: the pairs of a tree's depth and its cap's the guest dispatches on. -/
abbrev leanPcsPairs : ℕ := guest_const% LEAN_PCS_PAIRS

/-- `LEAN_PCS_STREAM_CAP`: the scalars of an opening proof, zero padded to it. -/
abbrev leanPcsStreamCap : ℕ := guest_const% LEAN_PCS_STREAM_CAP

/-- `LEAN_PCS_Q_BITS`: a query count is below `2^LEAN_PCS_Q_BITS`. -/
abbrev leanPcsQBits : ℕ := guest_const% LEAN_PCS_Q_BITS

/-- `RES_BATCH`: the queries `level_residual` batches. -/
abbrev leanPcsResBatch : ℕ := guest_const% RES_BATCH

/-! ## The guest's own numbers of a level -/

/-- The depth of the cap level `i`'s paths are walked into: the least, from `LEAN_PCS_CAP_MIN`, that
leaves whole windows below. -/
def levelCapDepth (n i : ℕ) : ℕ := leanPcsCapMin + (levelDepth n i - leanPcsCapMin) % qw

/-- The windows of `QW` levels a path of level `i` walks below the cap. -/
def levelWindows (n i : ℕ) : ℕ := (levelDepth n i - levelCapDepth n i) / qw

/-- The words level `i`'s positions are squeezed from, `192 / depth` positions a word. -/
def levelSqueezes (n i : ℕ) : ℕ :=
  (levelQueries n i + 192 / levelDepth n i - 1) / (192 / levelDepth n i)

/-! ## The tables -/

/-- Entry `i` of a constant array, its low limb, read by the recursors for the kernel. -/
def leanPcsTab (a : List (ℕ × ℕ × ℕ)) (i : ℕ) : ℕ := (elemR a i (0, 0, 0)).1

/-- The row of level `i` of `2^n` words in the per-level tables. -/
def leanPcsRow (n i : ℕ) : ℕ := (n - leanPcsMinVars) * leanPcsMaxLevels + i

/-- The pair of level `i`'s tree's depth and its cap's, as the guest's index into `LEAN_PCS_PAIR_DEPTH`
and `LEAN_PCS_PAIR_CAP`: what its positions' decoder is dispatched on. -/
def levelPair (n i : ℕ) : ℕ := leanPcsTab Data.arr_LEAN_PCS_PAIR (leanPcsRow n i)

/-- **The constants are the verifier's**: the sizes, the most claims of a statement, the version,
the two fold counts and the two leaf widths. -/
def ConstTables : Prop :=
  leanPcsMinVars = minVariables ∧ leanPcsMaxVars = maxVariables ∧
    guest_const% LEAN_PCS_MAX_CLAIMS = maxClaimsPerStatement ∧ guest_const% LEAN_PCS_VERSION = version ∧
    leanPcsFold0 = levelFold 0 ∧ leanPcsFold = levelFold 1 ∧
    guest_const% LANES_0 = levelWidth 0 ∧ 3 * guest_const% LEAN_PCS_ROW = levelWidth 1

instance : Decidable ConstTables := by unfold ConstTables; infer_instance

namespace ConstTables

theorem fold0_eq (h : ConstTables) : leanPcsFold0 = levelFold 0 := h.2.2.2.2.1
theorem fold_eq (h : ConstTables) : leanPcsFold = levelFold 1 := h.2.2.2.2.2.1

end ConstTables

/-- **A size's rows**: its levels, within `LEAN_PCS_MAX_LEVELS`, and its final polynomial's variables,
within `LEAN_PCS_YR_CAP`. -/
def SizeTables (n : ℕ) : Prop :=
  leanPcsTab Data.arr_LEAN_PCS_LEVELS (n - leanPcsMinVars) = levelCount n ∧ levelCount n ≤ leanPcsMaxLevels ∧
    leanPcsTab Data.arr_LEAN_PCS_YR (n - leanPcsMinVars) = residualVars n ∧ residualVars n ≤ leanPcsYrCap

instance (n : ℕ) : Decidable (SizeTables n) := by unfold SizeTables; infer_instance

namespace SizeTables

variable {n : ℕ}

theorem levels_eq (h : SizeTables n) : leanPcsTab Data.arr_LEAN_PCS_LEVELS (n - leanPcsMinVars) = levelCount n :=
  h.1
theorem yr_eq (h : SizeTables n) : leanPcsTab Data.arr_LEAN_PCS_YR (n - leanPcsMinVars) = residualVars n :=
  h.2.2.1

end SizeTables

/-- **A level's row**: its queries, its fold grind, its tree's depth and its cap's through the pair
it dispatches on, its windows, its squeezes and the variables it leaves, each within the bound its
dispatch takes. -/
def LevelTables (n i : ℕ) : Prop :=
  leanPcsTab Data.arr_LEAN_PCS_Q (leanPcsRow n i) = levelQueries n i ∧ levelQueries n i < 2 ^ leanPcsQBits ∧
    leanPcsTab Data.arr_LEAN_PCS_GRIND (leanPcsRow n i) = levelFoldGrind n i ∧
    levelFoldGrind n i < leanPcsGrindArms ∧
    levelPair n i < leanPcsPairs ∧
    leanPcsTab Data.arr_LEAN_PCS_PAIR_DEPTH (levelPair n i) = levelDepth n i ∧
    leanPcsTab Data.arr_LEAN_PCS_PAIR_CAP (levelPair n i) = levelCapDepth n i ∧
    leanPcsTab Data.arr_LEAN_PCS_CAPD (leanPcsRow n i) = levelCapDepth n i ∧
    leanPcsCapMin ≤ levelCapDepth n i ∧ levelCapDepth n i < leanPcsCapMin + leanPcsCaps ∧
    leanPcsTab Data.arr_LEAN_PCS_W (leanPcsRow n i) = levelWindows n i ∧
    1 ≤ levelWindows n i ∧ levelWindows n i ≤ leanPcsWindows ∧
    levelCapDepth n i + qw * levelWindows n i = levelDepth n i ∧
    leanPcsTab Data.arr_LEAN_PCS_SQZ (leanPcsRow n i) = levelSqueezes n i ∧
    leanPcsTab Data.arr_LEAN_PCS_MU (leanPcsRow n i) = levelVars n i ∧
    (i + 1 < levelCount n → leanPcsMuMin ≤ levelVars n i ∧ levelVars n i < leanPcsMuMin + leanPcsMus)

instance (n i : ℕ) : Decidable (LevelTables n i) := by unfold LevelTables; infer_instance

namespace LevelTables

variable {n i : ℕ}

theorem queries_eq (h : LevelTables n i) :
    leanPcsTab Data.arr_LEAN_PCS_Q (leanPcsRow n i) = levelQueries n i := h.1
theorem queries_lt (h : LevelTables n i) : levelQueries n i < 2 ^ leanPcsQBits := h.2.1
theorem grind_eq (h : LevelTables n i) :
    leanPcsTab Data.arr_LEAN_PCS_GRIND (leanPcsRow n i) = levelFoldGrind n i := h.2.2.1
theorem grind_lt (h : LevelTables n i) : levelFoldGrind n i < leanPcsGrindArms := h.2.2.2.1
theorem pair_lt (h : LevelTables n i) : levelPair n i < leanPcsPairs := h.2.2.2.2.1
theorem pairDepth_eq (h : LevelTables n i) :
    leanPcsTab Data.arr_LEAN_PCS_PAIR_DEPTH (levelPair n i) = levelDepth n i := h.2.2.2.2.2.1
theorem pairCap_eq (h : LevelTables n i) :
    leanPcsTab Data.arr_LEAN_PCS_PAIR_CAP (levelPair n i) = levelCapDepth n i := h.2.2.2.2.2.2.1
theorem capDepth_eq (h : LevelTables n i) :
    leanPcsTab Data.arr_LEAN_PCS_CAPD (leanPcsRow n i) = levelCapDepth n i := h.2.2.2.2.2.2.2.1
theorem capMin_le (h : LevelTables n i) : leanPcsCapMin ≤ levelCapDepth n i := h.2.2.2.2.2.2.2.2.1
theorem capDepth_lt (h : LevelTables n i) :
    levelCapDepth n i < leanPcsCapMin + leanPcsCaps := h.2.2.2.2.2.2.2.2.2.1
theorem windows_eq (h : LevelTables n i) :
    leanPcsTab Data.arr_LEAN_PCS_W (leanPcsRow n i) = levelWindows n i := h.2.2.2.2.2.2.2.2.2.2.1
theorem windows_pos (h : LevelTables n i) : 1 ≤ levelWindows n i := h.2.2.2.2.2.2.2.2.2.2.2.1
theorem windows_le (h : LevelTables n i) :
    levelWindows n i ≤ leanPcsWindows := h.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem depth_eq (h : LevelTables n i) :
    levelCapDepth n i + qw * levelWindows n i = levelDepth n i := h.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem squeezes_eq (h : LevelTables n i) :
    leanPcsTab Data.arr_LEAN_PCS_SQZ (leanPcsRow n i) = levelSqueezes n i := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem vars_eq (h : LevelTables n i) :
    leanPcsTab Data.arr_LEAN_PCS_MU (leanPcsRow n i) = levelVars n i := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem vars_bounds (h : LevelTables n i) :
    i + 1 < levelCount n → leanPcsMuMin ≤ levelVars n i ∧ levelVars n i < leanPcsMuMin + leanPcsMus :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

end LevelTables

/-- Whether a size's rows and each of its levels' are the verifier's. -/
def tablesCheck (n : ℕ) : Bool :=
  decide (SizeTables n) && (List.range (levelCount n)).all fun i ↦ decide (LevelTables n i)

theorem constTables : ConstTables := by decide +kernel

/-- **The guest's shape tables are the verifier's levels**, for the seventeen sizes. -/
theorem tablesCheck_all : sizes.all tablesCheck = true := by decide +kernel

private theorem tablesCheck_of {n : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) : tablesCheck n = true :=
  List.all_eq_true.mp tablesCheck_all n (mem_sizes h16 h32)

/-- **A size's rows of the guest's tables**, for `16 ≤ n ≤ 32`. -/
theorem sizeTables {n : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) : SizeTables n :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp (tablesCheck_of h16 h32)).1

/-- **A level's row of the guest's tables**, for `16 ≤ n ≤ 32` and a level of `2^n` words. -/
theorem levelTables {n i : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) (hi : i < levelCount n) :
    LevelTables n i :=
  of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp (tablesCheck_of h16 h32)).2 i
    (List.mem_range.mpr hi))

/-- A level's queries are fewer than `2^LEAN_PCS_Q_BITS`. -/
theorem levelQueries_lt {n i : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) (hi : i < levelCount n) :
    levelQueries n i < 512 :=
  (levelTables h16 h32 hi).queries_lt

end LeanVM.Guest.B1.LeanPcs

end
