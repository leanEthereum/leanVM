/-
  LeanVM.Guest.B1.Pcs.Shape

  The guest's `PCS_*` shape tables are leanPCS's levels, for every size:
  one kernel check.
-/

module

public import LeanVM.Protocol.Pcs.Ladder
public import LeanVM.Guest.Data.Consts
public import LeanVM.Core.Compiled
public import LeanVM.Guest.GuestConst

/-!
# The guest's leanPCS shape tables

The guest runs every size of a leanPCS opening on one level code, which reads a size's levels from a
shape record (`pcs_shape`, `LeanVM/Guest/Program/`). That record is written from the `PCS_*` tables,
one row a size from `PCS_MIN_VARIABLES`, a level's value at `size · PCS_MAX_LEVELS + level`. The
tables are the deployed placeholders, as the source data holds them (`Data.arr_PCS_*`); nothing here
is trusted.

A level's numbers that the verifier's levels fix are `LeanVM.Protocol.Pcs.Ladder`'s (`levelQueries`,
`levelFoldGrind`, `levelDepth`, `levelVars`, `levelWidth`). The guest's own are closed forms here:

* `levelCapDepth n i`: the depth of the cap level `i`'s paths are walked into;
* `levelPair n i`: the guest's index of the pair of that tree's depth and its cap's;
* `levelWindows n i`: the windows of `QW` levels a path walks below the cap;
* `levelSqueezes n i`: the words level `i`'s positions are squeezed from.

`SizeTables n` and `LevelTables n i` say that a size's and a level's rows of the tables are these numbers, within the bounds the guest's dispatches take. **`tablesCheck_all`** decides them for the seventeen sizes, and `sizeTables`, `levelTables`, `constTables` read them; a fact of one is read by its name (`(levelTables h16 h32 hi).pair_lt`, `constTables.fold_eq`).
-/

@[expose] public section

namespace LeanVM.Guest.B1.Pcs

open LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Guest LeanVM.Core LeanPcs

/-! ## The constants -/

/-- `QW`: the levels of a path's window. -/
abbrev qw : ℕ := guest_const% QW

/-- `PCS_MIN_VARIABLES`. -/
abbrev pcsMinVars : ℕ := guest_const% PCS_MIN_VARIABLES

/-- `PCS_MAX_VARIABLES`. -/
abbrev pcsMaxVars : ℕ := guest_const% PCS_MAX_VARIABLES

/-- `PCS_MAX_LEVELS`: the rows of a size in the per-level tables. -/
abbrev pcsMaxLevels : ℕ := guest_const% PCS_MAX_LEVELS

/-- `PCS_FOLD_0`: level `0`'s fold rounds. -/
abbrev pcsFold0 : ℕ := guest_const% PCS_FOLD_0

/-- `PCS_FOLD`: a later level's fold rounds. -/
abbrev pcsFold : ℕ := guest_const% PCS_FOLD

/-- `PCS_GRIND_ARMS`: the fold grinds the guest dispatches on, from `0` bits. -/
abbrev pcsGrindArms : ℕ := guest_const% PCS_GRIND_ARMS

/-- `PCS_WINDOWS`: the most windows a path walks. -/
abbrev pcsWindows : ℕ := guest_const% PCS_WINDOWS

/-- `PCS_CAP_MIN`: the least depth of a cap. -/
abbrev pcsCapMin : ℕ := guest_const% PCS_CAP_MIN

/-- `PCS_CAPS`: the cap depths the guest dispatches on, from `PCS_CAP_MIN`. -/
abbrev pcsCaps : ℕ := guest_const% PCS_CAPS

/-- `PCS_LEVEL_MU_MIN`: the least variables a level before the final one leaves. -/
abbrev pcsMuMin : ℕ := guest_const% PCS_LEVEL_MU_MIN

/-- `PCS_MUS`: the variable counts the guest dispatches on, from `PCS_LEVEL_MU_MIN`. -/
abbrev pcsMus : ℕ := guest_const% PCS_MUS

/-- `PCS_YR_CAP`: the most variables of a final polynomial. -/
abbrev pcsYrCap : ℕ := guest_const% PCS_YR_CAP

/-- `PCS_PAIRS`: the pairs of a tree's depth and its cap's the guest dispatches on. -/
abbrev pcsPairs : ℕ := guest_const% PCS_PAIRS

/-- `PCS_STREAM_CAP`: the scalars of an opening, zero padded to it. -/
abbrev pcsStreamCap : ℕ := guest_const% PCS_STREAM_CAP

/-- `PCS_Q_BITS`: a query count is below `2^PCS_Q_BITS`. -/
abbrev pcsQBits : ℕ := guest_const% PCS_Q_BITS

/-- `RES_BATCH`: the queries `level_residual` batches. -/
abbrev pcsResBatch : ℕ := guest_const% RES_BATCH

/-! ## The guest's own numbers of a level -/

/-- The depth of the cap level `i`'s paths are walked into: the least, from `PCS_CAP_MIN`, that
leaves whole windows below. -/
def levelCapDepth (n i : ℕ) : ℕ := pcsCapMin + (levelDepth n i - pcsCapMin) % qw

/-- The windows of `QW` levels a path of level `i` walks below the cap. -/
def levelWindows (n i : ℕ) : ℕ := (levelDepth n i - levelCapDepth n i) / qw

/-- The words level `i`'s positions are squeezed from, `192 / depth` positions a word. -/
def levelSqueezes (n i : ℕ) : ℕ :=
  (levelQueries n i + 192 / levelDepth n i - 1) / (192 / levelDepth n i)

/-! ## The tables -/

/-- Entry `i` of a constant array, its low limb, read by the recursors for the kernel. -/
def pcsTab (a : List (ℕ × ℕ × ℕ)) (i : ℕ) : ℕ := (elemR a i (0, 0, 0)).1

/-- The row of level `i` of `2^n` words in the per-level tables. -/
def pcsRow (n i : ℕ) : ℕ := (n - pcsMinVars) * pcsMaxLevels + i

/-- The pair of level `i`'s tree's depth and its cap's, as the guest's index into `PCS_PAIR_DEPTH`
and `PCS_PAIR_CAP`: what its positions' decoder is dispatched on. -/
def levelPair (n i : ℕ) : ℕ := pcsTab Data.arr_PCS_PAIR (pcsRow n i)

/-- **The constants are the verifier's**: the sizes, the most claims of a statement, the version,
the two fold counts and the two leaf widths. -/
def ConstTables : Prop :=
  pcsMinVars = minVariables ∧ pcsMaxVars = maxVariables ∧
    guest_const% PCS_MAX_CLAIMS = maxClaimsPerStatement ∧ guest_const% PCS_VERSION = version ∧
    pcsFold0 = levelFold 0 ∧ pcsFold = levelFold 1 ∧
    guest_const% LANES_0 = levelWidth 0 ∧ 3 * guest_const% PCS_ROW = levelWidth 1

instance : Decidable ConstTables := by unfold ConstTables; infer_instance

namespace ConstTables

theorem minVars_eq (h : ConstTables) : pcsMinVars = minVariables := h.1
theorem maxVars_eq (h : ConstTables) : pcsMaxVars = maxVariables := h.2.1
theorem maxClaims_eq (h : ConstTables) : guest_const% PCS_MAX_CLAIMS = maxClaimsPerStatement :=
  h.2.2.1
theorem version_eq (h : ConstTables) : guest_const% PCS_VERSION = version := h.2.2.2.1
theorem fold0_eq (h : ConstTables) : pcsFold0 = levelFold 0 := h.2.2.2.2.1
theorem fold_eq (h : ConstTables) : pcsFold = levelFold 1 := h.2.2.2.2.2.1
theorem lanes0_eq (h : ConstTables) : guest_const% LANES_0 = levelWidth 0 := h.2.2.2.2.2.2.1
theorem row_eq (h : ConstTables) : 3 * guest_const% PCS_ROW = levelWidth 1 := h.2.2.2.2.2.2.2

end ConstTables

/-- **A size's rows**: its levels, within `PCS_MAX_LEVELS`, and its final polynomial's variables,
within `PCS_YR_CAP`. -/
def SizeTables (n : ℕ) : Prop :=
  pcsTab Data.arr_PCS_LEVELS (n - pcsMinVars) = levelCount n ∧ levelCount n ≤ pcsMaxLevels ∧
    pcsTab Data.arr_PCS_YR (n - pcsMinVars) = residualVars n ∧ residualVars n ≤ pcsYrCap

instance (n : ℕ) : Decidable (SizeTables n) := by unfold SizeTables; infer_instance

namespace SizeTables

variable {n : ℕ}

theorem levels_eq (h : SizeTables n) : pcsTab Data.arr_PCS_LEVELS (n - pcsMinVars) = levelCount n :=
  h.1
theorem levels_le (h : SizeTables n) : levelCount n ≤ pcsMaxLevels := h.2.1
theorem yr_eq (h : SizeTables n) : pcsTab Data.arr_PCS_YR (n - pcsMinVars) = residualVars n :=
  h.2.2.1
theorem yr_le (h : SizeTables n) : residualVars n ≤ pcsYrCap := h.2.2.2

end SizeTables

/-- **A level's row**: its queries, its fold grind, its tree's depth and its cap's through the pair
it dispatches on, its windows, its squeezes and the variables it leaves, each within the bound its
dispatch takes. -/
def LevelTables (n i : ℕ) : Prop :=
  pcsTab Data.arr_PCS_Q (pcsRow n i) = levelQueries n i ∧ levelQueries n i < 2 ^ pcsQBits ∧
    pcsTab Data.arr_PCS_GRIND (pcsRow n i) = levelFoldGrind n i ∧
    levelFoldGrind n i < pcsGrindArms ∧
    levelPair n i < pcsPairs ∧
    pcsTab Data.arr_PCS_PAIR_DEPTH (levelPair n i) = levelDepth n i ∧
    pcsTab Data.arr_PCS_PAIR_CAP (levelPair n i) = levelCapDepth n i ∧
    pcsTab Data.arr_PCS_CAPD (pcsRow n i) = levelCapDepth n i ∧
    pcsCapMin ≤ levelCapDepth n i ∧ levelCapDepth n i < pcsCapMin + pcsCaps ∧
    pcsTab Data.arr_PCS_W (pcsRow n i) = levelWindows n i ∧
    1 ≤ levelWindows n i ∧ levelWindows n i ≤ pcsWindows ∧
    levelCapDepth n i + qw * levelWindows n i = levelDepth n i ∧
    pcsTab Data.arr_PCS_SQZ (pcsRow n i) = levelSqueezes n i ∧
    pcsTab Data.arr_PCS_MU (pcsRow n i) = levelVars n i ∧
    (i + 1 < levelCount n → pcsMuMin ≤ levelVars n i ∧ levelVars n i < pcsMuMin + pcsMus)

instance (n i : ℕ) : Decidable (LevelTables n i) := by unfold LevelTables; infer_instance

namespace LevelTables

variable {n i : ℕ}

theorem queries_eq (h : LevelTables n i) :
    pcsTab Data.arr_PCS_Q (pcsRow n i) = levelQueries n i := h.1
theorem queries_lt (h : LevelTables n i) : levelQueries n i < 2 ^ pcsQBits := h.2.1
theorem grind_eq (h : LevelTables n i) :
    pcsTab Data.arr_PCS_GRIND (pcsRow n i) = levelFoldGrind n i := h.2.2.1
theorem grind_lt (h : LevelTables n i) : levelFoldGrind n i < pcsGrindArms := h.2.2.2.1
theorem pair_lt (h : LevelTables n i) : levelPair n i < pcsPairs := h.2.2.2.2.1
theorem pairDepth_eq (h : LevelTables n i) :
    pcsTab Data.arr_PCS_PAIR_DEPTH (levelPair n i) = levelDepth n i := h.2.2.2.2.2.1
theorem pairCap_eq (h : LevelTables n i) :
    pcsTab Data.arr_PCS_PAIR_CAP (levelPair n i) = levelCapDepth n i := h.2.2.2.2.2.2.1
theorem capDepth_eq (h : LevelTables n i) :
    pcsTab Data.arr_PCS_CAPD (pcsRow n i) = levelCapDepth n i := h.2.2.2.2.2.2.2.1
theorem capMin_le (h : LevelTables n i) : pcsCapMin ≤ levelCapDepth n i := h.2.2.2.2.2.2.2.2.1
theorem capDepth_lt (h : LevelTables n i) :
    levelCapDepth n i < pcsCapMin + pcsCaps := h.2.2.2.2.2.2.2.2.2.1
theorem windows_eq (h : LevelTables n i) :
    pcsTab Data.arr_PCS_W (pcsRow n i) = levelWindows n i := h.2.2.2.2.2.2.2.2.2.2.1
theorem windows_pos (h : LevelTables n i) : 1 ≤ levelWindows n i := h.2.2.2.2.2.2.2.2.2.2.2.1
theorem windows_le (h : LevelTables n i) :
    levelWindows n i ≤ pcsWindows := h.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem depth_eq (h : LevelTables n i) :
    levelCapDepth n i + qw * levelWindows n i = levelDepth n i := h.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem squeezes_eq (h : LevelTables n i) :
    pcsTab Data.arr_PCS_SQZ (pcsRow n i) = levelSqueezes n i := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem vars_eq (h : LevelTables n i) :
    pcsTab Data.arr_PCS_MU (pcsRow n i) = levelVars n i := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem vars_bounds (h : LevelTables n i) :
    i + 1 < levelCount n → pcsMuMin ≤ levelVars n i ∧ levelVars n i < pcsMuMin + pcsMus :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

end LevelTables

/-- Whether a size's rows and each of its levels' are the verifier's. -/
def tablesCheck (n : ℕ) : Bool :=
  decide (SizeTables n) && (List.range (levelCount n)).all fun i ↦ decide (LevelTables n i)

theorem constTables : ConstTables := by decide +kernel

/-- **The guest's shape tables are the verifier's levels**, for the seventeen sizes. -/
theorem tablesCheck_all : (List.range' 16 17).all tablesCheck = true := by decide +kernel

private theorem tablesCheck_of {n : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) : tablesCheck n = true :=
  List.all_eq_true.mp tablesCheck_all n (List.mem_range'_1.mpr ⟨h16, by omega⟩)

/-- **A size's rows of the guest's tables**, for `16 ≤ n ≤ 32`. -/
theorem sizeTables {n : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) : SizeTables n :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp (tablesCheck_of h16 h32)).1

/-- **A level's row of the guest's tables**, for `16 ≤ n ≤ 32` and a level of `2^n` words. -/
theorem levelTables {n i : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) (hi : i < levelCount n) :
    LevelTables n i :=
  of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp (tablesCheck_of h16 h32)).2 i
    (List.mem_range.mpr hi))

/-- A level's queries are fewer than `2^PCS_QBITS`. -/
theorem levelQueries_lt {n i : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) (hi : i < levelCount n) :
    levelQueries n i < 512 :=
  (levelTables h16 h32 hi).queries_lt

end LeanVM.Guest.B1.Pcs

end
