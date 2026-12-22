/-
  LeanVM.Guest.B1.Pcs.LevelBody

  `pcs_level`'s body as a template, and the kernel's check of its two specializations.
-/

module

public import LeanVM.Guest.B1.Pcs.FoldRounds
public import LeanVM.Guest.B1.Pcs.Records
public import LeanVM.Guest.B1.Whir.Commit
public import LeanVM.Guest.B1.Common.Spec
public import LeanVM.Guest.Data.NameStrings
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.StmtsAppend
import LeanVM.KernelRfl

/-!
# `pcs_level`'s body

`pcs_level(lv, ls, pt, tabs, base, folds)` (`guests/lean_ethereum.py`) is a level of leanPCS's
opening before the final one. Its two specializations, level `0`'s (`base = 1`, `PCS_FOLD_0`
rounds) and a later level's (`base = 0`, `PCS_FOLD` rounds), differ in the constant `g^folds` and
in the tree they call, so one template over the two serves both:

* `levelHead folds`: the level's start read from its record and its counts from its shape, the two
  buffers, the dispatches' range checks, `g^folds`;
* `levelMid`: the fold rounds' dispatch; the next root's two scalars read and absorbed, the
  permutation, the out-of-domain point's dispatch; the out-of-domain value and the query nonce,
  their permutation, its challenge and proof-of-work lane, the inline `grind_check`; the
  positions' dispatch;
* `levelTail tree t`, from the value `t` after the positions' pointer: `λ`'s permutation, its
  inverse, the tree's call and the root's pin, the record's last cells and the next record's
  start.

`levelTable_ok` is the kernel's check that the two specializations' core functions are the
template.
-/

namespace LeanVM.Guest.B1.Pcs

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Guest.Value LeanVM.Protocol LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Whir (FnIs osParams queryGrind)

@[expose] public section

/-! ## The dispatches' arms -/

/-- The fold rounds' arms: `pcs_fold_rounds__L{bits}`, by the grind's bits. -/
def foldArms : List FnId := foldRoundsTable.map (·.2.1)

/-- The out-of-domain point's arms: `squeeze_point_from__L{mu}`, by `mu - PCS_MU_MIN`. -/
def oodArms : List FnId := (List.range pcsMus).map fun m ↦ spfName (m + pcsMuMin)

/-- The depth of the tree of the pair `p` of the guest's `PCS_PAIR_*` tables. -/
def pairDepth (p : ℕ) : ℕ := pcsTab Data.arr_PCS_PAIR_DEPTH p

/-- The depth of the cap of the pair `p`. -/
def pairCap (p : ℕ) : ℕ := pcsTab Data.arr_PCS_PAIR_CAP p

/-- The positions' arms: `level_positions__L{depth}_L{cap}`, by the pair. -/
def positionsArms : List FnId :=
  (List.range pcsPairs).map fun p ↦ specId levelPositionsS [pairDepth p, pairCap p]

/-! ## The template -/

/-- The bound of `assert log(x) < n`: `g^(n - 1)`. -/
def rcBound (n : ℕ) : E := word (Pow.gpowM (n - 1)) 0

/-- `assert log(x) < n`: the bound into `b`, the check's three values after it. -/
def rcT (x b n : ℕ) : List Stmt :=
  [.atom (.const (.n b) (rcBound n)),
    .atom (.rangeCheck (.n x) (.n (b + 1)) (.n (b + 2)) (.n (b + 3)) (.n b))]

/-- **The level's head**: its start from its record `lv` (the value `0`), its counts from its
shape `ls` (the value `1`), the out-of-domain point's and the queries' buffers, the range checks of
what it dispatches on and of the counts it passes on, and `g^folds`. -/
def levelHead (folds : ℕ) : List Stmt :=
  [.atom (.load (.n 4) (.n 0) lvFs), .atom (.load (.n 5) (.n 0) lvCursor),
    .atom (.load (.n 6) (.n 0) lvClaim), .atom (.load (.n 7) (.n 1) lsGrind),
    .atom (.load (.n 8) (.n 1) lsSqz), .atom (.load (.n 9) (.n 1) lsMusel),
    .atom (.load (.n 10) (.n 1) lsPair), .atom (.load (.n 11) (.n 1) lsQ),
    .atom (.load (.n 12) (.n 1) lsNodes), .atom (.load (.n 13) (.n 1) lsW),
    .atom (.hint (.alloc (.n 14) (pcsMuMin + pcsMus))),
    .atom (.hint (.alloc (.n 15) (4 * guest_const% LIG_POS_CAP)))] ⧺
  rcT 7 16 pcsGrindArms ⧺ rcT 9 20 pcsMus ⧺ rcT 10 24 pcsPairs ⧺
  rcT 8 28 (guest_const% PCS_SQZ_CAP) ⧺ rcT 11 32 (2 ^ pcsQBits) ⧺
  rcT 12 36 (2 ^ (pcsCapMin + pcsCaps - 1) + 1) ⧺
  [.atom (.const (.n 40) (word (2 ^ folds) 0))]

/-- **The level's sponge**: the fold rounds, the next root, the out-of-domain point and value, the
query nonce and its grind, the positions. The cursor after the folds is the value `42`, the claim
`43`; the next root's scalars are `44` and `53`, the out-of-domain value `84`, the nonce `93`, the
positions' pointer `177`. -/
def levelMid : List Stmt :=
  [.dispatch (.n 7) foldArms [.n 4, .n 5, .n 6, .n 2, .n 3, .n 40] [.n 41, .n 42, .n 43]] ⧺
  fsNextT (.n 42) 0 44 ⧺ fsNextCellT (.n 42) 1 53 ⧺ stLoadT (.n 41) 56 ⧺ padRunT 61 ⧺
  [permA ([.n 50, .n 52, .n 54, .n 55, .n 62, .n 63, .n 64, .n 65] ++ vRun 56 5) (vRun 66 13) 62] ⧺
  challengeT (.n 66) (.n 67) 79 ⧺
  [addrT 82 (vRun 66 13), .dispatch (.n 9) oodArms [.n 82, .n 81, .n 14] [.n 83]] ⧺
  fsNextT (.n 42) 2 84 ⧺ fsNonceT (.n 42) 3 93 ⧺ stLoadT (.n 83) 102 ⧺
  [permA ([.n 90, .n 92, .n 99, .n 101, .n 62, .n 63, .n 64, .n 65] ++ vRun 102 5) (vRun 107 13)
    62] ⧺
  challengeLanesT (.n 107) (.n 108) 120 ⧺ gcInlineT queryGrind 127 (.n 123) (.n 3) ⧺
  [addrT 176 (vRun 107 13),
    .dispatch (.n 10) positionsArms [.n 126, .n 176, .n 15, .n 3, .n 8] [.n 177]]

/-- **The level's tail**, from the value `t` after the positions' pointer `t - 1`: `λ` at `t + 20`
and its inverse at `t + 24`, the tree `tree`'s root at `t + 26 ..`, pinned to the record's, then
the record's last cells and the next record's start. -/
def levelTail (tree : FnId) (t : ℕ) : List Stmt :=
  stLoadT (.n (t - 1)) t ⧺
  [permA (rateIns 0 [] 62 ++ vRun t 5) (vRun (t + 5) 13) 62] ⧺
  challengeT (.n (t + 5)) (.n (t + 6)) (t + 18) ⧺
  [.atom (.const (.n (t + 21)) (word 1 0)),
    .call fn_idx% «is_zero» [.n (t + 20)] [.n (t + 22)],
    .atom (.add (.n (t + 23)) (.n (t + 20)) (.n (t + 22))),
    .atom (.mul (.n (t + 21)) (.n (t + 24)) (.n (t + 23))),
    .atom (.load (.n (t + 25)) (.n 1) lsCap),
    .call tree [.n 15, .n 2, .n 3, .n 11, .n 12, .n (t + 25), .n 13]
      [.n (t + 26), .n (t + 27), .n (t + 28)],
    .atom (.load (.n (t + 29)) (.n 0) lvRootLo),
    .atom (.const (.n (t + 30)) (word 1 0 1)),
    .atom (.mul (.n (t + 31)) (.n (t + 26)) (.n (t + 30))),
    .atom (.const (.n (t + 32)) (word 0 1)),
    .atom (.mul (.n (t + 33)) (.n (t + 27)) (.n (t + 32))),
    .atom (.add (.n (t + 34)) (.n (t + 31)) (.n (t + 33))),
    .atom (.assertEq (.n (t + 29)) (.n (t + 34))),
    .atom (.load (.n (t + 35)) (.n 0) lvRootHi),
    .atom (.assertEq (.n (t + 35)) (.n (t + 28))),
    .atom (.load (.n 15) (.n 0) lvQueries),
    .atom (.load (.n (t + 20)) (.n 0) lvLam),
    .atom (.load (.n (t + 24)) (.n 0) lvLamInv),
    .atom (.mul (.n (t + 36)) (.n (t + 20)) (.n (t + 20))),
    .call fn_idx% «pcs_power» [.n (t + 20), .n 11] [.n (t + 37)],
    .atom (.mul (.n (t + 38)) (.n (t + 36)) (.n (t + 37))),
    .atom (.load (.n (t + 38)) (.n 0) lvScale),
    .atom (.load (.n 14) (.n 0) lvOod),
    addrT (t + 39) (vRun (t + 5) 13),
    .atom (.load (.n (t + 39)) (.n 0) (pcsLv + lvFs)),
    .atom (.const (.n (t + 40)) (word 16 0)),
    .atom (.mul (.n (t + 41)) (.n 42) (.n (t + 40))),
    .atom (.load (.n (t + 41)) (.n 0) (pcsLv + lvCursor)),
    .atom (.mul (.n (t + 42)) (.n (t + 20)) (.n 84)),
    .atom (.add (.n (t + 43)) (.n 43) (.n (t + 42))),
    .atom (.load (.n (t + 43)) (.n 0) (pcsLv + lvClaim)),
    .atom (.load (.n 44) (.n 0) (pcsLv + lvRootLo)),
    .atom (.load (.n 53) (.n 0) (pcsLv + lvRootHi)),
    .ret []]

/-- **`pcs_level`'s body** at `folds` fold rounds and the tree `tree`. -/
def levelBody (folds : ℕ) (tree : FnId) : List Stmt :=
  levelHead folds ⧺ levelMid ⧺ levelTail tree 178

/-- The specializations of `pcs_level`: the base, the fold rounds, the function and its tree. -/
def levelTable : List (ℕ × ℕ × FnId × FnId) :=
  [(1, pcsFold0, fn_idx% «pcs_level__L1_L6», fn_idx% «pcs_tree__L1_L6»),
    (0, pcsFold, fn_idx% «pcs_level__L0_L5», fn_idx% «pcs_tree__L0_L5»)]

/-- **Both specializations' core functions are the template.** -/
theorem levelTable_ok : ∀ e ∈ levelTable, FnIs e.2.2.1 (osParams 4) (levelBody e.2.1 e.2.2.2) :=
  List.forall_mem_cons.2 ⟨⟨_, find% «pcs_level__L1_L6», rfl, by kernel_rfl⟩,
  List.forall_mem_cons.2 ⟨⟨_, find% «pcs_level__L0_L5», rfl, by kernel_rfl⟩,
  List.forall_mem_nil _⟩⟩

end
end LeanVM.Guest.B1.Pcs
