/-
  LeanVM.Guest.B1.LeanPcs.LevelBody

  `lean_pcs_level`'s body as a template, and the kernel's check of its two specializations.
-/

module

public import LeanVM.Guest.B1.LeanPcs.FoldRounds
public import LeanVM.Guest.B1.LeanPcs.Records
public import LeanVM.Guest.B1.Whir.Commit
public import LeanVM.Guest.B1.Common.Spec
public import LeanVM.Guest.Data.NameStrings
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«lean_pcs_level__L»
import LeanVM.Guest.B1.Common.Find
import LeanVM.Core.StmtsAppend
import LeanVM.KernelRfl

/-!
# `lean_pcs_level`'s body

`lean_pcs_level(lv, ls, pt, tabs, base, folds)` (`LeanVM/Guest/Program/`) is a level of leanPCS's
opening before the final one. Its two specializations, level `0`'s (`base = 1`, `LEAN_PCS_FOLD_0`
rounds) and a later level's (`base = 0`, `LEAN_PCS_FOLD` rounds), differ in the constant `g^folds` and
in the tree they call, so one template over the two serves both:

* `LevelV`: the body's values by name, the same numbers in both specializations
  (`scripts/val-names/names.tsv`); a sub-template's values are its first one's and offsets from it;
* `levelHead folds`: the level's start read from its record and its counts from its shape, the two
  buffers, the dispatches' range checks, `g^folds`;
* `levelMid`: the fold rounds' dispatch; the next root's two scalars read and absorbed, the
  permutation, the out-of-domain point's dispatch; the out-of-domain value and the query nonce,
  their permutation, its challenge and proof-of-work lane, the inline `grind_check`; the squeezes'
  count, the stored one times `g^2`, and the positions' dispatch;
* `levelTail tree`: `λ`'s permutation, its inverse, the tree's call and the root's pin (`pinT`),
  the record's last cells and the next record's start.

`levelTable_ok` is the kernel's check that the two specializations' core functions are the
template.
-/

namespace LeanVM.Guest.B1.LeanPcs

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Core.Value LeanVM.Protocol LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Whir (FnIs osParams queryGrind)

@[expose] public section

/-! ## The dispatches' arms -/

/-- The fold rounds' arms: `lean_pcs_fold_rounds__L{bits}`, by the grind's bits. -/
def foldArms : List FnId := foldRoundsTable.map (·.2.1)

/-- The out-of-domain point's arms: `squeeze_point_from__L{mu}`, by `mu - LEAN_PCS_LEVEL_MU_MIN`. -/
def oodArms : List FnId := (List.range leanPcsMus).map fun m ↦ spfName (m + leanPcsMuMin)

/-- The depth of the tree of the pair `p` of the guest's `LEAN_PCS_PAIR_*` tables. -/
def pairDepth (p : ℕ) : ℕ := leanPcsTab Data.arr_LEAN_PCS_PAIR_DEPTH p

/-- The depth of the cap of the pair `p`. -/
def pairCap (p : ℕ) : ℕ := leanPcsTab Data.arr_LEAN_PCS_PAIR_CAP p

/-- The positions' arms: `level_positions__L{depth}_L{cap}`, by the pair. -/
def positionsArms : List FnId :=
  (List.range leanPcsPairs).map fun p ↦ specId levelPositionsS [pairDepth p, pairCap p]

/-! ## The values -/

namespace LevelV

/-- The parameters: the record, the shape, the point's buffer and the tables. -/
abbrev lv : ℕ := valf% «lean_pcs_level» "lv"
abbrev ls : ℕ := valf% «lean_pcs_level» "ls"
abbrev pt : ℕ := valf% «lean_pcs_level» "pt"
abbrev tabs : ℕ := valf% «lean_pcs_level» "tabs"

/-- The record's sponge, cursor and claim; the shape's grind selector, squeezes less two, selector
of the variables left, pair and queries' count, and its windows' selector; the out-of-domain
point's buffer and the queries'. -/
abbrev fs0 : ℕ := valf% «lean_pcs_level» "fs0@1"
abbrev cur : ℕ := valf% «lean_pcs_level» "cursor@1"
abbrev claim : ℕ := valf% «lean_pcs_level» "claim@1"
abbrev grind : ℕ := valf% «lean_pcs_level» "grind_g"
abbrev stored : ℕ := valf% «lean_pcs_level» "stored"
abbrev musel : ℕ := valf% «lean_pcs_level» "musel"
abbrev pair : ℕ := valf% «lean_pcs_level» "pair"
abbrev nq : ℕ := valf% «lean_pcs_level» "n_g"
abbrev wsel : ℕ := valf% «lean_pcs_level» "wsel"
abbrev ood : ℕ := valf% «lean_pcs_level» "ood"
abbrev queries : ℕ := valf% «lean_pcs_level» "queries"

/-- The first value of each range check: of the grind selector, the selector of the variables
left, the pair, the stored squeezes and the queries' count. -/
abbrev rcGrind : ℕ := valf% «lean_pcs_level» "grind_g.rc"
abbrev rcMusel : ℕ := valf% «lean_pcs_level» "musel.rc"
abbrev rcPair : ℕ := valf% «lean_pcs_level» "pair.rc"
abbrev rcStored : ℕ := valf% «lean_pcs_level» "stored.rc"
abbrev rcNq : ℕ := valf% «lean_pcs_level» "n_g.rc"

/-- `g^folds`, and what the fold rounds return: the sponge's pointer, the cursor and the claim. -/
abbrev foldG : ℕ := valf% «lean_pcs_level» "folds_g"
abbrev p1 : ℕ := valf% «lean_pcs_level» "fs0@2"
abbrev cur1 : ℕ := valf% «lean_pcs_level» "cursor@2"
abbrev claim1 : ℕ := valf% «lean_pcs_level» "claim@2"

/-- The next root's two scalars, each the first value of its pack; the loaded capacity, the
padding run and its first zero; the permutation's run, its challenge's first value and the
challenge (the out-of-domain point's first coordinate), the run's pointer, and the pointer the
out-of-domain point's squeezes return. -/
abbrev x0 : ℕ := valf% «lean_pcs_level» "root_lo"
abbrev x1 : ℕ := valf% «lean_pcs_level» "root_hi"
abbrev cap1 : ℕ := valf% «lean_pcs_level» "sz.cap"
abbrev pad : ℕ := valf% «lean_pcs_level» "pad"
abbrev zero : ℕ := pad + 1
abbrev sz : ℕ := valf% «lean_pcs_level» "sz[0]"
abbrev zChal : ℕ := valf% «lean_pcs_level» "sz.chal"
abbrev zFirst : ℕ := zChal + 2
abbrev q1 : ℕ := valf% «lean_pcs_level» "sz.ptr"
abbrev p2 : ℕ := valf% «lean_pcs_level» "zp"

/-- The out-of-domain value and the query nonce, each the first value of its pack; the loaded
capacity; the permutation's run, its lanes' first value, its proof-of-work lane and its challenge;
the inline grind's first value; the run's pointer. -/
abbrev y0 : ℕ := valf% «lean_pcs_level» "ood_y"
abbrev nn : ℕ := valf% «lean_pcs_level» "nonce"
abbrev cap2 : ℕ := valf% «lean_pcs_level» "sq.cap"
abbrev sq : ℕ := valf% «lean_pcs_level» "sq[0]"
abbrev lanes : ℕ := valf% «lean_pcs_level» "sq.lanes"
abbrev pow0 : ℕ := lanes + 3
abbrev word0 : ℕ := lanes + 6
abbrev grind0 : ℕ := valf% «lean_pcs_level» "grind[0]"
abbrev q2 : ℕ := valf% «lean_pcs_level» "sq.ptr"

/-- `g^2`, the squeezes' count and the pointer the positions return; the loaded capacity, `λ`'s
permutation's run, its challenge's first value and `λ`. -/
abbrev sqzTwo : ℕ := valf% «lean_pcs_level» "sqz_two"
abbrev sqzG : ℕ := valf% «lean_pcs_level» "sqz_g"
abbrev p3 : ℕ := valf% «lean_pcs_level» "fs0@3"
abbrev cap3 : ℕ := valf% «lean_pcs_level» "sl.cap"
abbrev sl : ℕ := valf% «lean_pcs_level» "sl[0]"
abbrev lamChal : ℕ := valf% «lean_pcs_level» "sl.chal"
abbrev lam : ℕ := lamChal + 2

/-- `1`, `λ`'s zero flag, their sum with `λ` and its inverse; the cap's selector and the tree's
root; the first value of the root's pin. -/
abbrev one : ℕ := valf% «lean_pcs_level» "one"
abbrev lamZero : ℕ := valf% «lean_pcs_level» "lam_zero"
abbrev lamSum : ℕ := valf% «lean_pcs_level» "lam_sum"
abbrev lamInv : ℕ := valf% «lean_pcs_level» "lam_inv"
abbrev capsel : ℕ := valf% «lean_pcs_level» "capsel"
abbrev r0 : ℕ := valf% «lean_pcs_level» "r0"
abbrev r1 : ℕ := valf% «lean_pcs_level» "r1"
abbrev r2 : ℕ := valf% «lean_pcs_level» "r2"
abbrev pin : ℕ := valf% «lean_pcs_level» "pin_lo"

/-- `λ^2`, `λ` to the queries' count and the scale; the pointer to `λ`'s permutation's run; `g^4`
and the next cursor; `λ` times the out-of-domain value and the next claim. -/
abbrev lamSq : ℕ := valf% «lean_pcs_level» "lam_sq"
abbrev lamPow : ℕ := valf% «lean_pcs_level» "lam_pow"
abbrev scale : ℕ := valf% «lean_pcs_level» "scale"
abbrev q3 : ℕ := valf% «lean_pcs_level» "sl.ptr"
abbrev gFour : ℕ := valf% «lean_pcs_level» "g4"
abbrev curNext : ℕ := valf% «lean_pcs_level» "cursor@3"
abbrev lamY : ℕ := valf% «lean_pcs_level» "lam_ood"
abbrev claimNext : ℕ := valf% «lean_pcs_level» "claim@3"

end LevelV

/-! ## The template -/

/-- The bound of `assert log(x) < n`: `g^(n - 1)`. -/
def rcBound (n : ℕ) : E := word (Pow.gpowM (n - 1)) 0

theorem rcBound_eq_gen_pow {n : ℕ} (hn : n - 1 < 2 ^ 20) : rcBound n = gen ^ (n - 1) :=
  word_gpowM hn

/-- `assert log(x) < n`: the bound into `b`, the check's three values after it. -/
def rcT (x b n : ℕ) : List Stmt :=
  [.atom (.const (.n b) (rcBound n)),
    .atom (.rangeCheck (.n x) (.n (b + 1)) (.n (b + 2)) (.n (b + 3)) (.n b))]

/-- **The root's pin**: the record's two root scalars are `r0 · y⁻¹ + r1 · y` and `r2`, the cells
of the root a tree returned. Its seven values from `b` on. -/
def pinT (lv r0 r1 r2 b : ℕ) : List Stmt :=
  [.atom (.load (.n b) (.n lv) lvRootLo), .atom (.const (.n (b + 1)) (word 1 0 1)),
    .atom (.mul (.n (b + 2)) (.n r0) (.n (b + 1))), .atom (.const (.n (b + 3)) (word 0 1)),
    .atom (.mul (.n (b + 4)) (.n r1) (.n (b + 3))),
    .atom (.add (.n (b + 5)) (.n (b + 2)) (.n (b + 4))), .atom (.assertEq (.n b) (.n (b + 5))),
    .atom (.load (.n (b + 6)) (.n lv) lvRootHi), .atom (.assertEq (.n (b + 6)) (.n r2))]

/-- The rate cells of the next root's two scalars. -/
def rootRate : List V :=
  [.n (LevelV.x0 + 6), .n (LevelV.x0 + 8), .n (LevelV.x1 + 1), .n (LevelV.x1 + 2)]

/-- The rate cells of the out-of-domain value and of the query nonce. -/
def queryRate : List V :=
  [.n (LevelV.y0 + 6), .n (LevelV.y0 + 8), .n (LevelV.nn + 6), .n (LevelV.nn + 8)]

/-- **The level's head**: its start from its record `lv`, its counts from its shape `ls`, the
out-of-domain point's and the queries' buffers, the range checks of what it dispatches on and of
the counts it passes on, and `g^folds`. The squeezes are stored less two. -/
def levelHead (folds : ℕ) : List Stmt :=
  [.atom (.load (.n LevelV.fs0) (.n LevelV.lv) lvFs),
    .atom (.load (.n LevelV.cur) (.n LevelV.lv) lvCursor),
    .atom (.load (.n LevelV.claim) (.n LevelV.lv) lvClaim),
    .atom (.load (.n LevelV.grind) (.n LevelV.ls) lsGrind),
    .atom (.load (.n LevelV.stored) (.n LevelV.ls) lsSqz),
    .atom (.load (.n LevelV.musel) (.n LevelV.ls) lsMusel),
    .atom (.load (.n LevelV.pair) (.n LevelV.ls) lsPair),
    .atom (.load (.n LevelV.nq) (.n LevelV.ls) lsQ),
    .atom (.load (.n LevelV.wsel) (.n LevelV.ls) lsW),
    .atom (.hint (.alloc (.n LevelV.ood) (leanPcsMuMin + leanPcsMus))),
    .atom (.hint (.alloc (.n LevelV.queries) (4 * guest_const% LIG_POS_CAP)))] ⧺
  rcT LevelV.grind LevelV.rcGrind leanPcsGrindArms ⧺ rcT LevelV.musel LevelV.rcMusel leanPcsMus ⧺
  rcT LevelV.pair LevelV.rcPair leanPcsPairs ⧺
  rcT LevelV.stored LevelV.rcStored (guest_const% LEAN_PCS_SQZ_CAP - 2) ⧺
  rcT LevelV.nq LevelV.rcNq (2 ^ leanPcsQBits) ⧺
  [.atom (.const (.n LevelV.foldG) (word (2 ^ folds) 0))]

/-- The level's sponge up to the query permutation's lanes: the fold rounds, the next root and the
out-of-domain point, the out-of-domain value and the query nonce. -/
def levelMidA : List Stmt :=
  [.dispatch (.n LevelV.grind) foldArms
    [.n LevelV.fs0, .n LevelV.cur, .n LevelV.claim, .n LevelV.pt, .n LevelV.tabs, .n LevelV.foldG]
    [.n LevelV.p1, .n LevelV.cur1, .n LevelV.claim1]] ⧺
  fsNextT (.n LevelV.cur1) 0 LevelV.x0 ⧺ fsNextCellT (.n LevelV.cur1) 1 LevelV.x1 ⧺
  stLoadT (.n LevelV.p1) LevelV.cap1 ⧺ padRunT LevelV.pad ⧺
  [permA (rateIns 2 rootRate LevelV.zero ++ vRun LevelV.cap1 5) (vRun LevelV.sz 13)
    LevelV.zero] ⧺
  challengeT (.n LevelV.sz) (.n (LevelV.sz + 1)) LevelV.zChal ⧺
  [addrT LevelV.q1 (vRun LevelV.sz 13),
    .dispatch (.n LevelV.musel) oodArms [.n LevelV.q1, .n LevelV.zFirst, .n LevelV.ood]
      [.n LevelV.p2]] ⧺
  fsNextT (.n LevelV.cur1) 2 LevelV.y0 ⧺ fsNonceT (.n LevelV.cur1) 3 LevelV.nn ⧺
  stLoadT (.n LevelV.p2) LevelV.cap2 ⧺
  [permA (rateIns 2 queryRate LevelV.zero ++ vRun LevelV.cap2 5) (vRun LevelV.sq 13)
    LevelV.zero] ⧺
  challengeLanesT (.n LevelV.sq) (.n (LevelV.sq + 1)) LevelV.lanes

/-- The squeezes and the positions, after the inline grind: the query permutation's pointer, the
squeezes' count, the stored one times `g^2`, and the positions' dispatch. -/
def levelMidB : List Stmt :=
  [addrT LevelV.q2 (vRun LevelV.sq 13), .atom (.const (.n LevelV.sqzTwo) (word 4 0)),
    .atom (.mul (.n LevelV.sqzG) (.n LevelV.stored) (.n LevelV.sqzTwo)),
    .dispatch (.n LevelV.pair) positionsArms
      [.n LevelV.word0, .n LevelV.q2, .n LevelV.queries, .n LevelV.tabs, .n LevelV.sqzG]
      [.n LevelV.p3]]

/-- **The level's sponge**: the fold rounds, the next root, the out-of-domain point and value, the
query nonce and its grind, the positions. -/
def levelMid : List Stmt :=
  levelMidA ⧺ gcInlineT queryGrind LevelV.grind0 (.n LevelV.pow0) (.n LevelV.tabs) ⧺ levelMidB

/-- **The level's tail**: `λ` and its inverse, the tree `tree`'s root, pinned to the record's,
then the record's last cells and the next record's start. -/
def levelTail (tree : FnId) : List Stmt :=
  stLoadT (.n LevelV.p3) LevelV.cap3 ⧺
  [permA (rateIns 0 [] LevelV.zero ++ vRun LevelV.cap3 5) (vRun LevelV.sl 13) LevelV.zero] ⧺
  challengeT (.n LevelV.sl) (.n (LevelV.sl + 1)) LevelV.lamChal ⧺
  [.atom (.const (.n LevelV.one) (word 1 0)),
    .call fn_idx% «is_zero» [.n LevelV.lam] [.n LevelV.lamZero],
    .atom (.add (.n LevelV.lamSum) (.n LevelV.lam) (.n LevelV.lamZero)),
    .atom (.mul (.n LevelV.one) (.n LevelV.lamInv) (.n LevelV.lamSum)),
    .atom (.load (.n LevelV.capsel) (.n LevelV.ls) lsCap),
    .call tree
      [.n LevelV.queries, .n LevelV.pt, .n LevelV.tabs, .n LevelV.nq, .n LevelV.capsel,
        .n LevelV.wsel]
      [.n LevelV.r0, .n LevelV.r1, .n LevelV.r2]] ⧺
  pinT LevelV.lv LevelV.r0 LevelV.r1 LevelV.r2 LevelV.pin ⧺
  [.atom (.load (.n LevelV.queries) (.n LevelV.lv) lvQueries),
    .atom (.load (.n LevelV.lam) (.n LevelV.lv) lvLam),
    .atom (.load (.n LevelV.lamInv) (.n LevelV.lv) lvLamInv),
    .atom (.mul (.n LevelV.lamSq) (.n LevelV.lam) (.n LevelV.lam)),
    .call fn_idx% «lean_pcs_power» [.n LevelV.lam, .n LevelV.nq] [.n LevelV.lamPow],
    .atom (.mul (.n LevelV.scale) (.n LevelV.lamSq) (.n LevelV.lamPow)),
    .atom (.load (.n LevelV.scale) (.n LevelV.lv) lvScale),
    .atom (.load (.n LevelV.ood) (.n LevelV.lv) lvOod),
    addrT LevelV.q3 (vRun LevelV.sl 13),
    .atom (.load (.n LevelV.q3) (.n LevelV.lv) (leanPcsLv + lvFs)),
    .atom (.const (.n LevelV.gFour) (word 16 0)),
    .atom (.mul (.n LevelV.curNext) (.n LevelV.cur1) (.n LevelV.gFour)),
    .atom (.load (.n LevelV.curNext) (.n LevelV.lv) (leanPcsLv + lvCursor)),
    .atom (.mul (.n LevelV.lamY) (.n LevelV.lam) (.n LevelV.y0)),
    .atom (.add (.n LevelV.claimNext) (.n LevelV.claim1) (.n LevelV.lamY)),
    .atom (.load (.n LevelV.claimNext) (.n LevelV.lv) (leanPcsLv + lvClaim)),
    .atom (.load (.n LevelV.x0) (.n LevelV.lv) (leanPcsLv + lvRootLo)),
    .atom (.load (.n LevelV.x1) (.n LevelV.lv) (leanPcsLv + lvRootHi)),
    .ret []]

/-- **`lean_pcs_level`'s body** at `folds` fold rounds and the tree `tree`. -/
def levelBody (folds : ℕ) (tree : FnId) : List Stmt :=
  levelHead folds ⧺ levelMid ⧺ levelTail tree

/-- The specializations of `lean_pcs_level`: the base, the fold rounds, the function and its tree. -/
def levelTable : List (ℕ × ℕ × FnId × FnId) :=
  [(1, leanPcsFold0, fn_idx% «lean_pcs_level__L1_L6», fn_idx% «lean_pcs_tree__L1_L6»),
    (0, leanPcsFold, fn_idx% «lean_pcs_level__L0_L5», fn_idx% «lean_pcs_tree__L0_L5»)]

/-- **Both specializations' core functions are the template.** -/
theorem levelTable_ok : ∀ e ∈ levelTable, FnIs e.2.2.1 (osParams 4) (levelBody e.2.1 e.2.2.2) :=
  List.forall_mem_cons.2 ⟨⟨_, find% «lean_pcs_level__L1_L6», rfl, by kernel_rfl⟩,
  List.forall_mem_cons.2 ⟨⟨_, find% «lean_pcs_level__L0_L5», rfl, by kernel_rfl⟩,
  List.forall_mem_nil _⟩⟩

end
end LeanVM.Guest.B1.LeanPcs
