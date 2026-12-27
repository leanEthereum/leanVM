/-
  LeanVM.Guest.B1.LeanPcs.QueriesT

  `lean_pcs_queries`' templates: its body and its loop's, every specialisation found.
-/

module

public import LeanVM.Guest.B1.LeanPcs.PathT
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.lean_pcs_queries__L
import LeanVM.Guest.Data.ValNames.lean_pcs_queries__L_loop0

/-!
# `lean_pcs_queries`, as templates

`lean_pcs_queries(cap, flags, eqw, queries, tabs, n_g)` (`LeanVM/Guest/Program/`) is specialised on its
base (`1` at level 0) and its window count `w`, `1 ≤ w ≤ 4`. Each specialisation has a loop helper.

* `pqMainT loop`: the links allocated, the windows pointer of the record before the first `0`,
  `n_last = n_g / g`, and the loop's first call when `n_g ≠ 1`;
* `pqLoopT base w loop`, one query: `prev = links · xi^LEAN_PCS_REC`; the slot (`open_query`, the
  stacked opening's `oqSlotT`), marked `xi`; the leaf (`pqLeafName base`); the record's windows
  pointer, fold and leaf; the tie's range check and its dispatch over `pqPathNames w`, the
  `3 + QW · w` specialisations of `lean_pcs_path`; the guard and the next call.

`leanPcsQueries_found` is the one kernel evaluation over the 16 names, `leanPcsQueries_shape` each
specialisation's functions with those bodies.
-/

namespace LeanVM.Guest.B1.LeanPcs

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.B1

@[expose] public section

/-! ## The function -/

abbrev pqmCap : V := .n (valf% «lean_pcs_queries» "cap")
abbrev pqmFlags : V := .n (valf% «lean_pcs_queries» "flags")
abbrev pqmEqw : V := .n (valf% «lean_pcs_queries» "eqw")
abbrev pqmQueries : V := .n (valf% «lean_pcs_queries» "queries")
abbrev pqmTabs : V := .n (valf% «lean_pcs_queries» "tabs")
abbrev pqmN : V := .n (valf% «lean_pcs_queries» "n_g")

/-- The links, a record a query after the record before the first. -/
abbrev pqmLinks : V := .n (valf% «lean_pcs_queries» "links")

/-- `n_last = n_g / g`. -/
abbrev pqmNLast : V := .n (valf% «lean_pcs_queries» "n_last")

/-- The function's first value after its parameters. -/
abbrev pqmT : ℕ := valf% «lean_pcs_queries» "links~0"

/-- `lean_pcs_queries`' parameters. -/
def pqMainParams : List V := [pqmCap, pqmFlags, pqmEqw, pqmQueries, pqmTabs, pqmN]

/-- **The function's start**: `(n_g · g)^LEAN_PCS_REC` cells of links, the windows pointer of the
record before the first `0`, `n_last`, the loop's guard `1 + n_g` and start `1`. -/
def pqMainA : List Stmt :=
  [.atom (.const (.n pqmT) (word 2 0)), .atom (.mul (.n (pqmT + 1)) pqmN (.n pqmT)),
    .atom (.mul (.n (pqmT + 2)) (.n (pqmT + 1)) (.n (pqmT + 1))),
    .atom (.mul (.n (pqmT + 3)) (.n (pqmT + 2)) (.n (pqmT + 2))),
    .atom (.mul (.n (pqmT + 4)) (.n (pqmT + 3)) (.n (pqmT + 3))),
    .atom (.hint (.allocDyn pqmLinks (.n (pqmT + 4)))),
    .atom (.const (.n (pqmT + 6)) (word 0 0)), .atom (.load (.n (pqmT + 6)) pqmLinks recWins),
    .atom (.const (.n (pqmT + 7)) oqGInv), .atom (.mul pqmNLast pqmN (.n (pqmT + 7))),
    .atom (.const (.n (pqmT + 9)) (word 1 0)),
    .atom (.add (.n (pqmT + 10)) (.n (pqmT + 9)) pqmN),
    .atom (.const (.n (pqmT + 11)) (word 1 0))]

/-- The loop's arguments after its counter, in the function. -/
def pqMainRest : List V :=
  [pqmN, pqmLinks, pqmQueries, pqmNLast, pqmEqw, pqmTabs, pqmCap, pqmFlags]

/-- **The function's body**: the start, the loop, and `0` returned. -/
def pqMainT (loop : FnId) : List Stmt :=
  pqMainA ⧺ [.callIf (.n (pqmT + 10)) loop (.n (pqmT + 11) :: pqMainRest),
    .atom (.const (.n (pqmT + 12)) (word 0 0)), .ret [.n (pqmT + 12)]]

/-! ## The loop -/

abbrev pqXi : V := .n (valf% «lean_pcs_queries» «_loop0» "xi")
abbrev pqBound : V := .n (valf% «lean_pcs_queries» «_loop0» "bound")
abbrev pqLinks : V := .n (valf% «lean_pcs_queries» «_loop0» "links")
abbrev pqQueries : V := .n (valf% «lean_pcs_queries» «_loop0» "queries")
abbrev pqNLast : V := .n (valf% «lean_pcs_queries» «_loop0» "n_last")
abbrev pqEqw : V := .n (valf% «lean_pcs_queries» «_loop0» "eqw")
abbrev pqTabs : V := .n (valf% «lean_pcs_queries» «_loop0» "tabs")
abbrev pqCap : V := .n (valf% «lean_pcs_queries» «_loop0» "cap")
abbrev pqFlags : V := .n (valf% «lean_pcs_queries» «_loop0» "flags")

/-- The loop helper's parameters. -/
def pqLoopParams : List V :=
  [pqXi, pqBound, pqLinks, pqQueries, pqNLast, pqEqw, pqTabs, pqCap, pqFlags]

/-- The loop's first value after its parameters. -/
abbrev pqT : ℕ := valf% «lean_pcs_queries» «_loop0» "prev~0"

/-- The record before the path's, `links · xi^LEAN_PCS_REC`. -/
abbrev pqPrev : V := .n (valf% «lean_pcs_queries» «_loop0» "prev")

/-- The slot's first value, the hinted `g^slot` (`oqSlotT`). -/
abbrev pqSlot : ℕ := valf% «lean_pcs_queries» «_loop0» "slot[0]"

/-- The hinted tie, `g^c`. -/
abbrev pqTie : V := .n (pqSlot + 1)

/-- The query's record, `queries · g^slot`. -/
abbrev pqQuery : V := .n (pqSlot + 5)

/-- The pointer to the leaf's node. -/
abbrev pqLeaf : V := .n (valf% «lean_pcs_queries» «_loop0» "leaf")

/-- The first value after the leaf: the query's windows pointer. -/
abbrev pqW : ℕ := valf% «lean_pcs_queries» «_loop0» "leaf" + 1

/-- The query's fold. -/
abbrev pqFold : V := .n (pqW + 1)

/-- The path's record, `prev · g^LEAN_PCS_REC`. -/
abbrev pqRec : V := .n (pqW + 7)

/-- What `lean_pcs_path` returns. -/
abbrev pqTied : V := .n (pqW + 8)

/-- The function that hashes a row: `lean_pcs_leaf0` at the base `1`, else `lean_pcs_leaf1`. -/
def pqLeafName (base : ℕ) : FnId := if base = 1 then fn_idx% «lean_pcs_leaf0» else fn_idx% «lean_pcs_leaf1»

/-- `lean_pcs_path`'s specialisations at `w` windows, by the tie. -/
def pqPathNames (w : ℕ) : List FnId := (List.range (3 + qw * w)).map (leanPcsPathName · w)

/-- `lean_pcs_path`'s arguments in the loop. -/
def pqPathArgs : List V := [pqLeaf, pqRec, pqPrev, pqLinks, pqXi, pqTabs, pqCap, pqFlags]

/-- The loop's guard `xi·g + bound` and next counter `xi·g`, from `g`. -/
def pqGuardA (g : ℕ) : List Stmt :=
  [.atom (.const (.n g) (word 2 0)), .atom (.mul (.n (g + 1)) pqXi (.n g)),
    .atom (.add (.n (g + 2)) (.n (g + 1)) pqBound), .atom (.const (.n (g + 3)) (word 2 0)),
    .atom (.mul (.n (g + 4)) pqXi (.n (g + 3)))]

/-- The next call's arguments, from the guard at `g`. -/
def pqNextArgs (g : ℕ) : List V :=
  [.n (g + 4), pqBound, pqLinks, pqQueries, pqNLast, pqEqw, pqTabs, pqCap, pqFlags]

/-- The values of the record's writes, the tie's range check and the path's record, from `pqW`. -/
def pqRecordA (w : ℕ) : List Stmt :=
  [.atom (.load (.n pqW) pqQuery qWins), .atom (.load (.n pqW) pqPrev (leanPcsRec + recWins)),
    .atom (.load pqFold pqQuery qFold), .atom (.load pqFold pqPrev (leanPcsRec + recFold)),
    .atom (.load pqLeaf pqPrev (leanPcsRec + recLeaf)),
    .atom (.const (.n (pqW + 2)) (word (2 ^ (2 + qw * w)) 0)),
    .atom (.rangeCheck pqTie (.n (pqW + 3)) (.n (pqW + 4)) (.n (pqW + 5)) (.n (pqW + 2))),
    .atom (.const (.n (pqW + 6)) (word (2 ^ leanPcsRec) 0)),
    .atom (.mul pqRec pqPrev (.n (pqW + 6)))]

/-- **The loop helper's body but its next call**, one query: the record before, the slot marked
`xi`, the leaf, the record's windows pointer, fold and leaf, the tie below `3 + QW · w` and its
`lean_pcs_path`, the guard. -/
def pqLoopA (base w : ℕ) : List Stmt :=
  [.atom (.mul (.n pqT) pqXi pqXi), .atom (.mul (.n (pqT + 1)) (.n pqT) (.n pqT)),
    .atom (.mul (.n (pqT + 2)) (.n (pqT + 1)) (.n (pqT + 1))),
    .atom (.mul pqPrev pqLinks (.n (pqT + 2)))] ⧺
  oqSlotT pqQueries pqNLast pqXi pqSlot ⧺
  [.call (pqLeafName base) [pqEqw, pqQuery] [pqLeaf]] ⧺
  pqRecordA w ⧺
  [.dispatch pqTie (pqPathNames w) pqPathArgs [pqTied]] ⧺
  pqGuardA (pqW + 9)

/-- **The loop helper's body.** -/
def pqLoopT (base w : ℕ) (loop : FnId) : List Stmt :=
  pqLoopA base w ⧺ [.callIf (.n (pqW + 11)) loop (pqNextArgs (pqW + 9)), .ret []]

/-! ## The specialisations -/

/-- The bases and window counts of `lean_pcs_queries`' specialisations, in the order of `pqNames`. -/
def pqShapes : List (ℕ × ℕ) := [(0, 1), (0, 2), (0, 3), (0, 4), (1, 1), (1, 2), (1, 3), (1, 4)]

/-- The specialisations' indices, `lean_pcs_queries__L{base}_L{w}`. -/
def pqNames : List FnId :=
  [fn_idx% «lean_pcs_queries__L0_L1», fn_idx% «lean_pcs_queries__L0_L2», fn_idx% «lean_pcs_queries__L0_L3»,
    fn_idx% «lean_pcs_queries__L0_L4», fn_idx% «lean_pcs_queries__L1_L1», fn_idx% «lean_pcs_queries__L1_L2»,
    fn_idx% «lean_pcs_queries__L1_L3», fn_idx% «lean_pcs_queries__L1_L4»]

/-- Their loop helpers' indices. -/
def pqLoopNames : List FnId :=
  [fn_idx% «lean_pcs_queries__L0_L1_loop0», fn_idx% «lean_pcs_queries__L0_L2_loop0»,
    fn_idx% «lean_pcs_queries__L0_L3_loop0», fn_idx% «lean_pcs_queries__L0_L4_loop0»,
    fn_idx% «lean_pcs_queries__L1_L1_loop0», fn_idx% «lean_pcs_queries__L1_L2_loop0»,
    fn_idx% «lean_pcs_queries__L1_L3_loop0», fn_idx% «lean_pcs_queries__L1_L4_loop0»]

/-- Specialisation `i`'s body. -/
def pqMainBody (i : ℕ) : List Stmt := pqMainT (pqLoopNames.getD i 0)

/-- Specialisation `i`'s loop helper's body. -/
def pqLoopBody (i : ℕ) : List Stmt :=
  pqLoopT (pqShapes.getD i (0, 0)).1 (pqShapes.getD i (0, 0)).2 (pqLoopNames.getD i 0)

/-- **Every specialisation of `lean_pcs_queries` and its loop helper are the templates**, by the
kernel. -/
theorem leanPcsQueries_found :
    (coreRunB [idx% «lean_pcs_queries__L0_L1», idx% «lean_pcs_queries__L0_L2», idx% «lean_pcs_queries__L0_L3»,
        idx% «lean_pcs_queries__L0_L4», idx% «lean_pcs_queries__L1_L1», idx% «lean_pcs_queries__L1_L2»,
        idx% «lean_pcs_queries__L1_L3», idx% «lean_pcs_queries__L1_L4»]
        (pqNames.getD · 0) (shapeB pqMainParams pqMainBody) &&
      coreRunB [idx% «lean_pcs_queries__L0_L1_loop0», idx% «lean_pcs_queries__L0_L2_loop0»,
        idx% «lean_pcs_queries__L0_L3_loop0», idx% «lean_pcs_queries__L0_L4_loop0»,
        idx% «lean_pcs_queries__L1_L1_loop0», idx% «lean_pcs_queries__L1_L2_loop0»,
        idx% «lean_pcs_queries__L1_L3_loop0», idx% «lean_pcs_queries__L1_L4_loop0»]
        (pqLoopNames.getD · 0) (shapeB pqLoopParams pqLoopBody)) = true := by
  decide +kernel

/-- Where the base `base` at `w` windows is in `pqShapes`. -/
def pqPlace (base w : ℕ) : ℕ := 4 * base + (w - 1)

theorem pqPlace_shape : ∀ base ≤ 1, ∀ w, 1 ≤ w → w ≤ 4 →
    pqPlace base w < 8 ∧ pqShapes.getD (pqPlace base w) (0, 0) = (base, w) := by
  decide

/-- The function of the base `base` at `w` windows. -/
def pqName (base w : ℕ) : FnId := pqNames.getD (pqPlace base w) 0

/-- Its loop helper. -/
def pqLoopName (base w : ℕ) : FnId := pqLoopNames.getD (pqPlace base w) 0

/-- **`lean_pcs_queries` at the base `base` and `w` windows and its loop helper are found with the
templates' bodies.** -/
theorem leanPcsQueries_shape {base w : ℕ} (hb : base ≤ 1) (hw1 : 1 ≤ w) (hw4 : w ≤ 4) :
    (∃ fm, coreProgram.find? (pqName base w) = some fm ∧ fm.params = pqMainParams ∧
      fm.body = pqMainT (pqLoopName base w)) ∧
    ∃ fl, coreProgram.find? (pqLoopName base w) = some fl ∧ fl.params = pqLoopParams ∧
      fl.body = pqLoopT base w (pqLoopName base w) := by
  obtain ⟨hi, hs⟩ := pqPlace_shape base hb w hw1 hw4
  obtain ⟨hm, hl⟩ := Bool.and_eq_true_iff.mp leanPcsQueries_found
  obtain ⟨fm, hfm, hpm, hbm⟩ := coreRunB_shape hm (i := pqPlace base w) hi
  obtain ⟨fl, hfl, hpl, hbl⟩ := coreRunB_shape hl (i := pqPlace base w) hi
  refine ⟨⟨fm, hfm, hpm, hbm⟩, fl, hfl, hpl, ?_⟩
  rw [hbl, pqLoopBody, hs]
  rfl

end

end LeanVM.Guest.B1.LeanPcs
