/-
  LeanVM.Guest.B1.LeanPcs.PathT

  `lean_pcs_path`'s template: one body in the tie and the window count, every specialisation found.
-/

module

public import LeanVM.Guest.B1.LeanPcs.WalkT
public import LeanVM.Guest.B1.LeanPcs.ShakeT
public import LeanVM.Guest.B1.LeanPcs.Records
public import LeanVM.Guest.B1.Common.Family
public import LeanVM.Guest.B1.Opening.QueriesT
public import LeanVM.Guest.ExpTables
public import LeanVM.Core.StmtsAppend
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.lean_pcs_path__L

/-!
# `lean_pcs_path`, as one template

`lean_pcs_path(leaf, rec, prev, links, xi, tabs, cap, flags)` (`LeanVM/Guest/Program/`) is specialised on
its tie `c` and its window count `w`: `c < 3 + QW · w`, `1 ≤ w ≤ 4`. Its helpers `lean_pcs_reach`,
`lean_pcs_same`, `lean_pcs_merge`, `lean_pcs_parted` and `lean_pcs_walk` are inlined, so a body is one of three shapes:

* `ppReachT c w`, `c < 2`: the first path or one past the previous cap leaf, hashed whole
  (`leanPcsWalkT`) into its cap leaf;
* `ppSameT w`, `c = 2`: the windows, the fold and the leaf's node of the path before;
* `ppMergeT d w`, `c = 3 + d`: the positions part at bit `ppB d` of window `ppI w d` (`ppPartedT`,
  against the path before and against the hinted owner), the path is hashed up to that level
  (`leanPcsWalkT` then `ppPartT`, a `shake_part`), and its node there is the owner's sibling
  (`lean_pcs_same_digest`).

`leanPcsPathT c w` is the body, `leanPcsPath_found` the one kernel evaluation over the 72 names, and
`leanPcsPath_shape` each specialisation's function with that body.
-/

namespace LeanVM.Guest.B1.LeanPcs

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.B1

@[expose] public section

/-! ## The parameters -/

abbrev ppLeaf : V := .n (valf% «lean_pcs_path» "leaf")
abbrev ppRec : V := .n (valf% «lean_pcs_path» "rec")
abbrev ppPrev : V := .n (valf% «lean_pcs_path» "prev")
abbrev ppLinks : V := .n (valf% «lean_pcs_path» "links")
abbrev ppXi : V := .n (valf% «lean_pcs_path» "xi")
abbrev ppTabs : V := .n (valf% «lean_pcs_path» "tabs")
abbrev ppCap : V := .n (valf% «lean_pcs_path» "cap")
abbrev ppFlags : V := .n (valf% «lean_pcs_path» "flags")

/-- The path's windows pointer, `rec[REC_WINS]`: the first value of every shape. -/
abbrev ppWins : V := .n (valf% «lean_pcs_path» "wins")

/-- The first value after the windows pointer. -/
abbrev ppF : ℕ := valf% «lean_pcs_path» "wins" + 1

/-- `lean_pcs_path`'s parameters. -/
def ppParams : List V := [ppLeaf, ppRec, ppPrev, ppLinks, ppXi, ppTabs, ppCap, ppFlags]

/-- `LEAN_PCS_PART_ARMS`: `shake_part`'s arms. -/
abbrev leanPcsPartArms : ℕ := guest_const% LEAN_PCS_PART_ARMS

/-! ## The node above the walked windows -/

/-- The value through which the node above `w` walked windows is read, the walk from `c`: the
leaf's pointer for none, else the last window's run. -/
def pwTopV (leaf : V) (c w : ℕ) : V := if w = 0 then leaf else .n (pwRun c (w - 1))

/-- Where that node starts behind `pwTopV`. -/
def pwTopOff (w : ℕ) : ℕ := if w = 0 then 0 else leanPcsTop

/-! ## A whole path: `lean_pcs_reach` -/

/-- Where `lean_pcs_reach`'s walk starts: after the first tie's check or the cap tie's. -/
def ppReachK (c : ℕ) : ℕ := if c = 0 then ppF + 2 else ppF + 8

/-- The first value after `lean_pcs_reach`'s walk. -/
def ppReachE (c w : ℕ) : ℕ := pwEnd (ppReachK c) w

/-- **`lean_pcs_reach`**, `c < 2`: the cap leaf's index, the first tie's `xi = 1` or the cap tie's range
check against the previous index, the walk, the leaf's flag and node, and the record's rest. -/
def ppReachT (c w : ℕ) : List Stmt :=
  [.atom (.load ppWins ppRec recWins), .atom (.load (.n ppF) ppWins w)] ⧺
  (if c = 0 then [.atom (.const (.n (ppF + 1)) (word 1 0)), .atom (.assertEq ppXi (.n (ppF + 1)))]
    else [.atom (.load (.n (ppF + 1)) ppPrev recWins), .atom (.const (.n (ppF + 2)) oqGInv),
      .atom (.mul (.n (ppF + 3)) (.n ppF) (.n (ppF + 2))),
      .atom (.load (.n (ppF + 4)) (.n (ppF + 1)) w),
      .atom (.rangeCheck (.n (ppF + 4)) (.n (ppF + 5)) (.n (ppF + 6)) (.n (ppF + 7))
        (.n (ppF + 3)))]) ⧺
  leanPcsWalkT ppLeaf ppWins ppRec w (ppReachK c) ⧺
  [.atom (.mul (.n (ppReachE c w)) ppFlags (.n ppF)),
    .atom (.const (.n (ppReachE c w + 1)) (word 1 0)),
    .atom (.load (.n (ppReachE c w + 1)) (.n (ppReachE c w)) 0),
    .atom (.mul (.n (ppReachE c w + 2)) (.n ppF) (.n ppF)),
    .atom (.mul (.n (ppReachE c w + 3)) (.n (ppReachE c w + 2)) (.n ppF)),
    .atom (.mul (.n (ppReachE c w + 4)) ppCap (.n (ppReachE c w + 3)))] ⧺
  ((List.range 3).map fun j ↦ ([
    .atom (.load (.n (ppReachE c w + 5 + j)) (pwTopV ppLeaf (ppReachK c) w) (pwTopOff w + j)),
    .atom (.load (.n (ppReachE c w + 5 + j)) (.n (ppReachE c w + 4)) j)] : List Stmt)).flatten ⧺
  [.atom (.const (.n (ppReachE c w + 8)) (word 1 0)),
    .atom (.load (.n (ppReachE c w + 8)) ppRec recRest)]

/-! ## The position of the path before: `lean_pcs_same` -/

/-- The first value after `lean_pcs_same`'s windows. -/
def ppSameA (w : ℕ) : ℕ := ppF + 1 + 2 * (w + 1)

/-- **`lean_pcs_same`**: the `w + 1` windows, the fold and the leaf's node are the previous record's. -/
def ppSameT (w : ℕ) : List Stmt :=
  [.atom (.load ppWins ppRec recWins), .atom (.load (.n ppF) ppPrev recWins)] ⧺
  ((List.range (w + 1)).map fun j ↦ ([.atom (.load (.n (ppF + 1 + 2 * j)) ppWins j),
    .atom (.load (.n (ppF + 2 + 2 * j)) (.n ppF) j),
    .atom (.assertEq (.n (ppF + 1 + 2 * j)) (.n (ppF + 2 + 2 * j)))] : List Stmt)).flatten ⧺
  [.atom (.load (.n (ppSameA w)) ppRec recFold), .atom (.load (.n (ppSameA w + 1)) ppPrev recFold),
    .atom (.assertEq (.n (ppSameA w)) (.n (ppSameA w + 1))),
    .atom (.load (.n (ppSameA w + 2)) ppPrev recLeaf)] ⧺
  ((List.range 3).map fun j ↦ ([.atom (.load (.n (ppSameA w + 3 + 2 * j)) ppLeaf j),
    .atom (.load (.n (ppSameA w + 4 + 2 * j)) (.n (ppSameA w + 2)) j),
    .atom (.assertEq (.n (ppSameA w + 3 + 2 * j)) (.n (ppSameA w + 4 + 2 * j)))] :
      List Stmt)).flatten ⧺
  [.atom (.const (.n (ppSameA w + 9)) (word (2 ^ (qw * w)) 0)),
    .atom (.load (.n (ppSameA w + 9)) ppRec recRest)]

/-! ## A path that parts below the cap: `lean_pcs_merge` -/

/-- The window where a tie `d` levels below the cap's leaves parts, of `w` windows. -/
def ppI (w d : ℕ) : ℕ := w - 1 - d / qw

/-- The bit of that window. -/
def ppB (d : ℕ) : ℕ := qw - 1 - d % qw

/-- The windows `lean_pcs_parted` compares: those above window `ppI w d` and the cap leaf's index. -/
def ppAbove (d : ℕ) : ℕ := d / qw + 1

/-- **`lean_pcs_parted(owins, wins, tabs, i, above, b)`**, values from `n`: the `above` windows above
window `i` are those at `owins`, and the split tables' words at bit `b` of window `i`, the low
table's there and the high table's here, are one value, `n + 2 · above + 4`. -/
def ppPartedT (owins : V) (i above b n : ℕ) : List Stmt :=
  ((List.range above).map fun t ↦ ([.atom (.load (.n (n + 2 * t)) ppWins (i + 1 + t)),
    .atom (.load (.n (n + 2 * t + 1)) owins (i + 1 + t)),
    .atom (.assertEq (.n (n + 2 * t)) (.n (n + 2 * t + 1)))] : List Stmt)).flatten ⧺
  [.atom (.load (.n (n + 2 * above)) owins i),
    .atom (.mul (.n (n + 2 * above + 1)) ppTabs (.n (n + 2 * above))),
    .atom (.load (.n (n + 2 * above + 2)) ppWins i),
    .atom (.mul (.n (n + 2 * above + 3)) ppTabs (.n (n + 2 * above + 2))),
    .atom (.load (.n (n + 2 * above + 4)) (.n (n + 2 * above + 3))
      (splitTab + splitTabLen + 64 * b)),
    .atom (.load (.n (n + 2 * above + 5)) (.n (n + 2 * above + 1)) (splitTab + 64 * b)),
    .atom (.assertEq (.n (n + 2 * above + 4)) (.n (n + 2 * above + 5)))]

/-- `g^(the window's bits above the parting bit)`, from `lean_pcs_parted` against the path before. -/
def ppUpper (d : ℕ) : ℕ := ppF + 1 + 2 * ppAbove d + 4

/-- The hinted owner, `g^(its place in the walk)`. -/
def ppOwner (d : ℕ) : ℕ := ppF + 1 + 2 * ppAbove d + 6

/-- The owner's record. -/
def ppOrec (d : ℕ) : ℕ := ppOwner d + 11

/-- The owner's windows pointer, `orec[REC_WINS]`. -/
def ppOwins (d : ℕ) : ℕ := ppOwner d + 17

/-- Where `lean_pcs_merge`'s walk starts. -/
def ppMergeK (d : ℕ) : ℕ := ppOwins d + 1 + 2 * ppAbove d + 6

/-- The owner's hint: `g^(its place in the walk)`. -/
def ppOwnerHint (d : ℕ) : Stmt := .atom (.hint (.witness "lean_pcs_owners" (.stack [.n (ppOwner d)])))

/-- The owner's checks after its hint, before `lean_pcs_parted` against it, values from
`m = ppOwner d`: it is an earlier path, its record is `links · (owner · g)^LEAN_PCS_REC`, and its rest
is at most `d`. -/
def ppOwnerA (d : ℕ) : List Stmt :=
  [.atom (.const (.n (ppOwner d + 1)) oqGInv),
    .atom (.mul (.n (ppOwner d + 2)) ppXi (.n (ppOwner d + 1))),
    .atom (.rangeCheck (.n (ppOwner d)) (.n (ppOwner d + 3)) (.n (ppOwner d + 4))
      (.n (ppOwner d + 5)) (.n (ppOwner d + 2))),
    .atom (.const (.n (ppOwner d + 6)) (word 2 0)),
    .atom (.mul (.n (ppOwner d + 7)) (.n (ppOwner d)) (.n (ppOwner d + 6))),
    .atom (.mul (.n (ppOwner d + 8)) (.n (ppOwner d + 7)) (.n (ppOwner d + 7))),
    .atom (.mul (.n (ppOwner d + 9)) (.n (ppOwner d + 8)) (.n (ppOwner d + 8))),
    .atom (.mul (.n (ppOwner d + 10)) (.n (ppOwner d + 9)) (.n (ppOwner d + 9))),
    .atom (.mul (.n (ppOrec d)) ppLinks (.n (ppOwner d + 10))),
    .atom (.const (.n (ppOwner d + 12)) (word (2 ^ d) 0)),
    .atom (.load (.n (ppOwner d + 13)) (.n (ppOrec d)) recRest),
    .atom (.rangeCheck (.n (ppOwner d + 13)) (.n (ppOwner d + 14)) (.n (ppOwner d + 15))
      (.n (ppOwner d + 16)) (.n (ppOwner d + 12))),
    .atom (.load (.n (ppOwins d)) (.n (ppOrec d)) recWins)]

/-- The owner's hint and checks, values from `m = ppOwner d`: `ppOwnerA`, and its position parts
from this one's at the same bit. -/
def ppOwnerT (d w : ℕ) : List Stmt :=
  (ppOwnerHint d :: ppOwnerA d) ⧺
  ppPartedT (.n (ppOwins d)) (ppI w d) (ppAbove d) (ppB d) (ppOwins d + 1)

/-- The first value after `lean_pcs_merge`'s walk. -/
def ppMergeX (d w : ℕ) : ℕ := pwEnd (ppMergeK d) (ppI w d)

/-- `shake_part`'s selector `g^a`, values from `x`: the window's bits below and at `b`, less
`2`. -/
def ppPartV (b x : ℕ) : ℕ := if b + 1 = qw then x + 4 else x + b + 6

/-- The partial window's run, a `shake_part`'s. -/
def ppRunV (i b x : ℕ) : ℕ := ppPartV b x + 5 + (if i = 0 then 0 else 2)

/-- **The part of window `i` below bit `b`, before its dispatch**, values from `x`: the selector,
the window less its bits above `b` (`upper` squared `b + 1` times; none at the top bit) and `g^2`,
range checked, and the pointer to the node above the `i` walked windows. -/
def ppPartQ (d w : ℕ) : List Stmt :=
  (if ppB d + 1 = qw then ([.atom (.load (.n (ppMergeX d w)) ppWins (ppI w d)),
      .atom (.const (.n (ppMergeX d w + 1)) oqGInv),
      .atom (.mul (.n (ppMergeX d w + 2)) (.n (ppMergeX d w)) (.n (ppMergeX d w + 1))),
      .atom (.const (.n (ppMergeX d w + 3)) oqGInv),
      .atom (.mul (.n (ppMergeX d w + 4)) (.n (ppMergeX d w + 2)) (.n (ppMergeX d w + 3)))] :
        List Stmt)
    else
      [.atom (.mul (.n (ppMergeX d w)) (.n (ppUpper d)) (.n (ppUpper d)))] ⧺
      ((List.range (ppB d)).map fun t ↦ Stmt.atom
        (.mul (.n (ppMergeX d w + 1 + t)) (.n (ppMergeX d w + t)) (.n (ppMergeX d w + t)))) ⧺
      [.atom (.load (.n (ppMergeX d w + ppB d + 1)) ppWins (ppI w d)),
        .atom (.mul (.n (ppMergeX d w + ppB d + 1)) (.n (ppMergeX d w + ppB d + 2))
          (.n (ppMergeX d w + ppB d))),
        .atom (.const (.n (ppMergeX d w + ppB d + 3)) oqGInv),
        .atom (.mul (.n (ppMergeX d w + ppB d + 4)) (.n (ppMergeX d w + ppB d + 2))
          (.n (ppMergeX d w + ppB d + 3))),
        .atom (.const (.n (ppMergeX d w + ppB d + 5)) oqGInv),
        .atom (.mul (.n (ppMergeX d w + ppB d + 6)) (.n (ppMergeX d w + ppB d + 4))
          (.n (ppMergeX d w + ppB d + 5)))]) ⧺
  [.atom (.const (.n (ppPartV (ppB d) (ppMergeX d w) + 1)) (word (2 ^ (leanPcsPartArms - 1)) 0)),
    .atom (.rangeCheck (.n (ppPartV (ppB d) (ppMergeX d w)))
      (.n (ppPartV (ppB d) (ppMergeX d w) + 2)) (.n (ppPartV (ppB d) (ppMergeX d w) + 3))
      (.n (ppPartV (ppB d) (ppMergeX d w) + 4)) (.n (ppPartV (ppB d) (ppMergeX d w) + 1)))] ⧺
  (if ppI w d = 0 then [] else
    [.atom (.const (.n (ppPartV (ppB d) (ppMergeX d w) + 5)) leanPcsTopW),
      .atom (.mul (.n (ppPartV (ppB d) (ppMergeX d w) + 6))
        (.n (pwRun (ppMergeK d) (ppI w d - 1))) (.n (ppPartV (ppB d) (ppMergeX d w) + 5)))])

/-- The value the part's call starts from. -/
def ppPartArg (d w : ℕ) : V :=
  if ppI w d = 0 then ppLeaf else .n (ppPartV (ppB d) (ppMergeX d w) + 6)

/-- The part's dispatch on its selector, from the node above the `i` walked windows, and the load
of its run in the record. -/
def ppPartD (d w : ℕ) : List Stmt :=
  [.dispatch (.n (ppPartV (ppB d) (ppMergeX d w))) shakePartNames [ppPartArg d w]
      [.n (ppRunV (ppI w d) (ppB d) (ppMergeX d w))],
    .atom (.load (.n (ppRunV (ppI w d) (ppB d) (ppMergeX d w))) ppRec (ppI w d))]

/-- **The part of window `i` below bit `b`**: none at bit `0`, else `ppPartQ` and `ppPartD`. -/
def ppPartT (d w : ℕ) : List Stmt :=
  if ppB d = 0 then [] else ppPartQ d w ⧺ ppPartD d w

/-- The first value after the part. -/
def ppMergeY (d w : ℕ) : ℕ :=
  if ppB d = 0 then ppMergeX d w else ppRunV (ppI w d) (ppB d) (ppMergeX d w) + 1

/-- The value through which the path's node at the parting level is read. -/
def ppNodeV (d w : ℕ) : V :=
  if ppB d = 0 then pwTopV ppLeaf (ppMergeK d) (ppI w d)
  else .n (ppRunV (ppI w d) (ppB d) (ppMergeX d w))

/-- Where that node starts behind `ppNodeV`. -/
def ppNodeOff (d w : ℕ) : ℕ := if ppB d = 0 then pwTopOff (ppI w d) else leanPcsBlk * ppB d

/-- **`lean_pcs_merge`**, `d` levels below the cap's leaves: the positions part against the path before
and against the owner, the path is hashed up to the parting level, and its node there is the
owner's sibling. -/
def ppMergeT (d w : ℕ) : List Stmt :=
  [.atom (.load ppWins ppRec recWins), .atom (.load (.n ppF) ppPrev recWins)] ⧺
  ppPartedT (.n ppF) (ppI w d) (ppAbove d) (ppB d) (ppF + 1) ⧺
  ppOwnerT d w ⧺
  leanPcsWalkT ppLeaf ppWins ppRec (ppI w d) (ppMergeK d) ⧺
  ppPartT d w ⧺
  [.atom (.load (.n (ppMergeY d w)) (.n (ppOrec d)) (ppI w d))] ⧺
  ((List.range 3).map fun j ↦ Stmt.atom
    (.load (.n (ppMergeY d w + 1 + j)) (ppNodeV d w) (ppNodeOff d w + j))) ⧺
  [.atom (.load (.n (ppMergeY d w + 4)) (.n (ppMergeY d w)) (leanPcsBlk * ppB d + leanPcsSib)),
    .atom (.load (.n (ppMergeY d w + 5)) (.n (ppMergeY d w)) (leanPcsBlk * ppB d + leanPcsSib + 2)),
    .atom (.load (.n (ppMergeY d w + 6)) (.n (ppMergeY d w)) (leanPcsBlk * ppB d + leanPcsSib + 1)),
    .call fn_idx% «lean_pcs_same_digest»
      [.n (ppMergeY d w + 1), .n (ppMergeY d w + 2), .n (ppMergeY d w + 3), .n (ppMergeY d w + 4),
        .n (ppMergeY d w + 5), .n (ppMergeY d w + 6)] [],
    .atom (.const (.n (ppMergeY d w + 7)) (word (2 ^ (d + 1)) 0)),
    .atom (.load (.n (ppMergeY d w + 7)) ppRec recRest)]

/-! ## The body -/

/-- **`lean_pcs_path`'s statements before its return**, at the tie `c` and `w` windows. -/
def leanPcsPathA (c w : ℕ) : List Stmt :=
  if c < 2 then ppReachT c w else if c = 2 then ppSameT w else ppMergeT (c - 3) w

/-- The returned value, `0`. -/
def ppRet (c w : ℕ) : ℕ :=
  if c < 2 then ppReachE c w + 9 else if c = 2 then ppSameA w + 10 else ppMergeY (c - 3) w + 8

/-- **`lean_pcs_path`'s body**, at the tie `c` and `w` windows. -/
def leanPcsPathT (c w : ℕ) : List Stmt :=
  leanPcsPathA c w ⧺ [.atom (.const (.n (ppRet c w)) (word 0 0)), .ret [.n (ppRet c w)]]

/-! ## The specialisations -/

/-- The ties and window counts of `lean_pcs_path`'s specialisations, in the order of `leanPcsPathNames`:
for `w` from 1 to 4, every tie `c < 3 + QW · w`. -/
def leanPcsPathShapes : List (ℕ × ℕ) :=
  (List.range leanPcsWindows).flatMap fun w ↦ (List.range (3 + qw * (w + 1))).map (·, w + 1)

/-- The specialisations' indices, `lean_pcs_path__L{c}_L{w}`. -/
def leanPcsPathNames : List FnId :=
  [
    fn_idx% «lean_pcs_path__L0_L1», fn_idx% «lean_pcs_path__L1_L1», fn_idx% «lean_pcs_path__L2_L1»,
    fn_idx% «lean_pcs_path__L3_L1», fn_idx% «lean_pcs_path__L4_L1», fn_idx% «lean_pcs_path__L5_L1»,
    fn_idx% «lean_pcs_path__L6_L1», fn_idx% «lean_pcs_path__L7_L1», fn_idx% «lean_pcs_path__L8_L1»,
    fn_idx% «lean_pcs_path__L0_L2», fn_idx% «lean_pcs_path__L1_L2», fn_idx% «lean_pcs_path__L2_L2»,
    fn_idx% «lean_pcs_path__L3_L2», fn_idx% «lean_pcs_path__L4_L2», fn_idx% «lean_pcs_path__L5_L2»,
    fn_idx% «lean_pcs_path__L6_L2», fn_idx% «lean_pcs_path__L7_L2», fn_idx% «lean_pcs_path__L8_L2»,
    fn_idx% «lean_pcs_path__L9_L2», fn_idx% «lean_pcs_path__L10_L2», fn_idx% «lean_pcs_path__L11_L2»,
    fn_idx% «lean_pcs_path__L12_L2», fn_idx% «lean_pcs_path__L13_L2», fn_idx% «lean_pcs_path__L14_L2»,
    fn_idx% «lean_pcs_path__L0_L3», fn_idx% «lean_pcs_path__L1_L3», fn_idx% «lean_pcs_path__L2_L3»,
    fn_idx% «lean_pcs_path__L3_L3», fn_idx% «lean_pcs_path__L4_L3», fn_idx% «lean_pcs_path__L5_L3»,
    fn_idx% «lean_pcs_path__L6_L3», fn_idx% «lean_pcs_path__L7_L3», fn_idx% «lean_pcs_path__L8_L3»,
    fn_idx% «lean_pcs_path__L9_L3», fn_idx% «lean_pcs_path__L10_L3», fn_idx% «lean_pcs_path__L11_L3»,
    fn_idx% «lean_pcs_path__L12_L3», fn_idx% «lean_pcs_path__L13_L3», fn_idx% «lean_pcs_path__L14_L3»,
    fn_idx% «lean_pcs_path__L15_L3», fn_idx% «lean_pcs_path__L16_L3», fn_idx% «lean_pcs_path__L17_L3»,
    fn_idx% «lean_pcs_path__L18_L3», fn_idx% «lean_pcs_path__L19_L3», fn_idx% «lean_pcs_path__L20_L3»,
    fn_idx% «lean_pcs_path__L0_L4», fn_idx% «lean_pcs_path__L1_L4», fn_idx% «lean_pcs_path__L2_L4»,
    fn_idx% «lean_pcs_path__L3_L4», fn_idx% «lean_pcs_path__L4_L4», fn_idx% «lean_pcs_path__L5_L4»,
    fn_idx% «lean_pcs_path__L6_L4», fn_idx% «lean_pcs_path__L7_L4», fn_idx% «lean_pcs_path__L8_L4»,
    fn_idx% «lean_pcs_path__L9_L4», fn_idx% «lean_pcs_path__L10_L4», fn_idx% «lean_pcs_path__L11_L4»,
    fn_idx% «lean_pcs_path__L12_L4», fn_idx% «lean_pcs_path__L13_L4», fn_idx% «lean_pcs_path__L14_L4»,
    fn_idx% «lean_pcs_path__L15_L4», fn_idx% «lean_pcs_path__L16_L4», fn_idx% «lean_pcs_path__L17_L4»,
    fn_idx% «lean_pcs_path__L18_L4», fn_idx% «lean_pcs_path__L19_L4», fn_idx% «lean_pcs_path__L20_L4»,
    fn_idx% «lean_pcs_path__L21_L4», fn_idx% «lean_pcs_path__L22_L4», fn_idx% «lean_pcs_path__L23_L4»,
    fn_idx% «lean_pcs_path__L24_L4», fn_idx% «lean_pcs_path__L25_L4», fn_idx% «lean_pcs_path__L26_L4»]

/-- Specialisation `i`'s body. -/
def leanPcsPathBody (i : ℕ) : List Stmt :=
  leanPcsPathT (leanPcsPathShapes.getD i (0, 0)).1 (leanPcsPathShapes.getD i (0, 0)).2

/-- **Every specialisation of `lean_pcs_path` is the template**, by the kernel. -/
theorem leanPcsPath_found :
    coreRunB [
      idx% «lean_pcs_path__L0_L1», idx% «lean_pcs_path__L1_L1», idx% «lean_pcs_path__L2_L1»,
      idx% «lean_pcs_path__L3_L1», idx% «lean_pcs_path__L4_L1», idx% «lean_pcs_path__L5_L1»,
      idx% «lean_pcs_path__L6_L1», idx% «lean_pcs_path__L7_L1», idx% «lean_pcs_path__L8_L1»,
      idx% «lean_pcs_path__L0_L2», idx% «lean_pcs_path__L1_L2», idx% «lean_pcs_path__L2_L2»,
      idx% «lean_pcs_path__L3_L2», idx% «lean_pcs_path__L4_L2», idx% «lean_pcs_path__L5_L2»,
      idx% «lean_pcs_path__L6_L2», idx% «lean_pcs_path__L7_L2», idx% «lean_pcs_path__L8_L2»,
      idx% «lean_pcs_path__L9_L2», idx% «lean_pcs_path__L10_L2», idx% «lean_pcs_path__L11_L2»,
      idx% «lean_pcs_path__L12_L2», idx% «lean_pcs_path__L13_L2», idx% «lean_pcs_path__L14_L2»,
      idx% «lean_pcs_path__L0_L3», idx% «lean_pcs_path__L1_L3», idx% «lean_pcs_path__L2_L3»,
      idx% «lean_pcs_path__L3_L3», idx% «lean_pcs_path__L4_L3», idx% «lean_pcs_path__L5_L3»,
      idx% «lean_pcs_path__L6_L3», idx% «lean_pcs_path__L7_L3», idx% «lean_pcs_path__L8_L3»,
      idx% «lean_pcs_path__L9_L3», idx% «lean_pcs_path__L10_L3», idx% «lean_pcs_path__L11_L3»,
      idx% «lean_pcs_path__L12_L3», idx% «lean_pcs_path__L13_L3», idx% «lean_pcs_path__L14_L3»,
      idx% «lean_pcs_path__L15_L3», idx% «lean_pcs_path__L16_L3», idx% «lean_pcs_path__L17_L3»,
      idx% «lean_pcs_path__L18_L3», idx% «lean_pcs_path__L19_L3», idx% «lean_pcs_path__L20_L3»,
      idx% «lean_pcs_path__L0_L4», idx% «lean_pcs_path__L1_L4», idx% «lean_pcs_path__L2_L4»,
      idx% «lean_pcs_path__L3_L4», idx% «lean_pcs_path__L4_L4», idx% «lean_pcs_path__L5_L4»,
      idx% «lean_pcs_path__L6_L4», idx% «lean_pcs_path__L7_L4», idx% «lean_pcs_path__L8_L4»,
      idx% «lean_pcs_path__L9_L4», idx% «lean_pcs_path__L10_L4», idx% «lean_pcs_path__L11_L4»,
      idx% «lean_pcs_path__L12_L4», idx% «lean_pcs_path__L13_L4», idx% «lean_pcs_path__L14_L4»,
      idx% «lean_pcs_path__L15_L4», idx% «lean_pcs_path__L16_L4», idx% «lean_pcs_path__L17_L4»,
      idx% «lean_pcs_path__L18_L4», idx% «lean_pcs_path__L19_L4», idx% «lean_pcs_path__L20_L4»,
      idx% «lean_pcs_path__L21_L4», idx% «lean_pcs_path__L22_L4», idx% «lean_pcs_path__L23_L4»,
      idx% «lean_pcs_path__L24_L4», idx% «lean_pcs_path__L25_L4», idx% «lean_pcs_path__L26_L4»]
      (leanPcsPathNames.getD · 0) (shapeB ppParams leanPcsPathBody) = true := by
  decide +kernel

/-- Where the tie `c` of `w` windows is in `leanPcsPathShapes`. -/
def ppPlace (c w : ℕ) : ℕ := 3 * (w - 1) * (w + 1) + c

theorem ppPlace_shape : ∀ w, 1 ≤ w → w ≤ 4 → ∀ c < 3 + 6 * w,
    ppPlace c w < 72 ∧ leanPcsPathShapes.getD (ppPlace c w) (0, 0) = (c, w) := by
  decide

/-- The function of the tie `c` of `w` windows. -/
def leanPcsPathName (c w : ℕ) : FnId := leanPcsPathNames.getD (ppPlace c w) 0

/-- **`lean_pcs_path` at the tie `c` of `w` windows is found with the template's body.** -/
theorem leanPcsPath_shape {c w : ℕ} (hw1 : 1 ≤ w) (hw4 : w ≤ 4) (hc : c < 3 + 6 * w) :
    ∃ f, coreProgram.find? (leanPcsPathName c w) = some f ∧ f.params = ppParams ∧
      f.body = leanPcsPathT c w := by
  obtain ⟨hi, hs⟩ := ppPlace_shape w hw1 hw4 c hc
  obtain ⟨f, hf, hp, hb⟩ := coreRunB_shape leanPcsPath_found (i := ppPlace c w) hi
  refine ⟨f, hf, hp, ?_⟩
  rw [hb, leanPcsPathBody, hs]

end

end LeanVM.Guest.B1.LeanPcs
