/-
  LeanVM.Guest.B1.LeanPcs.Witness

  The claims and the opening proofs a `verify_lean_pcs_statement` call checked, read off its frames
  and the memory.
-/

module

public import LeanVM.Guest.B1.LeanPcs.Paths
public import LeanVM.Guest.B1.LeanPcs.PathT
public import LeanVM.Guest.B1.LeanPcs.ShakeFrame
public import LeanVM.Guest.B1.Main.Interface
public import LeanVM.Guest.LeanPcs.Counts
public import LeanVM.Guest.Fast.LogG
public import LeanVM.Guest.Fast.FunctionNames
import LeanVM.Guest.Data.NameStrings
import LeanVM.Guest.GuestConst
import LeanVM.Guest.Data.Consts
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«verify_lean_pcs_statement»
import LeanVM.Guest.Data.ValNames.«lean_pcs_claim_opening_proof»
import LeanVM.Guest.Data.ValNames.«lean_pcs_open»
import LeanVM.Guest.Data.ValNames.«lean_pcs_level__L»
import LeanVM.Guest.Data.ValNames.«lean_pcs_final»
import LeanVM.Guest.Data.ValNames.«lean_pcs_tree__L»
import LeanVM.Guest.Data.ValNames.«lean_pcs_tree__L1_L6»
import LeanVM.Guest.Data.ValNames.«lean_pcs_tree__L0_L5»
import LeanVM.Guest.Data.ValNames.«lean_pcs_queries__L»
import LeanVM.Guest.Data.ValNames.«lean_pcs_queries__L_loop0»
import LeanVM.Guest.Data.ValNames.«lean_pcs_leaf0»
import LeanVM.Guest.Data.ValNames.«lean_pcs_leaf1»

/-!
# The witness of a raw leanPCS statement, off the frames

`leanPcsWitOf rd σ V` is what a `verify_lean_pcs_statement(slot, tabs)` call checked, each claim's
bytes with its opening proof, read off its valuation `σ`, the memory and the frame map `V`, with no
hash computed and no choice made. It is the function `LeanPcs.LeanPcsSoundW` names, which `main`'s
decoder (`B1.Main.decWit`'s `wP`) and the compiled decoder (`Guest/DecodeR/LeanPcs.lean`) read.
From the statement down, each definition reads a callee's frame, found by the callee's index and
its call's words.
-/

@[expose] public section

namespace LeanVM.Guest.B1.LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier
open LeanVM.Node (OpenedLeanPcsClaim)
open LeanVM.Guest.Fast (logGT isFunctionIndex canonIndex)
open _root_.LeanPcs

/-! ## The constants -/

/-- `LEAN_PCS_N_SIZES`: the sizes of leanPCS. -/
abbrev leanPcsNSizes : ℕ := guest_const% LEAN_PCS_N_SIZES

/-- `LANES_0`: the words of a level-0 row. -/
abbrev leanPcsLanes0 : ℕ := guest_const% LANES_0

/-- `LEAN_PCS_ROW_CELLS`: the cells of a later level's row. -/
abbrev leanPcsRowCells : ℕ := guest_const% LEAN_PCS_ROW_CELLS

/-- `LEAN_PCS_TIE_LEVEL`: the first tie below the cap's leaves. -/
abbrev leanPcsTieLevel : ℕ := guest_const% LEAN_PCS_TIE_LEVEL

/-- The ties `lean_pcs_queries` dispatches on at `w` windows. -/
abbrev leanPcsTies (w : ℕ) : ℕ := leanPcsTieLevel + qw * w

/-- **A small index off its word**: the exponent `Main.gLog x` if it is below `512`, else `0`. The
witness reads by it the two indices among a level's walked paths, a sampled query's mark and a
merged path's owner. A level has at most `292` queries (`LeanPcs.level_bounds`). -/
noncomputable def idxLog (x : E) : ℕ := if Main.gLog x < 512 then Main.gLog x else 0

theorem idxLog_eq_gLog {x : E} (h : Main.gLog x < 512) : idxLog x = Main.gLog x := by
  simp [idxLog, h]

/-! ## The specializations -/

/-- `lean_pcs_level`'s specialization of level `i`. -/
def levelFn (i : ℕ) : ℕ :=
  if i = 0 then fn_idx% «lean_pcs_level__L1_L6» else fn_idx% «lean_pcs_level__L0_L5»

/-- `lean_pcs_tree`'s specialization of level `i`. -/
def treeFn (i : ℕ) : ℕ :=
  if i = 0 then fn_idx% «lean_pcs_tree__L1_L6» else fn_idx% «lean_pcs_tree__L0_L5»

/-- The fold rounds of level `i`: `LEAN_PCS_FOLD_0` at level `0`, else `LEAN_PCS_FOLD`. -/
def levelFolds (i : ℕ) : ℕ := if i = 0 then leanPcsFold0 else leanPcsFold

/-- The function that hashes a row of level `i`: `lean_pcs_leaf0` at level `0`, else
`lean_pcs_leaf1`. -/
def leafFn (i : ℕ) : ℕ := if i = 0 then fn_idx% «lean_pcs_leaf0» else fn_idx% «lean_pcs_leaf1»

/-- `lean_pcs_queries`' specialization of level `i` at `w` windows. -/
def queriesFn (i w : ℕ) : ℕ :=
  (if i = 0 then fn_idx% «lean_pcs_queries__L1_L1» else fn_idx% «lean_pcs_queries__L0_L1») + (w - 1)

/-- The loop of `lean_pcs_queries`' specialization of level `i` at `w` windows. -/
def queriesLoopFn (i w : ℕ) : ℕ :=
  (if i = 0 then fn_idx% «lean_pcs_queries__L1_L1_loop0» else fn_idx% «lean_pcs_queries__L0_L1_loop0») +
    (w - 1)

/-! ## Digests off their cells -/

/-- A node off its three cells at `p·g^off` (`digestCells1`). -/
def nodeAtOff (rd : Reader) (p : E) (off : ℕ) : Digest320 :=
  nodeOfCells (memRead rd p off) (memRead rd p (off + 1)) (memRead rd p (off + 2))

/-- A digest off its five words of `K` at `p` (`digestLanes`). -/
def digestAtLanes (rd : Reader) (p : E) : Digest320 :=
  #v[(memRead rd p 0).c0.lane, (memRead rd p 1).c0.lane, (memRead rd p 2).c0.lane,
    (memRead rd p 3).c0.lane, (memRead rd p 4).c0.lane]

/-- Node `x` of the cap at `cap`, numbered from the root (`CapHeap`). -/
def capNode (rd : Reader) (cap : E) (x : ℕ) : Digest320 := nodeAtOff rd cap (3 * x)

/-! ## A walked path at `lean_pcs_path`'s frame -/

/-- **The windows a walk from the value `k0` hashed**, `n` of them, off `lean_pcs_path`'s frame `σ`:
each one's order bits, the exponent of the word it dispatches on, its `QW` levels, and the frame of
its `shake_window` call, on the leaf's node or the node above the window before, returning its
run. -/
def walkFrames (V : FrameMap) (σ : Val) (k0 n : ℕ) : List (ℕ × ℕ × Val) :=
  (List.range n).map fun v ↦
    let k := logGT (σ (.n (pwAt k0 v))) (2 ^ qw)
    (k, qw, V (shakeWindowNames.getD k 0) [σ (pwUp ppLeaf k0 v)] [σ (.n (pwRun k0 v))])

/-- **The part of a window a merged path hashed**, `d` levels below the cap's leaves, none at bit
`0`: the selector's exponent `a`, its bits and its levels, and the frame of its `shake_part`
call. -/
def partFrame (V : FrameMap) (σ : Val) (d w : ℕ) : List (ℕ × ℕ × Val) :=
  if ppB d = 0 then [] else
    let x := ppPartV (ppB d) (ppMergeX d w)
    let a := logGT (σ (.n x)) leanPcsPartArms
    [(partBits a, partLevels a,
      V (shakePartNames.getD a 0) [if ppI w d = 0 then σ ppLeaf else σ (.n (x + 6))]
        [σ (.n (ppRunV (ppI w d) (ppB d) (ppMergeX d w)))])]

/-- **The `shake_window` and `shake_part` calls of a path of tie `c` and `w` windows**, from its
leaf up, off `lean_pcs_path`'s frame `σ`: all its windows under the first and the cap tie, none at
the position of the path before, else the windows below the one the paths part in and that
window's part. -/
def pathFrames (V : FrameMap) (σ : Val) (c w : ℕ) : List (ℕ × ℕ × Val) :=
  if c < 2 then walkFrames V σ (ppReachK c) w
  else if c = 2 then []
  else walkFrames V σ (ppMergeK (c - 3)) (ppI w (c - 3)) ++ partFrame V σ (c - 3) w

/-- The leaf's node as `lean_pcs_path`'s frame `σ` holds it where the path hashes no level: the
three cells `lean_pcs_same` loads, or those `lean_pcs_merge` loads at the parting level. -/
def pathLeafNode (σ : Val) (c w : ℕ) : Digest320 :=
  if c = 2 then
    nodeOfCells (σ (.n (ppSameA w + 3))) (σ (.n (ppSameA w + 5))) (σ (.n (ppSameA w + 7)))
  else
    nodeOfCells (σ (.n (ppMergeY (c - 3) w + 1))) (σ (.n (ppMergeY (c - 3) w + 2)))
      (σ (.n (ppMergeY (c - 3) w + 3)))

/-- **The walked path of tie `c` and `w` windows at `lean_pcs_path`'s frame `σ`**, its position `q`
and its row given: its owner the hinted exponent under a tie below the cap's leaves, its siblings
those its `shake_window` and `shake_part` calls were hinted, and its nodes, its leaf's then the
node above each level it hashes. The memory is not read. -/
noncomputable def pathWitness (c w : ℕ) (_rd : Reader) (V : FrameMap) (σ : Val) (q : ℕ)
    (row : List K) : Walked :=
  let fs := pathFrames V σ c w
  { leafIndex := q
    leaf := row
    tie := Tie.ofCode c
    owner := if 3 ≤ c then idxLog (σ (.n (ppOwner (c - 3)))) else 0
    siblings := fs.flatMap fun f ↦ frameSibs f.1 f.2.1 f.2.2
    nodes := (match fs with
        | [] => pathLeafNode σ c w
        | f :: _ => frameNodeIn f.2.2) :: fs.flatMap fun f ↦ frameNodes f.1 f.2.1 f.2.2 }

/-! ## A walked path off the frames -/

/-- The first of the hinted cells in the frame of the function that hashes a row of level `i`:
`lean_pcs_leaf0`'s `cells`, `lean_pcs_leaf1`'s `cells`. -/
def leafRowVal (i : ℕ) : ℕ :=
  if i = 0 then val% «lean_pcs_leaf0» "cells[0]" else val% «lean_pcs_leaf1» "cells[0]"

/-- The hinted cells of a row of level `i`: `LANES_0 / 2` at level `0`, `LEAN_PCS_ROW_CELLS`
later. -/
def leafRowCells (i : ℕ) : ℕ := if i = 0 then leanPcsLanes0 / 2 else leanPcsRowCells

/-- **A row of level `i` off the frame of its leaf's call**: its hinted cells (`lean_pcs_leaf0`,
`lean_pcs_leaf1`), two words of `K` a cell. -/
def leafRow (i : ℕ) (σ : Val) : List K :=
  (List.range (leafRowCells i)).flatMap fun t ↦
    [(σ (.n (leafRowVal i + t))).limb 0, (σ (.n (leafRowVal i + t))).limb 1]

/-- **The `j`-th walked path of level `i`, of `w` windows**, off the frames: the loop's frame at
`g^j` on its other arguments `la`, the tie it dispatches on, its query's position, its row off its
leaf's call's frame, and the path at its `lean_pcs_path` call's frame (`pathWitness`). -/
noncomputable def walkedAt (rd : Reader) (V : FrameMap) (i w : ℕ)
    (links eqw tabs leaves reached : E) (la : List E) (j : ℕ) : Walked :=
  let σ := V (queriesLoopFn i w) (gen ^ j :: la) []
  let query := σ (.n (valf% «lean_pcs_queries» «_loop0» "query"))
  let leaf := σ (.n (valf% «lean_pcs_queries» «_loop0» "leaf"))
  let tie := logGT (σ (.n (valf% «lean_pcs_queries» «_loop0» "slot[1]"))) (leanPcsTies w)
  pathWitness tie w rd V
    (V (leanPcsPathName tie w)
      [leaf, pathRecPtr links j, links * gen ^ (leanPcsRec * j), links, gen ^ j, tabs, leaves, reached]
      [0])
    (kToNat ((memRead rd query 0).limb 0)) (leafRow i (V (leafFn i) [eqw, query] [leaf]))

/-! ## A level's phase -/

/-- The value of `lean_pcs_tree`'s frame that holds its cap's buffer, at level `i`'s
specialization: the first word its `lean_pcs_cap_hints` call returns. -/
def treeCapVal (i : ℕ) : ℕ :=
  if i = 0 then val% «lean_pcs_tree__L1_L6» "cap" else val% «lean_pcs_tree__L0_L5» "cap"

/-- The value of `lean_pcs_tree`'s frame that holds the pointer to its cap's leaves, at level `i`'s
specialization: the second word its `lean_pcs_cap_hints` call returns. -/
def treeLeavesVal (i : ℕ) : ℕ :=
  if i = 0 then val% «lean_pcs_tree__L1_L6» "leaves" else val% «lean_pcs_tree__L0_L5» "leaves"

/-- The value of `lean_pcs_tree`'s frame that holds the pointer to the flags of its cap's leaves, at
level `i`'s specialization: the third word its `lean_pcs_cap_hints` call returns. -/
def treeReachedVal (i : ℕ) : ℕ :=
  if i = 0 then val% «lean_pcs_tree__L1_L6» "reached" else val% «lean_pcs_tree__L0_L5» "reached"

/-- The value of `lean_pcs_tree`'s frame that holds the table its rows fold by, at level `i`'s
specialization: level `0`'s weights, a later level's eq table. -/
def treeTabVal (i : ℕ) : ℕ :=
  if i = 0 then val% «lean_pcs_tree__L1_L6» "weights" else val% «lean_pcs_tree__L0_L5» "eqs"

/-- The pointer `lean_pcs_queries` takes to the table at `x` its rows fold by: level `0`'s weights,
a later level's eq table's last row. -/
def treeEqw (i : ℕ) (x : E) : E := if i = 0 then x else x * gen ^ (2 ^ levelFolds i - 2)

/-- **The paths `lean_pcs_queries` walked at level `i` of `2^n` words**, in the order of the walk,
off `lean_pcs_tree`'s frame `σt`, its queries at `queries`: the `lean_pcs_queries` call on the
cap's leaves and their flags and the table its rows fold by (`treeEqw`), then its loop's
iterations (`walkedAt`). -/
noncomputable def leanPcsWalkOf (rd : Reader) (V : FrameMap) (n i : ℕ) (σt : Val) (queries tabs : E) :
    List Walked :=
  let w := levelWindows n i
  let nG : E := gen ^ levelQueries n i
  let leaves := σt (.n (treeLeavesVal i))
  let reached := σt (.n (treeReachedVal i))
  let eqw := treeEqw i (σt (.n (treeTabVal i)))
  let σq := V (queriesFn i w) [leaves, reached, eqw, queries, tabs, nG] [0]
  let links := σq (.n (valf% «lean_pcs_queries» "links"))
  (List.range (levelQueries n i)).map
    (walkedAt rd V i w links eqw tabs leaves reached
      [nG, links, queries, σq (.n (valf% «lean_pcs_queries» "n_last")), eqw, tabs, leaves, reached])

/-- **The phase of level `i` of `2^n` words**, off `lean_pcs_tree`'s frame `σt`: the walked paths'
openings rebuilt against the cap in memory (`fullOpenings`), one a sampled query, the path its
mark names. -/
noncomputable def leanPcsPhaseOf (rd : Reader) (V : FrameMap) (n i : ℕ) (σt : Val) (queries tabs : E) :
    List LeanPcs.Opening :=
  let w := levelWindows n i
  let cd := levelCapDepth n i
  let full := fullOpenings (capLevel (capNode rd (σt (.n (treeCapVal i)))) (qw * w) cd)
    (qw * w) (qw * w + cd) (leanPcsWalkOf rd V n i σt queries tabs)
  (List.range (levelQueries n i)).map fun q ↦
    full.getD (idxLog (memRead rd queries (qMark + q))) default

/-- The arguments of level `i`'s `lean_pcs_tree` call after its queries, its point and the tables:
its queries' count, its cap's depth from `LEAN_PCS_CAP_MIN` and its windows less one, each in the
exponent (`LevelShapeAt`). -/
def treeShapeArgs (n i : ℕ) : List E :=
  [gen ^ levelQueries n i, gen ^ (levelCapDepth n i - leanPcsCapMin), gen ^ (levelWindows n i - 1)]

/-- **The phase of level `i` of the opening proof of `2^n` words**, off `lean_pcs_open`'s frame
`σo`: the level's record, shape and point, its `lean_pcs_level` call's frame, or `lean_pcs_final`'s
at the last level, then its `lean_pcs_tree` call's (`leanPcsPhaseOf`). -/
noncomputable def leanPcsLevelOf (rd : Reader) (V : FrameMap) (n : ℕ) (σo : Val) (tabs : E) (i : ℕ) :
    List LeanPcs.Opening :=
  let lv := levelRecPtr (σo (.n (val% «lean_pcs_open» "chain"))) i
  let ls := levelShapePtr (σo (.n (val% «lean_pcs_open» "shape"))) i
  let pt := if i = 0 then σo (.n (val% «lean_pcs_open» "pt"))
    else σo (.n (val% «lean_pcs_open» "pt")) * gen ^ (1 + leanPcsFold * i)
  if i + 1 < levelCount n then
    let σl := V (levelFn i) [lv, ls, pt, tabs] []
    let queries := σl (.n (valf% «lean_pcs_level» "queries"))
    leanPcsPhaseOf rd V n i
      (V (treeFn i) (queries :: pt :: tabs :: treeShapeArgs n i)
        [σl (.n (valf% «lean_pcs_level» "r0")), σl (.n (valf% «lean_pcs_level» "r1")),
          σl (.n (valf% «lean_pcs_level» "r2"))])
      queries tabs
  else
    let σl := V (fn_idx% «lean_pcs_final») [lv, ls, pt, tabs, gen ^ (residualVars n - 1)]
      [σo (.n (val% «lean_pcs_open» "claim")), σo (.n (val% «lean_pcs_open» "yr_at_tail"))]
    let queries := σl (.n (val% «lean_pcs_final» "queries"))
    leanPcsPhaseOf rd V n i
      (V (treeFn i) (queries :: pt :: tabs :: treeShapeArgs n i)
        [σl (.n (val% «lean_pcs_final» "r0")), σl (.n (val% «lean_pcs_final» "r1")),
          σl (.n (val% «lean_pcs_final» "r2"))])
      queries tabs

/-! ## A claim and its opening proof -/

/-- **The commitment a claim's record at `crec` holds**: its root's five lanes (`ClaimRec.cells`). -/
def commitmentAt (rd : Reader) (crec : E) : Commitment :=
  ⟨digestAtLanes rd crec⟩

/-- **The claim of `2^n` words** whose point is at `point` and whose commitment and value the
record at `crec` holds. -/
def claimAt (rd : Reader) (n : ℕ) (point crec : E) : LeanPcs.Claim :=
  ⟨commitmentAt rd crec, (List.range n).map fun j ↦ memRead rd point j, memRead rd crec 5⟩

theorem length_point_claimAt (rd : Reader) (n : ℕ) (point crec : E) :
    (claimAt rd n point crec).point.length = n := by simp [claimAt]

/-- **One claim of a statement and its opening proof**, off its `lean_pcs_claim_opening_proof` call
at `hl`: the claim's bytes off its record and its point, and the opening proof written from what
its `lean_pcs_open` call read, the scalars of its stream and each level's phase. -/
noncomputable def leanPcsOpeningProofOf (rd : Reader) (V : FrameMap) (hl tabs : E) : OpenedLeanPcsClaim :=
  let σc := V (fn_idx% «lean_pcs_claim_opening_proof») [hl, tabs] []
  let nsel := σc (.n (val% «lean_pcs_claim_opening_proof» "nsel"))
  let point := σc (.n (val% «lean_pcs_claim_opening_proof» "point"))
  let crec := σc (.n (val% «lean_pcs_claim_opening_proof» "crec"))
  let n := leanPcsMinVars + logGT nsel leanPcsNSizes
  let σo := V (fn_idx% «lean_pcs_open») [nsel, crec, point, tabs] []
  ⟨(claimAt rd n point crec).encode,
    proofOfRead n (commitmentAt rd crec).root
      (readN rd (σo (.n (val% «lean_pcs_open» "stream"))) (openScalars n))
      ((List.range (levelCount n)).map (leanPcsLevelOf rd V n σo tabs))⟩

/-! ## The leaves' widths -/

/-- An opening rebuilt from walked paths has one of their leaves, or none. -/
theorem leaf_length_fullOpenings_le {cap : ℕ → ℕ → Digest320} {depth height b : ℕ}
    {ws : List Walked} (h : ∀ w ∈ ws, w.leaf.length ≤ b) :
    ∀ o ∈ fullOpenings cap depth height ws, o.leaf.length ≤ b := by
  have hw : ∀ n, (ws.getD n default).leaf.length ≤ b := fun n ↦ by
    rw [List.getD_eq_getElem?_getD]
    cases hn : ws[n]? with
    | none => exact Nat.zero_le _
    | some w => exact h w (List.mem_of_getElem? hn)
  suffices ∀ n, ∀ o ∈ fullUpTo cap depth height ws n, o.leaf.length ≤ b from this _
  intro n
  induction n with
  | zero => simp [fullUpTo]
  | succ n ih =>
    intro o ho
    rw [fullUpTo, List.mem_append, List.mem_singleton] at ho
    rcases ho with ho | rfl
    · exact ih o ho
    · rw [fullStep]
      cases (ws.getD n default).tie with
      | same =>
        rw [fullStepAt, List.getLastD_eq_getLast?]
        cases hl : (fullUpTo cap depth height ws n).getLast? with
        | none => exact Nat.zero_le _
        | some o => exact ih o (List.mem_of_getLast? hl)
      | _ => exact hw n

/-- **A phase of the witness has leaves of at most `96` words**: a level's rows, `64` words at
level `0` and `96` later, off their leaves' frames (`leafRow`). -/
theorem leaf_length_leanPcsLevelOf_le (rd : Reader) (V : FrameMap) (n : ℕ) (σo : Val) (tabs : E)
    (i : ℕ) : ∀ o ∈ leanPcsLevelOf rd V n σo tabs i, o.leaf.length ≤ 96 := by
  have hrow : ∀ σ, (leafRow i σ).length ≤ 96 := fun σ ↦ by
    have : leafRowCells i ≤ 48 := by unfold leafRowCells; split <;> decide
    simp only [leafRow, List.length_flatMap, List.length_cons, List.length_nil, List.map_const',
      List.length_range, List.sum_replicate, smul_eq_mul]
    omega
  have hphase : ∀ σt queries, ∀ o ∈ leanPcsPhaseOf rd V n i σt queries tabs,
      o.leaf.length ≤ 96 := fun σt queries o ho ↦ by
    obtain ⟨q, -, rfl⟩ := List.mem_map.mp ho
    have hfull := leaf_length_fullOpenings_le (cap := capLevel (capNode rd (σt (.n (treeCapVal i))))
        (qw * levelWindows n i) (levelCapDepth n i)) (depth := qw * levelWindows n i)
        (height := qw * levelWindows n i + levelCapDepth n i)
        (ws := leanPcsWalkOf rd V n i σt queries tabs) (b := 96) fun w hw ↦ by
      obtain ⟨j, -, rfl⟩ := List.mem_map.mp hw
      exact hrow _
    rw [List.getD_eq_getElem?_getD]
    cases hq : (fullOpenings _ _ _ _)[idxLog (memRead rd queries (qMark + q))]? with
    | none => exact Nat.zero_le _
    | some o => exact hfull o (List.mem_of_getElem? hq)
  unfold leanPcsLevelOf
  dsimp only
  split
  · exact hphase _ _
  · exact hphase _ _

/-! ## A statement -/

/-- **The claims and opening proofs a `verify_lean_pcs_statement` call checked**, off its valuation
`σ`: as many as its hinted `last = g^(k - 1)` says, claim `c` at `hl · g^(5c)`. -/
noncomputable def leanPcsWitOf (rd : Reader) (σ : Val) (V : FrameMap) : List OpenedLeanPcsClaim :=
  let hl := σ (.n (val% «verify_lean_pcs_statement» "hl"))
  let tabs := σ (.n (val% «verify_lean_pcs_statement» "tabs"))
  (List.range (logGT (σ (.n (val% «verify_lean_pcs_statement» "last"))) leanPcsMaxClaims + 1)).map
    fun c ↦ leanPcsOpeningProofOf rd V (hashPtr hl c) tabs

end LeanVM.Guest.B1.LeanPcs

end
