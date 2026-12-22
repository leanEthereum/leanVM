/-
  LeanVM.Guest.B1.Pcs.Witness

  The claims and the openings a `verify_lean_pcs_statement` call checked, read off its frames and
  the memory.
-/

module

public import LeanVM.Guest.B1.Pcs.Paths
public import LeanVM.Guest.B1.Pcs.PathT
public import LeanVM.Guest.B1.Main.Interface
public import LeanVM.Guest.Pcs.Counts
public import LeanVM.Guest.Fast.LogG
public import LeanVM.Guest.Fast.FunctionNames
import LeanVM.Guest.Data.NameStrings
import LeanVM.Guest.GuestConst
import LeanVM.Guest.Data.Consts
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«verify_lean_pcs_statement»
import LeanVM.Guest.Data.ValNames.«pcs_claim_opening»
import LeanVM.Guest.Data.ValNames.«pcs_open»
import LeanVM.Guest.Data.ValNames.«pcs_level__L»
import LeanVM.Guest.Data.ValNames.«pcs_final»
import LeanVM.Guest.Data.ValNames.«pcs_tree__L»
import LeanVM.Guest.Data.ValNames.«pcs_tree__L1_L6»
import LeanVM.Guest.Data.ValNames.«pcs_tree__L0_L5»
import LeanVM.Guest.Data.ValNames.«pcs_queries__L»
import LeanVM.Guest.Data.ValNames.«pcs_queries__L_loop0»
import LeanVM.Guest.Data.ValNames.«pcs_leaf0»
import LeanVM.Guest.Data.ValNames.«pcs_leaf1»

/-!
# The witness of a raw leanPCS statement, off the frames

`verify_lean_pcs_statement(slot, tabs)` checks the openings of a statement's claims. **`pcsWitOf rd
σ V`** is what it checked, each claim's bytes with its opening's proof, read off its valuation `σ`,
the memory and the frame map `V`, with no hash computed and no choice made: the function
`Pcs.PcsSoundW` names, which `main`'s decoder (`B1.Main.decWit`'s `wP`) and the compiled decoder
(`Guest/DecodeR/Pcs.lean`) read.

From the statement down, each frame by its callee's index and its call's words:

* `pcsWitOf`: the claims' count off `last = g^(k - 1)`, claim `c`'s `pcs_claim_opening` call at
  `hl · g^(5c)`;
* `pcsOpeningOf`: a claim's size off `nsel`, its commitment and value off the claim's record
  (`ClaimRec.cells`), its point off the memory, so its bytes (`LeanPcs.claimBytes`); its opening's
  scalars the first `openScalars n` words of `pcs_open`'s stream, and its levels' phases
  (`pcsLevelOf`), so its proof (`LeanPcs.proofOfRead`);
* `pcsLevelOf`: level `i`'s `pcs_level` call, or `pcs_final`'s at the last level, on the level's
  record, shape and point, then its `pcs_tree` call, its arguments the shape's numbers;
* `pcsPhaseOf`: the level's `pcs_queries` call on the cap's leaves and their flags; the walked
  paths (`pcsWalkOf`), their openings rebuilt against the cap in memory
  (`LeanPcs.fullOpenings`, `capNode`), one a sampled query, by the query's mark (`qMark`);
* `pcsWalkOf`, `walkedAt`: the `j`-th walked path, off the loop's frame at `g^j`: its tie, its
  query's position, its row off its leaf's call's frame (`leafRow`), and the path read at its
  `pcs_path` call's frame (`pathWitness`);
* `pathWitness c w rd V σ q row`: the walked path of tie `c` and `w` windows at `pcs_path`'s frame
  `σ`, in the numbering of its template (`PathT.lean`, `WalkT.lean`, `ShakeT.lean`): its owner the
  hinted exponent under a tie below the cap's leaves, and, off the frames of the `shake_window`
  and `shake_part` calls it made (`pathFrames`), each level's hinted sibling (`frameSibs`) and
  the node above it (`frameNodes`), after the leaf's node. Nothing is read through a run's
  pointer: a frame's cells are read as its values.

The specializations are functions of their constants: `levelFn`, `treeFn`, `leafFn`, `queriesFn`,
`queriesLoopFn`, with `pcsPathName`, `shakeWindowNames` and `shakePartNames` of the templates;
`witnessFns_canon`: each is a function's index.
-/

@[expose] public section

namespace LeanVM.Guest.B1.Pcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier
open LeanVM.Protocol.Compile (Bytes Proof)
open LeanVM.Guest.Fast (logGT isFunctionIndex canonIndex)
open LeanPcs

/-! ## The constants -/

/-- `PCS_N_SIZES`: the sizes of leanPCS. -/
abbrev pcsNSizes : ℕ := guest_const% PCS_N_SIZES

/-- `LANES_0`: the words of a level-0 row. -/
abbrev pcsLanes0 : ℕ := guest_const% LANES_0

/-- `PCS_ROW_CELLS`: the cells of a later level's row. -/
abbrev pcsRowCells : ℕ := guest_const% PCS_ROW_CELLS

/-- `PCS_TIE_LEVEL`: the first tie below the cap's leaves. -/
abbrev pcsTieLevel : ℕ := guest_const% PCS_TIE_LEVEL

/-- The ties `pcs_queries` dispatches on at `w` windows. -/
abbrev pcsTies (w : ℕ) : ℕ := pcsTieLevel + qw * w

/-- **A small index off its word**: the exponent `Main.gLog x` if it is below `512`, else `0`. The
witness reads by it the two indices among a level's walked paths, a sampled query's mark and a
merged path's owner. A level has at most `292` queries (`LeanPcs.level_bounds`). -/
noncomputable def idxLog (x : E) : ℕ := if Main.gLog x < 512 then Main.gLog x else 0

theorem idxLog_eq_gLog {x : E} (h : Main.gLog x < 512) : idxLog x = Main.gLog x := by
  simp [idxLog, h]

theorem idxLog_lt (x : E) : idxLog x < 512 := by
  unfold idxLog
  split <;> omega

/-! ## The specializations -/

/-- `pcs_level`'s specialization of level `i`. -/
def levelFn (i : ℕ) : ℕ :=
  if i = 0 then fn_idx% «pcs_level__L1_L6» else fn_idx% «pcs_level__L0_L5»

/-- `pcs_tree`'s specialization of level `i`. -/
def treeFn (i : ℕ) : ℕ :=
  if i = 0 then fn_idx% «pcs_tree__L1_L6» else fn_idx% «pcs_tree__L0_L5»

/-- The fold rounds of level `i`: `PCS_FOLD_0` at level `0`, else `PCS_FOLD`. -/
def levelFolds (i : ℕ) : ℕ := if i = 0 then pcsFold0 else pcsFold

/-- The function that hashes a row of level `i`: `pcs_leaf0` at level `0`, else `pcs_leaf1`. -/
def leafFn (i : ℕ) : ℕ := if i = 0 then fn_idx% «pcs_leaf0» else fn_idx% «pcs_leaf1»

/-- `pcs_queries`' specialization of level `i` at `w` windows. -/
def queriesFn (i w : ℕ) : ℕ :=
  (if i = 0 then fn_idx% «pcs_queries__L1_L1» else fn_idx% «pcs_queries__L0_L1») + (w - 1)

/-- The loop of `pcs_queries`' specialization of level `i` at `w` windows. -/
def queriesLoopFn (i w : ℕ) : ℕ :=
  (if i = 0 then fn_idx% «pcs_queries__L1_L1_loop0» else fn_idx% «pcs_queries__L0_L1_loop0») +
    (w - 1)

/-- **The specializations the witness names are functions' indices.** -/
theorem witnessFns_canon :
    ((List.range 2).all fun i ↦ isFunctionIndex (levelFn i) && isFunctionIndex (treeFn i) &&
        isFunctionIndex (leafFn i) &&
        (List.range' 1 pcsWindows).all fun w ↦
          isFunctionIndex (queriesFn i w) && isFunctionIndex (queriesLoopFn i w)) &&
      pcsPathNames.all isFunctionIndex && shakeWindowNames.all isFunctionIndex &&
      shakePartNames.all isFunctionIndex &&
      isFunctionIndex (fn_idx% «verify_lean_pcs_statement») &&
      isFunctionIndex (fn_idx% «pcs_claim_opening») && isFunctionIndex (fn_idx% «pcs_open») &&
      isFunctionIndex (fn_idx% «pcs_final») = true := by
  decide +kernel

/-! ## Digests off their cells -/

/-- A hinted sibling off its three cells in a window's run (`digestSib`). -/
def sibOfCells (c0 c1 c2 : E) : Digest320 :=
  #v[c0.c0.lane, c0.c1.lane, c2.c0.lane, c2.c1.lane, c1.c0.lane]

theorem sibOfCells_digestSib (d : Digest320) :
    sibOfCells ((digestSib d).getD 0 0) ((digestSib d).getD 1 0) ((digestSib d).getD 2 0) = d := by
  refine Vector.ext fun i hi ↦ ?_
  rcases i with _ | _ | _ | _ | _ | i
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · omega

/-- A node off its three cells at `p·g^off` (`digestOdd`). -/
def nodeAtOff (rd : Reader) (p : E) (off : ℕ) : Digest320 :=
  nodeOfCells (memRead rd p off) (memRead rd p (off + 1)) (memRead rd p (off + 2))

/-- A digest off its five words of `K` at `p` (`digestLanes`). -/
def digestAtLanes (rd : Reader) (p : E) : Digest320 :=
  #v[(memRead rd p 0).c0.lane, (memRead rd p 1).c0.lane, (memRead rd p 2).c0.lane,
    (memRead rd p 3).c0.lane, (memRead rd p 4).c0.lane]

/-- Node `x` of the cap at `cap`, numbered from the root (`CapHeap`). -/
def capNode (rd : Reader) (cap : E) (x : ℕ) : Digest320 := nodeAtOff rd cap (3 * x)

/-! ## A walked path at `pcs_path`'s frame -/

/-- The hinted siblings of the first `levels` levels of a `shake_window` or `shake_part` frame `σ`
of order bits `k`: three values a level, from `shC k r` (`digestSib`). -/
def frameSibs (k levels : ℕ) (σ : Val) : List Digest320 :=
  (List.range levels).map fun r ↦
    sibOfCells (σ (.n (shC k r))) (σ (.n (shC k r + 1))) (σ (.n (shC k r + 2)))

/-- The node above each of those levels: the first three of the cells its `KECCAK` writes, from
`shO k r` (`digestOdd`). -/
def frameNodes (k levels : ℕ) (σ : Val) : List Digest320 :=
  (List.range levels).map fun r ↦
    nodeOfCells (σ (.n (shO k r))) (σ (.n (shO k r + 1))) (σ (.n (shO k r + 2)))

/-- The node such a frame starts from: the three cells loaded through its parameter. -/
def frameNodeIn (σ : Val) : Digest320 := nodeOfCells (σ (.n 1)) (σ (.n 2)) (σ (.n 3))

/-- **The windows a walk from the value `k0` hashed**, `n` of them, off `pcs_path`'s frame `σ`:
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
    let a := logGT (σ (.n x)) pcsPartArms
    [(partBits a, partLevels a,
      V (shakePartNames.getD a 0) [if ppI w d = 0 then σ ppLeaf else σ (.n (x + 6))]
        [σ (.n (ppRunV (ppI w d) (ppB d) (ppMergeX d w)))])]

/-- **The `shake_window` and `shake_part` calls of a path of tie `c` and `w` windows**, from its
leaf up, off `pcs_path`'s frame `σ`: all its windows under the first and the cap tie, none at the
position of the path before, else the windows below the one the paths part in and that window's
part. -/
def pathFrames (V : FrameMap) (σ : Val) (c w : ℕ) : List (ℕ × ℕ × Val) :=
  if c < 2 then walkFrames V σ (ppReachK c) w
  else if c = 2 then []
  else walkFrames V σ (ppMergeK (c - 3)) (ppI w (c - 3)) ++ partFrame V σ (c - 3) w

/-- The leaf's node as `pcs_path`'s frame `σ` holds it where the path hashes no level: the three
cells `pcs_same` loads, or those `pcs_merge` loads at the parting level. -/
def pathLeafNode (σ : Val) (c w : ℕ) : Digest320 :=
  if c = 2 then
    nodeOfCells (σ (.n (ppSameA w + 3))) (σ (.n (ppSameA w + 5))) (σ (.n (ppSameA w + 7)))
  else
    nodeOfCells (σ (.n (ppMergeY (c - 3) w + 1))) (σ (.n (ppMergeY (c - 3) w + 2)))
      (σ (.n (ppMergeY (c - 3) w + 3)))

/-- **The walked path of tie `c` and `w` windows at `pcs_path`'s frame `σ`**, its position `q` and
its row given: its owner the hinted exponent under a tie below the cap's leaves, its siblings those
its `shake_window` and `shake_part` calls were hinted, and its nodes, its leaf's then the node
above each level it hashes. The memory is not read. -/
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

/-- The first value of the hinted row in the frame of the function that hashes a row of level `i`:
`pcs_leaf0`'s `row`, `pcs_leaf1`'s `cells`. -/
def leafRowVal (i : ℕ) : ℕ :=
  if i = 0 then val% «pcs_leaf0» "row[0]" else val% «pcs_leaf1» "cells[0]"

/-- **A row of level `i` off the frame of its leaf's call**: a level-0 row's `LANES_0` hinted words
of `K` (`pcs_leaf0`), a later one's `PCS_ROW_CELLS` hinted cells, two words a cell
(`pcs_leaf1`). -/
def leafRow (i : ℕ) (σ : Val) : List K :=
  if i = 0 then (List.range pcsLanes0).map fun t ↦ (σ (.n (leafRowVal i + t))).limb 0
  else (List.range pcsRowCells).flatMap fun t ↦
    [(σ (.n (leafRowVal i + t))).limb 0, (σ (.n (leafRowVal i + t))).limb 1]

/-- **The `j`-th walked path of level `i`, of `w` windows**, off the frames: the loop's frame at
`g^j` on its other arguments `la`, the tie it dispatches on, its query's position, its row off its
leaf's call's frame, and the path at its `pcs_path` call's frame (`pathWitness`), on its leaf, its
record and the one before in `links`, and the cap's leaves. -/
noncomputable def walkedAt (rd : Reader) (V : FrameMap) (i w : ℕ) (links eqw tabs leaves reached : E)
    (la : List E) (j : ℕ) : Walked :=
  let σ := V (queriesLoopFn i w) (gen ^ j :: la) []
  let query := σ (.n (valf% «pcs_queries» «_loop0» "query"))
  let leaf := σ (.n (valf% «pcs_queries» «_loop0» "leaf"))
  let tie := logGT (σ (.n (valf% «pcs_queries» «_loop0» "slot[1]"))) (pcsTies w)
  pathWitness tie w rd V
    (V (pcsPathName tie w)
      [leaf, pathRecPtr links j, links * gen ^ (pcsRec * j), links, gen ^ j, tabs, leaves, reached]
      [0])
    (kToNat ((memRead rd query 0).limb 0)) (leafRow i (V (leafFn i) [eqw, query] [leaf]))

/-! ## A level's phase -/

/-- The value of `pcs_tree`'s frame that holds its cap's buffer, at level `i`'s specialization: the
first word its `pcs_cap_hints` call returns. -/
def treeCapVal (i : ℕ) : ℕ :=
  if i = 0 then val% «pcs_tree__L1_L6» "cap" else val% «pcs_tree__L0_L5» "cap"

/-- The value of `pcs_tree`'s frame that holds the pointer to its cap's leaves, at level `i`'s
specialization: the second word its `pcs_cap_hints` call returns. -/
def treeLeavesVal (i : ℕ) : ℕ :=
  if i = 0 then val% «pcs_tree__L1_L6» "leaves" else val% «pcs_tree__L0_L5» "leaves"

/-- The value of `pcs_tree`'s frame that holds the pointer to the flags of its cap's leaves, at
level `i`'s specialization: the third word its `pcs_cap_hints` call returns. -/
def treeReachedVal (i : ℕ) : ℕ :=
  if i = 0 then val% «pcs_tree__L1_L6» "reached" else val% «pcs_tree__L0_L5» "reached"

/-- **The paths `pcs_queries` walked at level `i` of `2^n` words**, in the order of the walk, off
`pcs_tree`'s frame `σt`, its queries at `queries`: the `pcs_queries` call on the cap's leaves and
their flags and the eq table's last row, then its loop's iterations (`walkedAt`). -/
noncomputable def pcsWalkOf (rd : Reader) (V : FrameMap) (n i : ℕ) (σt : Val) (queries tabs : E) :
    List Walked :=
  let w := levelWindows n i
  let nG : E := gen ^ levelQueries n i
  let leaves := σt (.n (treeLeavesVal i))
  let reached := σt (.n (treeReachedVal i))
  let eqw := σt (.n (valf% «pcs_tree» "eqs")) * gen ^ (2 ^ levelFolds i - 2)
  let σq := V (queriesFn i w) [leaves, reached, eqw, queries, tabs, nG] [0]
  let links := σq (.n (valf% «pcs_queries» "links"))
  (List.range (levelQueries n i)).map
    (walkedAt rd V i w links eqw tabs leaves reached
      [nG, links, queries, σq (.n (valf% «pcs_queries» "n_last")), eqw, tabs, leaves, reached])

/-- **The phase of level `i` of `2^n` words**, off `pcs_tree`'s frame `σt`: the walked paths'
openings rebuilt against the cap in memory (`fullOpenings`), one a sampled query, the path its
mark names. -/
noncomputable def pcsPhaseOf (rd : Reader) (V : FrameMap) (n i : ℕ) (σt : Val) (queries tabs : E) :
    List LeanPcs.Opening :=
  let w := levelWindows n i
  let cd := levelCapDepth n i
  let full := fullOpenings (capLevel (capNode rd (σt (.n (treeCapVal i)))) (qw * w) cd)
    (qw * w) (qw * w + cd) (pcsWalkOf rd V n i σt queries tabs)
  (List.range (levelQueries n i)).map fun q ↦
    full.getD (idxLog (memRead rd queries (qMark + q))) default

/-- The arguments of level `i`'s `pcs_tree` call after its queries, its point and the tables: its
queries' count, its cap's depth from `PCS_CAP_MIN` and its windows less one, each in the exponent
(`LevelShapeAt`). -/
def treeShapeArgs (n i : ℕ) : List E :=
  [gen ^ levelQueries n i, gen ^ (levelCapDepth n i - pcsCapMin), gen ^ (levelWindows n i - 1)]

/-- **The phase of level `i` of the opening of `2^n` words**, off `pcs_open`'s frame `σo`: the
level's record, shape and point, its `pcs_level` call's frame, or `pcs_final`'s at the last level,
then its `pcs_tree` call's (`pcsPhaseOf`). -/
noncomputable def pcsLevelOf (rd : Reader) (V : FrameMap) (n : ℕ) (σo : Val) (tabs : E) (i : ℕ) :
    List LeanPcs.Opening :=
  let lv := levelRecPtr (σo (.n (val% «pcs_open» "chain"))) i
  let ls := levelShapePtr (σo (.n (val% «pcs_open» "shape"))) i
  let pt := if i = 0 then σo (.n (val% «pcs_open» "pt"))
    else σo (.n (val% «pcs_open» "pt")) * gen ^ (1 + pcsFold * i)
  if i + 1 < levelCount n then
    let σl := V (levelFn i) [lv, ls, pt, tabs] []
    let queries := σl (.n (valf% «pcs_level» "queries"))
    pcsPhaseOf rd V n i
      (V (treeFn i) (queries :: pt :: tabs :: treeShapeArgs n i)
        [σl (.n (valf% «pcs_level» "r0")), σl (.n (valf% «pcs_level» "r1")),
          σl (.n (valf% «pcs_level» "r2"))])
      queries tabs
  else
    let σl := V (fn_idx% «pcs_final») [lv, ls, pt, tabs, gen ^ (residualVars n - 1)]
      [σo (.n (val% «pcs_open» "claim")), σo (.n (val% «pcs_open» "yr_at_tail"))]
    let queries := σl (.n (val% «pcs_final» "queries"))
    pcsPhaseOf rd V n i
      (V (treeFn i) (queries :: pt :: tabs :: treeShapeArgs n i)
        [σl (.n (val% «pcs_final» "r0")), σl (.n (val% «pcs_final» "r1")),
          σl (.n (val% «pcs_final» "r2"))])
      queries tabs

/-! ## A claim and its opening -/

/-- **The commitment a claim's record at `crec` holds**: its root's five lanes, then its
out-of-domain value (`ClaimRec.cells`). -/
def commitmentAt (rd : Reader) (crec : E) : Commitment :=
  ⟨digestAtLanes rd crec, memRead rd crec 5⟩

/-- **The claim of `2^n` words** whose point is at `point` and whose value the record at `crec`
holds. -/
def claimAt (rd : Reader) (n : ℕ) (point crec : E) : PcsClaim n :=
  ⟨Vector.ofFn fun j : Fin n ↦ memRead rd point j, memRead rd crec 6⟩

/-- **One claim of a statement and its opening**, off its `pcs_claim_opening` call at `hl`: the
claim's bytes off its record and its point, and the proof written from what its `pcs_open` call
read, the scalars of its stream and each level's phase. -/
noncomputable def pcsOpeningOf (rd : Reader) (V : FrameMap) (hl tabs : E) : Bytes × Proof :=
  let σc := V (fn_idx% «pcs_claim_opening») [hl, tabs] []
  let nsel := σc (.n (val% «pcs_claim_opening» "nsel"))
  let point := σc (.n (val% «pcs_claim_opening» "point"))
  let crec := σc (.n (val% «pcs_claim_opening» "crec"))
  let n := pcsMinVars + logGT nsel pcsNSizes
  let σo := V (fn_idx% «pcs_open»)
    [nsel, crec, point, σc (.n (val% «pcs_claim_opening» "oodp")), tabs] []
  (claimBytes ⟨n, 1⟩ (commitmentAt rd crec) (claimAt rd n point crec),
    proofOfRead n (commitmentAt rd crec).root
      (readN rd (σo (.n (val% «pcs_open» "stream"))) (openScalars n))
      ((List.range (levelCount n)).map (pcsLevelOf rd V n σo tabs)))

/-! ## A statement -/

/-- **The claims and openings a `verify_lean_pcs_statement` call checked**, off its valuation `σ`:
as many as its hinted `last = g^(k - 1)` says, claim `c` at `hl · g^(5c)`. -/
noncomputable def pcsWitOf (rd : Reader) (σ : Val) (V : FrameMap) : List (Bytes × Proof) :=
  let hl := σ (.n (val% «verify_lean_pcs_statement» "hl"))
  let tabs := σ (.n (val% «verify_lean_pcs_statement» "tabs"))
  (List.range (logGT (σ (.n (val% «verify_lean_pcs_statement» "last"))) pcsMaxClaims + 1)).map
    fun c ↦ pcsOpeningOf rd V (hashPtr hl c) tabs

end LeanVM.Guest.B1.Pcs

end
