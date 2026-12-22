/-
  LeanVM.Guest.B1.Pcs.Witness

  The claims and the openings a `verify_lean_pcs_statement` call checked, read off its frames and
  the memory.
-/

module

public import LeanVM.Guest.B1.Pcs.Paths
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
import LeanVM.Guest.Data.ValNames.«pcs_queries__L»
import LeanVM.Guest.Data.ValNames.«pcs_queries__L_loop0»
import LeanVM.Guest.Data.ValNames.«pcs_leaf0»
import LeanVM.Guest.Data.ValNames.«pcs_leaf1»
import LeanVM.Guest.Data.ValNames.«pcs_path__L3_L1»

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
  query's position, its row off its leaf's call's frame (`leafRow`), its owner off `pcs_path`'s
  frame under a tie below the cap, and its siblings and nodes off its record's runs
  (`walkedOf`, `recSibling`, `recNodeAbove`: `PathRecAt`, `RunAt`).

The specializations are functions of their constants: `levelFn`, `treeFn`, `leafFn`, `queriesFn`,
`queriesLoopFn`, `pathFn`, and the owner's value `ownerVal`; `witnessFns_canon`: each is a
function's index.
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

/-- The ties `pcs_queries` dispatches on, at the most windows. -/
abbrev pcsTies : ℕ := pcsTieLevel + qw * pcsWindows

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

/-- `pcs_path`'s specialization at `w` windows and the tie `c`. -/
def pathFn (w c : ℕ) : ℕ :=
  [fn_idx% «pcs_path__L0_L1», fn_idx% «pcs_path__L0_L2», fn_idx% «pcs_path__L0_L3»,
    fn_idx% «pcs_path__L0_L4»].getD (w - 1) 1 + c

/-- The value of the hinted owner in `pcs_path`'s specialization at the tie `c`: the checks before
its hint grow by two values a window above the one the paths part in. -/
def ownerVal (c : ℕ) : ℕ := val% «pcs_path__L3_L1» "owner" + 2 * ((c - pcsTieLevel) / qw)

/-- **The specializations the witness names are functions' indices.** -/
theorem witnessFns_canon :
    ((List.range 2).all fun i ↦ isFunctionIndex (levelFn i) && isFunctionIndex (treeFn i) &&
        isFunctionIndex (leafFn i) &&
        (List.range' 1 pcsWindows).all fun w ↦
          isFunctionIndex (queriesFn i w) && isFunctionIndex (queriesLoopFn i w)) &&
      ((List.range' 1 pcsWindows).all fun w ↦
        (List.range (pcsTieLevel + qw * w)).all fun c ↦ isFunctionIndex (pathFn w c)) &&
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

/-! ## A walked path off its record -/

/-- Level `k`'s hinted sibling of the path whose record is at `rec`: block `k % QW` of the run of
its window `k / QW` (`RunAt`). -/
def recSibling (rd : Reader) (rec : E) (k : ℕ) : Digest320 :=
  let run := memRead rd rec (k / qw)
  let off := pcsBlk * (k % qw) + pcsSib
  sibOfCells (memRead rd run off) (memRead rd run (off + 1)) (memRead rd run (off + 2))

/-- The node above level `k` of the path whose record is at `rec`: the block after level `k`'s in
the run of its window (`RunAt`). -/
def recNodeAbove (rd : Reader) (rec : E) (k : ℕ) : Digest320 :=
  nodeAtOff rd (memRead rd rec (k / qw)) (pcsBlk * (k % qw + 1))

/-- **A walked path of `w` windows off its record at `rec`**, its position, row, tie's number and
owner given: the siblings of the levels its tie hashes, and its nodes, its leaf's then the node
above each of those levels. -/
def walkedOf (rd : Reader) (w : ℕ) (rec : E) (position : ℕ) (row : List K) (tie owner : ℕ) :
    Walked :=
  let hashed := (Tie.ofCode tie).hashed (qw * w)
  { leafIndex := position
    leaf := row
    tie := Tie.ofCode tie
    owner := owner
    siblings := (List.range hashed).map (recSibling rd rec)
    nodes := nodeAtOff rd (memRead rd rec recLeaf) 0 :: (List.range hashed).map (recNodeAbove rd rec) }

/-! ## A walked path off the frames -/

/-- **A row of level `i` off the frame of its leaf's call**: a level-0 row's `LANES_0` hinted words
of `K` (`pcs_leaf0`), a later one's `PCS_ROW_CELLS` hinted cells, two words a cell
(`pcs_leaf1`). -/
def leafRow (i : ℕ) (σ : Val) : List K :=
  if i = 0 then (List.range pcsLanes0).map fun t ↦ (σ (.n (val% «pcs_leaf0» "row[0]" + t))).limb 0
  else (List.range pcsRowCells).flatMap fun t ↦
    [(σ (.n (val% «pcs_leaf1» "cells[0]" + t))).limb 0,
      (σ (.n (val% «pcs_leaf1» "cells[0]" + t))).limb 1]

/-- **The `j`-th walked path of level `i`, of `w` windows**, off the frames: the loop's frame at
`g^j` on its other arguments `la`, the tie it dispatches on, its query's position, its row off its
leaf's call's frame, its owner off its `pcs_path` call's frame under a tie below the cap's leaves,
and its record in `links` (`walkedOf`). -/
noncomputable def walkedAt (rd : Reader) (V : FrameMap) (i w : ℕ) (links eqw tabs leaves reached : E)
    (la : List E) (j : ℕ) : Walked :=
  let σ := V (queriesLoopFn i w) (gen ^ j :: la) []
  let query := σ (.n (valf% «pcs_queries» «_loop0» "query"))
  let leaf := σ (.n (valf% «pcs_queries» «_loop0» "leaf"))
  let tie := logGT (σ (.n (valf% «pcs_queries» «_loop0» "slot[1]"))) pcsTies
  let prec := pathRecPtr links j
  let owner := if pcsTieLevel ≤ tie then
      Main.gLog (V (pathFn w tie)
        [leaf, prec, links * gen ^ (pcsRec * j), links, gen ^ j, tabs, leaves, reached] [0]
        (.n (ownerVal tie)))
    else 0
  walkedOf rd w prec (kToNat ((memRead rd query 0).limb 0)) (leafRow i (V (leafFn i) [eqw, query] [leaf]))
    tie owner

/-! ## A level's phase -/

/-- **The paths `pcs_queries` walked at level `i` of `2^n` words**, in the order of the walk, off
`pcs_tree`'s frame `σt`, its queries at `queries`: the `pcs_queries` call on the cap's leaves and
their flags and the eq table's last row, then its loop's iterations (`walkedAt`). -/
noncomputable def pcsWalkOf (rd : Reader) (V : FrameMap) (n i : ℕ) (σt : Val) (queries tabs : E) :
    List Walked :=
  let w := levelWindows n i
  let cd := levelCapDepth n i
  let nG : E := gen ^ levelQueries n i
  let leaves := σt (.n (valf% «pcs_tree» "cap")) * gen ^ (3 * 2 ^ cd)
  let reached := σt (.n (valf% «pcs_tree» "flags")) * gen ^ 2 ^ cd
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
  let full := fullOpenings (capLevel (capNode rd (σt (.n (valf% «pcs_tree» "cap")))) (qw * w) cd)
    (qw * w) (qw * w + cd) (pcsWalkOf rd V n i σt queries tabs)
  (List.range (levelQueries n i)).map fun q ↦
    full.getD (Main.gLog (memRead rd queries (qMark + q))) default

/-- The arguments of level `i`'s `pcs_tree` call after its queries, its point and the tables: its
queries' count, its cap's leaves, its cap's depth from `PCS_CAP_MIN` and its windows less one, each
in the exponent (`LevelShapeAt`). -/
def treeShapeArgs (n i : ℕ) : List E :=
  [gen ^ levelQueries n i, gen ^ 2 ^ levelCapDepth n i, gen ^ (levelCapDepth n i - pcsCapMin),
    gen ^ (levelWindows n i - 1)]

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
