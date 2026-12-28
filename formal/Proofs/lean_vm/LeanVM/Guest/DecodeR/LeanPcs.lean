module

public import LeanVM.Guest.DecodeR.Whir
public import LeanVM.Guest.B1.LeanPcs.Witness
public import LeanVM.Guest.Fast.LeanPcs
public import LeanVM.Guest.B1.LeanPcs.MergeInterface
import LeanVM.ToMathlib.List
public import LeanVM.Ram.Decoder.Bytes
import LeanVM.Guest.Fast.DiscreteLog
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«verify_lean_pcs_statement»
import LeanVM.Guest.Data.ValNames.«lean_pcs_claim_opening_proof»
import LeanVM.Guest.Data.ValNames.«lean_pcs_open»
import LeanVM.Guest.Data.ValNames.«lean_pcs_level__L»
import LeanVM.Guest.Data.ValNames.«lean_pcs_final»
import LeanVM.Guest.Data.ValNames.«lean_pcs_tree__L»
import LeanVM.Guest.Data.ValNames.«lean_pcs_queries__L»
import LeanVM.Guest.Data.ValNames.«lean_pcs_queries__L_loop0»
import LeanVM.Guest.Data.ValNames.«merge_lean_pcs_statements»

/-!
# A raw leanPCS statement's claims and opening proofs, off the sites

`leanPcsWitR T d L fo` reads what a `verify_lean_pcs_statement` call checked
(`B1.LeanPcs.leanPcsWitOf`: each claim's bytes with its opening proof) off its frame `fo`, every
frame word at the sites' cells. `leanPcsWitR_eq`: off a lane table of `256` powers and a logarithm,
it is `leanPcsWitOf` of the frame map's frame. `mergeHashesR T d L fo` reads the claim hashes a
`merge_lean_pcs_statements` call read (`B1.LeanPcs.mergeHashesOf`) off its frame `fo`:
`mergeHashesR_eq`.
-/

namespace LeanVM.Guest.DecodeR

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest.Fast LeanVM.Guest.Sites
open LeanVM.Ram LeanVM.Guest.B1 LeanVM.Guest.B1.LeanPcs LeanVM.Protocol LeanVM.Protocol.Verifier
open LeanVM.Guest.Located LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile (Bytes besideAt)
open LeanVM.Node (OpenedLeanPcsClaim)
open LeanPcs

@[expose] public section

variable {κ : ℕ}

/-! ## The readers -/

/-- The words of the frame `fo` at the `n` cells of the site `a` from `k`. -/
def siteWords (d : Dict) (L : MemoryImage κ) (fo : Option K) (a : Array ℕ) (k n : ℕ) : Array E :=
  (fwList d L fo (siteRun a k n)).toArray

/-- **A `shake_window` or `shake_part` frame's node, siblings and nodes above**, off its row `row`
of the site `a`, its first `levels` levels (`frameNodeIn`, `frameSibs`, `frameNodes`). -/
def shakeDataR (d : Dict) (L : MemoryImage κ) (fo : Option K) (a : Array ℕ) (row levels : ℕ) :
    Digest320 × List Digest320 × List Digest320 :=
  let ws := siteWords d L fo a (row * leanPcsShakeReads) (3 + 6 * levels)
  (nodeOfCells (ws.getD 0 0) (ws.getD 1 0) (ws.getD 2 0),
    (List.range levels).map fun r ↦
      sibOfCells (ws.getD (3 + 6 * r) 0) (ws.getD (3 + 6 * r + 1) 0) (ws.getD (3 + 6 * r + 2) 0),
    (List.range levels).map fun r ↦
      nodeOfCells (ws.getD (3 + 6 * r + 3) 0) (ws.getD (3 + 6 * r + 4) 0)
        (ws.getD (3 + 6 * r + 5) 0))

/-- **The windows a walk hashed**, `n` of them from window `v`, off `lean_pcs_path`'s words `pw`
(`walkFrames`): each one's `shake_window` frame's data. -/
def walkFramesR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (pw : Array E) :
    ℕ → ℕ → List (Digest320 × List Digest320 × List Digest320)
  | 0, _ => []
  | n + 1, v =>
    shakeDataR d L
        (frR d (shakeWindowNames.getD (logGTR d (pw.getD (2 + 3 * v) 0) (2 ^ qw)) 0)
          [pw.getD (2 + 3 * v + 1) 0] [pw.getD (2 + 3 * v + 2) 0])
        T.leanPcsWindowWords (logGTR d (pw.getD (2 + 3 * v) 0) (2 ^ qw)) qw ::
      walkFramesR T d L pw n (v + 1)

/-- **The part of a window a merged path hashed** (`partFrame`), off `lean_pcs_path`'s words `pw`. -/
def partFrameR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (pw : Array E) (dd : ℕ) :
    List (Digest320 × List Digest320 × List Digest320) :=
  if ppB dd = 0 then [] else
    [shakeDataR d L
      (frR d (shakePartNames.getD (logGTR d (pw.getD 14 0) leanPcsPartArms) 0) [pw.getD 15 0]
        [pw.getD 16 0])
      T.leanPcsPartWords (logGTR d (pw.getD 14 0) leanPcsPartArms)
      (partLevels (logGTR d (pw.getD 14 0) leanPcsPartArms))]

/-- **The walked path of tie `c` and `w` windows off `lean_pcs_path`'s frame `fo`** (`pathWitness`). -/
def pathWitnessR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (c w : ℕ)
    (fo : Option K) (q : ℕ) (row : List K) : Walked :=
  let pw := siteWords d L fo T.leanPcsPathWords (ppPlace c w * leanPcsPathReads) leanPcsPathReads
  let fs := if c < 2 then walkFramesR T d L pw w 0 else if c = 2 then []
    else walkFramesR T d L pw (ppI w (c - 3)) 0 ++ partFrameR T d L pw (c - 3)
  { leafIndex := q
    leaf := row
    tie := Tie.ofCode c
    owner := if 3 ≤ c then idxLogR d (pw.getD 1 0) else 0
    siblings := fs.flatMap fun f ↦ f.2.1
    nodes := (match fs with
        | [] => nodeOfCells (pw.getD 17 0) (pw.getD 18 0) (pw.getD 19 0)
        | f :: _ => f.1) :: fs.flatMap fun f ↦ f.2.2 }

/-- **A row of level `i` off its leaf's call's frame `fo`** (`leafRow`). -/
def leafRowR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (i : ℕ) (fo : Option K) : List K :=
  if i = 0 then rowOfWords (fwList d L fo (siteRun T.leanPcsLeaf0Row 0 (leanPcsLanes0 / 2)))
  else rowOfWords (fwList d L fo (siteRun T.leanPcsLeaf1Row 0 leanPcsRowCells))

/-- The kind of level `i` in the sites' rows: `0` at level `0`, else `1`. -/
def lvKind (i : ℕ) : ℕ := if i = 0 then 0 else 1

/-- **A walked path of level `i`**, off the loop's frame at `gj`, its record at `cur` after the
record at `prev` in the links: `walkedAtR` with the powers of `g` given. -/
def walkedAtP (T : CellTabs) (d : Dict) (L : MemoryImage κ) (i w : ℕ)
    (links eqw tabs leaves reached : E) (la : List E) (gj prev cur : E) : Walked :=
  let lw := siteWords d L (frR d (queriesLoopFn i w) (gj :: la) []) T.leanPcsLoopWords
    ((lvKind i * 4 + (w - 1)) * 3) 3
  let tie := logGTR d (lw.getD 2 0) (leanPcsTies w)
  pathWitnessR T d L tie w
    (frR d (leanPcsPathName tie w) [lw.getD 1 0, cur, prev, links, gj, tabs, leaves, reached] [0])
    (kToNat ((wordR d L ((lw.getD 0 0).limb 0 * addressOfIndex 0)).limb 0))
    (leafRowR T d L i (frR d (leafFn i) [eqw, lw.getD 0 0] [lw.getD 1 0]))

/-- **The `j`-th walked path of level `i`** (`walkedAt`), off the loop's frame at `g^j`. -/
def walkedAtR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (i w : ℕ)
    (links eqw tabs leaves reached : E) (la : List E) (j : ℕ) : Walked :=
  walkedAtP T d L i w links eqw tabs leaves reached la (gen ^ j) (links * gen ^ (leanPcsRec * j))
    (pathRecPtr links j)

/-- The `n` walked paths from the one whose loop frame is at `gj` and whose record follows the one
at `prev`, a record `step` wide: each path's powers of `g` are products of the path before's. -/
def walkedsP (T : CellTabs) (d : Dict) (L : MemoryImage κ) (i w : ℕ)
    (links eqw tabs leaves reached : E) (la : List E) (step : E) : ℕ → E → E → List Walked
  | 0, _, _ => []
  | n + 1, gj, prev =>
    let cur := prev * step
    walkedAtP T d L i w links eqw tabs leaves reached la gj prev cur ::
      walkedsP T d L i w links eqw tabs leaves reached la step n (gj * gen) cur

/-- The walked paths `j, j + 1, …`, `n` of them: the powers of `g` of path `j` by squaring, each
later path's by a product (`walkedsP`). -/
def walkedsR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (i w : ℕ)
    (links eqw tabs leaves reached : E) (la : List E) (n j : ℕ) : List Walked :=
  let p := gen ^ (leanPcsRec * j)
  walkedsP T d L i w links eqw tabs leaves reached la (gen ^ leanPcsRec) n (gen ^ j) (links * p)

/-- A node off its three cells from the address `a` on (`nodeAtOff`). -/
def nodeAtR (d : Dict) (L : MemoryImage κ) (a : K) : Digest320 :=
  nodeOfCells (wordR d L a) (wordR d L (a * Parameters.g))
    (wordR d L (a * Parameters.g * Parameters.g))

/-- **The siblings of position `q` inside the cap at `cap`, levels `pd + m - 1` down to `pd`,
before `acc`**, the cap `cd` levels deep, by two squares a level: `p` is `g^(3·(q / 2^(pd + m)))`
and `b` is `g^(3·2^(cd + 1 - m))`. -/
def capDownR (d : Dict) (L : MemoryImage κ) (cap : E) (pd q : ℕ) :
    ℕ → K → K → List Digest320 → List Digest320
  | 0, _, _, acc => acc
  | m + 1, p, b, acc =>
    let s := p * p
    let t := s * addressOfIndex 3
    if q / 2 ^ (pd + m) % 2 = 0 then
      capDownR d L cap pd q m s (b * b) (nodeAtR d L (cap.limb 0 * b * t) :: acc)
    else capDownR d L cap pd q m t (b * b) (nodeAtR d L (cap.limb 0 * b * s) :: acc)

/-- **The siblings of position `q` inside the cap at `cap`**, of depth `cd` over leaves at level
`pd`, from the cap's leaves up (`capPath` of `capLevel`, `capNode`). -/
def capPathR (d : Dict) (L : MemoryImage κ) (cap : E) (pd cd q : ℕ) : List Digest320 :=
  let a := addressOfIndex (q / 2 ^ (pd + cd))
  capDownR d L cap pd q cd (a * a * a) (addressOfIndex 6) []

/-- Each walked path with the cap's siblings of its position, read where its tie reaches the
cap. -/
def withCapR (d : Dict) (L : MemoryImage κ) (cap : E) (pd cd : ℕ) :
    List Walked → List (Walked × List Digest320)
  | [] => []
  | w :: ws =>
    (w, if w.tie.code < 2 then capPathR d L cap pd cd w.leafIndex else []) ::
      withCapR d L cap pd cd ws

/-- `fullStepAt`, the cap's siblings `cp` of the path's position given. -/
def fullStepP (depth : ℕ) (ws : List Walked) (acc : List LeanPcs.Opening) (w : Walked)
    (cp : List Digest320) : Tie → LeanPcs.Opening
  | .first => ⟨w.leafIndex, w.leaf, w.siblings ++ cp⟩
  | .cap => ⟨w.leafIndex, w.leaf, w.siblings ++ cp⟩
  | .same => acc.getLastD default
  | .level t => ⟨w.leafIndex, w.leaf, w.siblings ++
      (ws.getD w.owner default).nodes.getD (depth - 1 - t) default ::
        (acc.getD w.owner default).path.drop (depth - 1 - t + 1)⟩

/-- **The openings of the walked paths `ps`, after those of `acc`**, each path with the cap's
siblings of its position (`fullUpTo`). -/
def fullFromP (depth : ℕ) (ws : List Walked) :
    List (Walked × List Digest320) → List LeanPcs.Opening → List LeanPcs.Opening
  | [], acc => acc
  | p :: ps, acc => fullFromP depth ws ps (acc ++ [fullStepP depth ws acc p.1 p.2 p.1.tie])

/-- **One opening a sampled query**, queries `q, q + 1, …`, `n` of them: the rebuilt opening its
mark names. -/
def queryMarksR (d : Dict) (L : MemoryImage κ) (full : Array LeanPcs.Opening)
    (queries : E) : ℕ → ℕ → List LeanPcs.Opening
  | 0, _ => []
  | n + 1, q =>
    full.getD (idxLogR d (wordR d L (queries.limb 0 * addressOfIndex (qMark + q)))) default ::
      queryMarksR d L full queries n (q + 1)

/-- **The paths `lean_pcs_queries` walked at level `i` of `2^n` words** (`leanPcsWalkOf`), off
`lean_pcs_tree`'s words `tw` (`leanPcsTreeVals`). -/
def leanPcsWalkR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (n i : ℕ)
    (tw : Array E) (queries tabs : E) : List Walked :=
  let w := levelWindows n i
  let nG : E := gen ^ levelQueries n i
  let leaves := tw.getD 1 0
  let reached := tw.getD 2 0
  let eqw := if i = 0 then tw.getD 3 0 else tw.getD 3 0 * gen ^ (2 ^ levelFolds i - 2)
  let qws := siteWords d L (frR d (queriesFn i w) [leaves, reached, eqw, queries, tabs, nG] [0])
    T.leanPcsQueriesWords ((lvKind i * 4 + (w - 1)) * 2) 2
  walkedsR T d L i w (qws.getD 0 0) eqw tabs leaves reached
    [nG, qws.getD 0 0, queries, qws.getD 1 0, eqw, tabs, leaves, reached] (levelQueries n i) 0

/-- **The phase of level `i` of `2^n` words off `lean_pcs_tree`'s frame `ft`** (`leanPcsPhaseOf`). -/
def leanPcsPhaseR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (n i : ℕ)
    (ft : Option K) (queries tabs : E) : List LeanPcs.Opening :=
  let tw := siteWords d L ft T.leanPcsTreeWords (lvKind i * 4) 4
  let ws := leanPcsWalkR T d L n i tw queries tabs
  queryMarksR d L
    (fullFromP (qw * levelWindows n i) ws
      (withCapR d L (tw.getD 0 0) (qw * levelWindows n i) (levelCapDepth n i) ws) []).toArray
    queries (levelQueries n i) 0

/-- **The phase of level `i` of the opening proof of `2^n` words** (`leanPcsLevelOf`), off
`lean_pcs_open`'s words `ow` (`OpenWords`). -/
def leanPcsLevelR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (n : ℕ)
    (ow : Array E) (tabs : E) (i : ℕ) : List LeanPcs.Opening :=
  let lv := levelRecPtr (ow.getD 0 0) i
  let ls := levelShapePtr (ow.getD 1 0) i
  let pt := if i = 0 then ow.getD 2 0 else ow.getD 2 0 * gen ^ (1 + leanPcsFold * i)
  if i + 1 < levelCount n then
    let lw := siteWords d L (frR d (levelFn i) [lv, ls, pt, tabs] []) T.leanPcsLevelWords
      (lvKind i * 4) 4
    leanPcsPhaseR T d L n i
      (frR d (treeFn i) (lw.getD 0 0 :: pt :: tabs :: treeShapeArgs n i)
        [lw.getD 1 0, lw.getD 2 0, lw.getD 3 0])
      (lw.getD 0 0) tabs
  else
    let lw := siteWords d L
      (frR d (fn_idx% «lean_pcs_final») [lv, ls, pt, tabs, gen ^ (residualVars n - 1)]
        [ow.getD 4 0, ow.getD 5 0])
      T.leanPcsWords 13 4
    leanPcsPhaseR T d L n i
      (frR d (treeFn i) (lw.getD 0 0 :: pt :: tabs :: treeShapeArgs n i)
        [lw.getD 1 0, lw.getD 2 0, lw.getD 3 0])
      (lw.getD 0 0) tabs

/-- The phases of levels `i, i + 1, …`, `m` of them. -/
def leanPcsLevelsR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (n : ℕ)
    (ow : Array E) (tabs : E) : ℕ → ℕ → List (List LeanPcs.Opening)
  | 0, _ => []
  | m + 1, i => leanPcsLevelR T d L n ow tabs i :: leanPcsLevelsR T d L n ow tabs m (i + 1)

/-- **A claim's bytes** (`LeanPcs.Claim.encode`), from its parts. -/
def claimBytesL (n : ℕ) (root : Digest320) (ood : E) (point : List E) (value : E) : Bytes :=
  [version.toUInt8, n.toUInt8] ++ (digestBytes root ++ elementBytes ood) ++
    point.flatMap elementBytes ++ elementBytes value

/-- A digest off its five words of `K` at `p` (`digestAtLanes`). -/
def digestAtLanesR (d : Dict) (L : MemoryImage κ) (p : E) : Digest320 :=
  #v[(wordR d L (p.limb 0 * addressOfIndex 0)).c0.lane,
    (wordR d L (p.limb 0 * addressOfIndex 1)).c0.lane,
    (wordR d L (p.limb 0 * addressOfIndex 2)).c0.lane,
    (wordR d L (p.limb 0 * addressOfIndex 3)).c0.lane,
    (wordR d L (p.limb 0 * addressOfIndex 4)).c0.lane]

/-- **One claim of a statement and its opening proof** (`leanPcsOpeningProofOf`), off its
`lean_pcs_claim_opening_proof` call at `hl`. -/
def leanPcsOpeningProofR (T : CellTabs) (d : Dict) (L : MemoryImage κ)
    (hl tabs : E) : OpenedLeanPcsClaim :=
  let cw := siteWords d L (frR d (fn_idx% «lean_pcs_claim_opening_proof») [hl, tabs] []) T.leanPcsWords 3 4
  let n := leanPcsMinVars + logGTR d (cw.getD 0 0) leanPcsNSizes
  let ow := siteWords d L
    (frR d (fn_idx% «lean_pcs_open») [cw.getD 0 0, cw.getD 2 0, cw.getD 1 0, cw.getD 3 0, tabs] [])
    T.leanPcsWords 7 6
  ⟨claimBytesL n (digestAtLanesR d L (cw.getD 2 0))
      (wordR d L ((cw.getD 2 0).limb 0 * addressOfIndex 5))
      (wordsFromR d L ((cw.getD 1 0).limb 0) n)
      (wordR d L ((cw.getD 2 0).limb 0 * addressOfIndex 6)),
    proofOfRead n (digestAtLanesR d L (cw.getD 2 0))
      (wordsFromR d L ((ow.getD 3 0).limb 0) (openScalars n))
      (leanPcsLevelsR T d L n ow tabs (levelCount n) 0)⟩

/-- Claims `c, c + 1, …` of a statement, `m` of them. -/
def leanPcsOpeningProofsR (T : CellTabs) (d : Dict) (L : MemoryImage κ)
    (hl tabs : E) : ℕ → ℕ → List OpenedLeanPcsClaim
  | 0, _ => []
  | m + 1, c =>
    leanPcsOpeningProofR T d L (hashPtr hl c) tabs :: leanPcsOpeningProofsR T d L hl tabs m (c + 1)

/-- **The claims and opening proofs a `verify_lean_pcs_statement` call checked, off its frame `fo`**
(`leanPcsWitOf`). -/
def leanPcsWitR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (fo : Option K) :
    List OpenedLeanPcsClaim :=
  let vw := siteWords d L fo T.leanPcsWords 0 3
  leanPcsOpeningProofsR T d L (vw.getD 0 0) (vw.getD 1 0) (logGTR d (vw.getD 2 0) leanPcsMaxRaw + 1) 0

/-- **The claim hash whose five lanes lie at `p`** (`laneHash`): the bytes of the five words' low
limbs, read once as an array. -/
def laneHashR (d : Dict) (L : MemoryImage κ) (p : E) : _root_.LeanPcs.ClaimHash :=
  Ram.Decoder.vec40Of ((wordsFromR d L (p.limb 0) 5).flatMap fun w ↦ K.toBytes (w.limb 0)).toArray 40 0 0

/-- The claim hashes `c, c + 1, …` of the five-cell records from the cell at `a`, `m` of them,
each record's cell off the table of powers (`addressOfIndex`). -/
def laneHashesR (d : Dict) (L : MemoryImage κ) (a : K) : ℕ → ℕ → List _root_.LeanPcs.ClaimHash
  | 0, _ => []
  | m + 1, c => laneHashR d L (ofK (a * addressOfIndex (5 * c))) :: laneHashesR d L a m (c + 1)

/-- **The claim hashes a `merge_lean_pcs_statements` call read, off its frame `fo`**
(`mergeHashesOf`): the first statement's `a` at `hl`, then the second's. -/
def mergeHashesR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (fo : Option K) :
    List _root_.LeanPcs.ClaimHash × List _root_.LeanPcs.ClaimHash :=
  let mw := siteWords d L fo T.leanPcsWords 17 3
  let a := logGTR d (mw.getD 1 0) _root_.LeanPcs.maxClaimsPerStatement + 1
  (laneHashesR d L ((mw.getD 0 0).limb 0) a 0,
    laneHashesR d L ((mw.getD 0 0).limb 0) (logGTR d (mw.getD 2 0) _root_.LeanPcs.maxClaimsPerStatement + 1) a)

/-- **The small index off the lane table is the witness's** (`idxLog`). -/
theorem idxLogR_idxLog {d : Dict} (hls : Lanes512 d) {dl₀ : K → Option ℕ}
    (hdl : DiscreteLogSpec (dlR d dl₀)) (x : E) : idxLogR d x = idxLog x := by
  rw [hls.idxLogR_eq hdl, gLogR_eq hdl]
  rfl

/-! ## A frame's words at a site -/

section Words

variable (d : Dict) (L : MemoryImage κ)

/-- **A site's words are the valuation's**, where the site's cells are the function's. -/
theorem siteWords_getD {σ : Val} {fo : Option K} {f : ℕ}
    (hσ : ∀ v, σ (.n v) = fwR d L fo (cellOf f v)) {a : Array ℕ} {k n : ℕ} {vals : ℕ → ℕ}
    (h : ∀ t < n, siteAt a (k + t) = cellOf f (vals t)) {t : ℕ} (ht : t < n) :
    (siteWords d L fo a k n).getD t 0 = σ (.n (vals t)) := by
  rw [siteWords, siteRun, fwList_map, getD_toArray_map_range _ _ ht, h t ht, hσ]

/-- The frame map's frame of a function's index is read at the function's cells. -/
theorem framesR_cells {f : ℕ} (hf : canonIndex f = f) (args rets : List E) (v : ℕ) :
    framesR d L f args rets (.n v) = fwR d L (frR d f args rets) (cellOf f v) := by
  rw [framesR_n, hf]

theorem memRead_rdR (p : E) (off : ℕ) :
    memRead (rdR d L) p off = wordR d L (p.limb 0 * addressOfIndex off) := rfl

end Words

/-! ## A shake frame -/

theorem leanPcsShakeVal_in (k levels : ℕ) {t : ℕ} (ht : t < 3) : leanPcsShakeVal k levels t = 1 + t := by
  unfold leanPcsShakeVal; rw [ite_eq_left ht]

theorem leanPcsShakeVal_sib (k : ℕ) {levels r j : ℕ} (hr : r < levels) (hj : j < 3) :
    leanPcsShakeVal k levels (3 + 6 * r + j) = shC k r + j := by
  have e1 : (3 + 6 * r + j - 3) / 6 = r := by omega
  have e2 : (3 + 6 * r + j - 3) % 6 = j := by omega
  unfold leanPcsShakeVal
  rw [ite_eq_right (by omega), e1, e2, ite_eq_left hr, ite_eq_left hj]

theorem leanPcsShakeVal_node (k : ℕ) {levels r j : ℕ} (hr : r < levels) (hj : j < 3) :
    leanPcsShakeVal k levels (3 + 6 * r + (3 + j)) = shO k r + j := by
  have e1 : (3 + 6 * r + (3 + j) - 3) / 6 = r := by omega
  have e2 : (3 + 6 * r + (3 + j) - 3) % 6 = 3 + j := by omega
  unfold leanPcsShakeVal
  rw [ite_eq_right (by omega), e1, e2, ite_eq_left hr, ite_eq_right (by omega), Nat.add_sub_cancel_left]

/-- A shake frame's data as the witness reads it. -/
def frameData (f : ℕ × ℕ × Val) : Digest320 × List Digest320 × List Digest320 :=
  (frameNodeIn f.2.2, frameSibs f.1 f.2.1 f.2.2, frameNodes f.1 f.2.1 f.2.2)

/-- **A shake frame's data off the sites is the witness's**, the site's row the frame's
function's words at order bits `k` and `levels` levels. -/
theorem shakeDataR_eq (d : Dict) (L : MemoryImage κ) {σ : Val} {fo : Option K} {f : ℕ}
    (hσ : ∀ v, σ (.n v) = fwR d L fo (cellOf f v)) {a : Array ℕ} {row k levels : ℕ}
    (h : ∀ t < leanPcsShakeReads, siteAt a (row * leanPcsShakeReads + t) = cellOf f (leanPcsShakeVal k levels t))
    (hl : levels ≤ qw) :
    shakeDataR d L fo a row levels = frameData (k, levels, σ) := by
  have hq : qw = 6 := by decide
  have hR : leanPcsShakeReads = 39 := rfl
  rw [hq] at hl
  have hw : ∀ t < 3 + 6 * levels,
      (siteWords d L fo a (row * leanPcsShakeReads) (3 + 6 * levels)).getD t 0 =
        σ (.n (leanPcsShakeVal k levels t)) := fun t ht ↦
    siteWords_getD d L hσ (fun t ht ↦ h t (by rw [hR]; omega)) ht
  unfold shakeDataR frameData frameNodeIn frameSibs frameNodes
  dsimp only
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · show nodeOfCells _ _ _ = nodeOfCells _ _ _
    rw [hw 0 (by omega), hw 1 (by omega), hw 2 (by omega), leanPcsShakeVal_in k levels (by omega),
      leanPcsShakeVal_in k levels (by omega), leanPcsShakeVal_in k levels (by omega)]
  · refine List.map_congr_left fun r hr ↦ ?_
    have hr := List.mem_range.mp hr
    have s0 : leanPcsShakeVal k levels (3 + 6 * r) = shC k r := leanPcsShakeVal_sib k (j := 0) hr (by omega)
    rw [hw (3 + 6 * r) (by omega), hw (3 + 6 * r + 1) (by omega), hw (3 + 6 * r + 2) (by omega),
      s0, leanPcsShakeVal_sib k hr (by omega), leanPcsShakeVal_sib k hr (by omega)]
  · refine List.map_congr_left fun r hr ↦ ?_
    have hr := List.mem_range.mp hr
    have n0 : leanPcsShakeVal k levels (3 + 6 * r + 3) = shO k r :=
      leanPcsShakeVal_node k (j := 0) hr (by omega)
    have n1 : leanPcsShakeVal k levels (3 + 6 * r + 4) = shO k r + 1 :=
      leanPcsShakeVal_node k (j := 1) hr (by omega)
    have n2 : leanPcsShakeVal k levels (3 + 6 * r + 5) = shO k r + 2 :=
      leanPcsShakeVal_node k (j := 2) hr (by omega)
    rw [hw (3 + 6 * r + 3) (by omega), hw (3 + 6 * r + 4) (by omega), hw (3 + 6 * r + 5) (by omega),
      n0, n1, n2]

/-! ## A walked path at `lean_pcs_path`'s frame -/

/-- The witness's path through its frames' data. -/
theorem pathWitness_data (c w : ℕ) (rd : Reader) (V : FrameMap) (σ : Val) (q : ℕ)
    (row : List K) :
    pathWitness c w rd V σ q row =
      { leafIndex := q
        leaf := row
        tie := Tie.ofCode c
        owner := if 3 ≤ c then idxLog (σ (.n (ppOwner (c - 3)))) else 0
        siblings := ((pathFrames V σ c w).map frameData).flatMap fun f ↦ f.2.1
        nodes := (match (pathFrames V σ c w).map frameData with
            | [] => pathLeafNode σ c w
            | f :: _ => f.1) :: ((pathFrames V σ c w).map frameData).flatMap fun f ↦ f.2.2 } := by
  unfold pathWitness
  dsimp only
  rcases pathFrames V σ c w with _ | ⟨f, fs⟩
  · rfl
  · simp only [List.map_cons, List.flatMap_cons, List.flatMap_map, frameData]

/-- The windows a tie walks whole. -/
def pathWindows (c w : ℕ) : ℕ := if c < 2 then w else if c = 2 then 0 else ppI w (c - 3)

/-- The value the tie's walk starts from. -/
def pathK0 (c : ℕ) : ℕ := if c < 2 then ppReachK c else ppMergeK (c - 3)

theorem leanPcsPathVal_win (c w : ℕ) {v j : ℕ} (hv : v < pathWindows c w) (hv4 : v < 4)
    (hj : j < 3) :
    leanPcsPathVal c w (2 + 3 * v + j) =
      if j = 0 then pwAt (pathK0 c) v
      else if j = 1 then (pwUp ppLeaf (pathK0 c) v).idx else pwRun (pathK0 c) v := by
  have e1 : (2 + 3 * v + j - 2) / 3 = v := by omega
  have e2 : (2 + 3 * v + j - 2) % 3 = j := by omega
  unfold leanPcsPathVal
  rw [ite_eq_right (by omega), ite_eq_left (by omega), e1, e2]
  unfold pathWindows at hv
  unfold pathK0
  rw [ite_eq_left hv]

theorem pwUp_n (k0 v : ℕ) : pwUp ppLeaf k0 v = .n (pwUp ppLeaf k0 v).idx := by
  unfold pwUp; split <;> rfl

section Path

variable (d : Dict) (hls : Lanes512 d) (L : MemoryImage κ) {c w : ℕ} {σ : Val} {pw : Array E}
include hls

/-- **The walked windows off the sites are the witness's** (`walkFrames`). -/
theorem walkFramesR_eq (hpw : ∀ t < leanPcsPathReads, pw.getD t 0 = σ (.n (leanPcsPathVal c w t)))
    (hn4 : pathWindows c w ≤ 4) : ∀ n v, v + n ≤ pathWindows c w →
      walkFramesR cellTabs d L pw n v =
        ((List.range' v n).map fun v ↦
          (logGT (σ (.n (pwAt (pathK0 c) v))) (2 ^ qw), qw,
            framesR d L (shakeWindowNames.getD (logGT (σ (.n (pwAt (pathK0 c) v))) (2 ^ qw)) 0)
              [σ (pwUp ppLeaf (pathK0 c) v)] [σ (.n (pwRun (pathK0 c) v))])).map frameData
  | 0, _, _ => rfl
  | n + 1, v, h => by
    have hR : leanPcsPathReads = 20 := rfl
    have hq : (2 : ℕ) ^ qw = 64 := by decide
    have h0 := leanPcsPathVal_win c w (v := v) (j := 0) (by omega) (by omega) (by omega)
    have h1 := leanPcsPathVal_win c w (v := v) (j := 1) (by omega) (by omega) (by omega)
    have h2 := leanPcsPathVal_win c w (v := v) (j := 2) (by omega) (by omega) (by omega)
    rw [ite_eq_left rfl] at h0
    rw [ite_eq_right (by omega), ite_eq_left rfl] at h1
    rw [ite_eq_right (by omega), ite_eq_right (by omega)] at h2
    rw [walkFramesR, walkFramesR_eq hpw hn4 n (v + 1) (by omega), List.range'_succ, List.map_cons,
      List.map_cons]
    rw [show 2 + 3 * v = 2 + 3 * v + 0 from rfl, hpw (2 + 3 * v + 0) (by rw [hR]; omega),
      hpw (2 + 3 * v + 0 + 1) (by rw [hR]; omega), hpw (2 + 3 * v + 0 + 2) (by rw [hR]; omega),
      show 2 + 3 * v + 0 + 1 = 2 + 3 * v + 1 from rfl,
      show 2 + 3 * v + 0 + 2 = 2 + 3 * v + 2 from rfl, h0, h1, h2, ← pwUp_n,
      hls.lanes256.logGTR_eq (b := 2 ^ qw) (by rw [hq]; omega)]
    have hk := logGTWith_lt gLanes (σ (.n (pwAt (pathK0 c) v))) (b := 2 ^ qw) (by rw [hq]; omega)
    rw [logGTWith_gLanes] at hk ⊢
    generalize logGT (σ (.n (pwAt (pathK0 c) v))) (2 ^ qw) = k at hk ⊢
    rw [hq] at hk
    have hcan := canon_of_all witness_lists_canon.2.1 (i := k) hk
    refine congrArg (· :: _) ?_
    exact shakeDataR_eq d L (framesR_cells d L hcan _ _)
      (fun t ht ↦ leanPcsWindowWords_at hk ht) (le_refl _)

omit hls in
theorem leanPcsPathVal_14 (hc3 : 3 ≤ c) (hb : ppB (c - 3) ≠ 0) :
    leanPcsPathVal c w 14 = ppPartV (ppB (c - 3)) (ppMergeX (c - 3) w) := by
  unfold leanPcsPathVal
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
    ite_eq_left ⟨hc3, hb⟩, ite_eq_left rfl]

omit hls in
theorem leanPcsPathVal_15 (hc3 : 3 ≤ c) (hb : ppB (c - 3) ≠ 0) :
    leanPcsPathVal c w 15 = if ppI w (c - 3) = 0 then ppLeaf.idx
      else ppPartV (ppB (c - 3)) (ppMergeX (c - 3) w) + 6 := by
  unfold leanPcsPathVal
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
    ite_eq_left ⟨hc3, hb⟩, ite_eq_right (by omega), ite_eq_left rfl]

omit hls in
theorem leanPcsPathVal_16 (hc3 : 3 ≤ c) (hb : ppB (c - 3) ≠ 0) :
    leanPcsPathVal c w 16 = ppRunV (ppI w (c - 3)) (ppB (c - 3)) (ppMergeX (c - 3) w) := by
  unfold leanPcsPathVal
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
    ite_eq_left ⟨hc3, hb⟩, ite_eq_right (by omega), ite_eq_right (by omega)]

omit hls in
theorem leanPcsPathVal_owner (hc3 : 3 ≤ c) : leanPcsPathVal c w 1 = ppOwner (c - 3) := by
  unfold leanPcsPathVal
  rw [ite_eq_left rfl, ite_eq_left hc3]

omit hls in
theorem leanPcsPathVal_leaf {j : ℕ} (hj : j < 3) (hc2 : 2 ≤ c) :
    leanPcsPathVal c w (17 + j) =
      if c = 2 then ppSameA w + 3 + 2 * j else ppMergeY (c - 3) w + 1 + j := by
  unfold leanPcsPathVal
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left (by omega), Nat.add_sub_cancel_left]
  by_cases h2 : c = 2
  · rw [ite_eq_left h2, ite_eq_left h2]
  · rw [ite_eq_right h2, ite_eq_right h2, ite_eq_left (by omega)]

/-- **The part's frame off the sites is the witness's** (`partFrame`). -/
theorem partFrameR_eq (hpw : ∀ t < leanPcsPathReads, pw.getD t 0 = σ (.n (leanPcsPathVal c w t)))
    (hc3 : 3 ≤ c) :
    partFrameR cellTabs d L pw (c - 3) = (partFrame (framesR d L) σ (c - 3) w).map frameData := by
  have hR : leanPcsPathReads = 20 := rfl
  unfold partFrameR partFrame
  by_cases hb : ppB (c - 3) = 0
  · rw [ite_eq_left hb, ite_eq_left hb]; rfl
  · rw [ite_eq_right hb, ite_eq_right hb]
    dsimp only
    rw [hpw 14 (by rw [hR]; omega), hpw 15 (by rw [hR]; omega), hpw 16 (by rw [hR]; omega),
      leanPcsPathVal_14 hc3 hb, leanPcsPathVal_15 hc3 hb, leanPcsPathVal_16 hc3 hb,
      hls.lanes256.logGTR_eq (b := leanPcsPartArms) (by decide)]
    have ha := logGTWith_lt gLanes (σ (.n (ppPartV (ppB (c - 3)) (ppMergeX (c - 3) w))))
      (b := leanPcsPartArms) (by decide)
    rw [logGTWith_gLanes] at ha ⊢
    generalize logGT (σ (.n (ppPartV (ppB (c - 3)) (ppMergeX (c - 3) w)))) leanPcsPartArms = a at ha ⊢
    have harg : σ (.n (if ppI w (c - 3) = 0 then ppLeaf.idx
        else ppPartV (ppB (c - 3)) (ppMergeX (c - 3) w) + 6)) =
        if ppI w (c - 3) = 0 then σ ppLeaf
          else σ (.n (ppPartV (ppB (c - 3)) (ppMergeX (c - 3) w) + 6)) := by
      split <;> rfl
    rw [harg, List.map_cons, List.map_nil]
    refine congrArg (fun x ↦ [x]) ?_
    exact shakeDataR_eq d L
      (framesR_cells d L (canon_of_all witness_lists_canon.2.2.1 (i := a) ha) _ _)
      (fun t ht ↦ leanPcsPartWords_at ha ht) (partLevels_le a)

/-- **A walked path off the sites is the witness's** (`pathWitness`), `lean_pcs_path`'s frame read at
its specialization's cells. -/
theorem pathWitnessR_eq {dl₀ : K → Option ℕ} (hdl : DiscreteLogSpec (dlR d dl₀)) (hw1 : 1 ≤ w)
    (hw4 : w ≤ 4) (hc : c < 3 + 6 * w) (args rets : List E) (q : ℕ) (row : List K) :
    pathWitnessR cellTabs d L c w (frR d (leanPcsPathName c w) args rets) q row =
      pathWitness c w (rdR d L) (framesR d L) (framesR d L (leanPcsPathName c w) args rets) q
        row := by
  have hR : leanPcsPathReads = 20 := rfl
  generalize hσ' : framesR d L (leanPcsPathName c w) args rets = σ
  have hσ : ∀ v, σ (.n v) =
      fwR d L (frR d (leanPcsPathName c w) args rets) (cellOf (leanPcsPathName c w) v) := fun v ↦ by
    rw [← hσ', framesR_cells d L (canon_leanPcsPathName hw1 hw4 hc)]
  have hpw : ∀ t < leanPcsPathReads,
      (siteWords d L (frR d (leanPcsPathName c w) args rets) cellTabs.leanPcsPathWords
        (ppPlace c w * leanPcsPathReads) leanPcsPathReads).getD t 0 = σ (.n (leanPcsPathVal c w t)) :=
    fun t ht ↦ siteWords_getD d L hσ (fun t ht ↦ leanPcsPathWords_at hw1 hw4 hc ht) ht
  rw [pathWitness_data]
  unfold pathWitnessR
  dsimp only
  generalize siteWords d L (frR d (leanPcsPathName c w) args rets) cellTabs.leanPcsPathWords
    (ppPlace c w * leanPcsPathReads) leanPcsPathReads = pw at hpw ⊢
  have hI : ppI w (c - 3) ≤ 4 := by
    unfold ppI
    exact (Nat.sub_le _ _).trans ((Nat.sub_le _ _).trans hw4)
  -- the frames
  have hfs : (if c < 2 then walkFramesR cellTabs d L pw w 0 else if c = 2 then []
      else walkFramesR cellTabs d L pw (ppI w (c - 3)) 0 ++ partFrameR cellTabs d L pw (c - 3)) =
      (pathFrames (framesR d L) σ c w).map frameData := by
    unfold pathFrames
    by_cases h2 : c < 2
    · have hn : pathWindows c w = w := ite_eq_left h2
      have hk : pathK0 c = ppReachK c := ite_eq_left h2
      rw [ite_eq_left h2, ite_eq_left h2,
        walkFramesR_eq d hls L hpw (by rw [hn]; exact hw4) w 0 (by rw [hn]; omega), hk, walkFrames,
        List.range_eq_range']
    · rw [ite_eq_right h2, ite_eq_right h2]
      by_cases h3 : c = 2
      · rw [ite_eq_left h3, ite_eq_left h3]; rfl
      · have hn : pathWindows c w = ppI w (c - 3) := by
          unfold pathWindows; rw [ite_eq_right h2, ite_eq_right h3]
        have hk : pathK0 c = ppMergeK (c - 3) := ite_eq_right h2
        rw [ite_eq_right h3, ite_eq_right h3, List.map_append,
          walkFramesR_eq d hls L hpw (by rw [hn]; exact hI) (ppI w (c - 3)) 0 (by rw [hn]; omega),
          hk, partFrameR_eq d hls L hpw (by omega), walkFrames, List.range_eq_range']
  -- the owner
  have ho : (if 3 ≤ c then idxLogR d (pw.getD 1 0) else 0) =
      if 3 ≤ c then idxLog (σ (.n (ppOwner (c - 3)))) else 0 := by
    by_cases h3 : 3 ≤ c
    · rw [ite_eq_left h3, ite_eq_left h3, hpw 1 (by rw [hR]; omega), leanPcsPathVal_owner h3,
        idxLogR_idxLog hls hdl]
    · rw [ite_eq_right h3, ite_eq_right h3]
  -- the leaf's node, where no frame is read
  have hleaf : 2 ≤ c → nodeOfCells (pw.getD 17 0) (pw.getD 18 0) (pw.getD 19 0) =
      pathLeafNode σ c w := fun h2 ↦ by
    have l0 := leanPcsPathVal_leaf (c := c) (w := w) (j := 0) (by omega) h2
    have l1 := leanPcsPathVal_leaf (c := c) (w := w) (j := 1) (by omega) h2
    have l2 := leanPcsPathVal_leaf (c := c) (w := w) (j := 2) (by omega) h2
    rw [hpw 17 (by rw [hR]; omega), hpw 18 (by rw [hR]; omega), hpw 19 (by rw [hR]; omega), l0,
      l1, l2]
    unfold pathLeafNode
    by_cases h : c = 2
    · simp only [ite_eq_left h]
    · simp only [ite_eq_right h]
  have hne : c < 2 → (pathFrames (framesR d L) σ c w).map frameData ≠ [] := fun h2 ↦ by
    unfold pathFrames walkFrames
    rw [ite_eq_left h2]
    obtain ⟨w', rfl⟩ : ∃ w', w = w' + 1 := ⟨w - 1, by omega⟩
    simp [List.range_succ_eq_map]
  rw [hfs, ho]
  generalize (pathFrames (framesR d L) σ c w).map frameData = X at hne ⊢
  rcases X with _ | ⟨f, fs⟩
  · rw [hleaf (by by_contra h; exact hne (by omega) rfl)]
  · rfl

end Path

/-! ## A level's walked paths -/

section Level

variable (d : Dict) (hls : Lanes512 d) (L : MemoryImage κ) {dl₀ : K → Option ℕ}
  (hdl : DiscreteLogSpec (dlR d dl₀))

/-- **A row off the sites is the witness's** (`leafRow`). -/
theorem leafRowR_eq (i : ℕ) (args rets : List E) :
    leafRowR cellTabs d L i (frR d (leafFn i) args rets) =
      leafRow i (framesR d L (leafFn i) args rets) := by
  have hσ := fun v ↦ framesR_cells d L (canon_leafFn i) args rets v
  unfold leafRowR leafRow leafRowCells
  by_cases hi : i = 0
  · subst hi
    rw [ite_eq_left rfl, ite_eq_left rfl, siteRun, fwList_map, rowOfWords, List.flatMap_map]
    refine congrArg List.flatten (List.map_congr_left fun t ht ↦ ?_)
    have ht := List.mem_range.mp ht
    rw [Nat.zero_add, leanPcsLeaf0Row_at ht, ← hσ]
  · have e : leafFn i = leafFn 1 := by
      unfold leafFn; rw [ite_eq_right hi, ite_eq_right (by omega)]
    have ev : leafRowVal i = leafRowVal 1 := by
      unfold leafRowVal; rw [ite_eq_right hi, ite_eq_right (by omega)]
    rw [ite_eq_right hi, ite_eq_right hi, siteRun, fwList_map, rowOfWords, List.flatMap_map]
    refine congrArg List.flatten (List.map_congr_left fun t ht ↦ ?_)
    have ht := List.mem_range.mp ht
    rw [Nat.zero_add, leanPcsLeaf1Row_at ht, ← e, ← ev, ← hσ]

theorem lvKind_lt (i : ℕ) : lvKind i < 2 := by unfold lvKind; split <;> omega

/-- `lean_pcs_tree`'s words depend on the level's kind alone. -/
theorem leanPcsTreeVals_lvKind (i : ℕ) : leanPcsTreeVals (lvKind i) = leanPcsTreeVals i := by
  unfold leanPcsTreeVals treeCapVal treeLeavesVal treeReachedVal treeTabVal lvKind
  split <;> simp_all

include hls hdl in
/-- **The `j`-th walked path off the sites is the witness's** (`walkedAt`). -/
theorem walkedAtR_eq (i : ℕ) {w : ℕ} (hw1 : 1 ≤ w) (hw4 : w ≤ 4)
    (links eqw tabs leaves reached : E) (la : List E) (j : ℕ) :
    walkedAtR cellTabs d L i w links eqw tabs leaves reached la j =
      walkedAt (rdR d L) (framesR d L) i w links eqw tabs leaves reached la j := by
  generalize hσ' : framesR d L (queriesLoopFn i w) (gen ^ j :: la) [] = σ
  have hσ : ∀ v, σ (.n v) = fwR d L (frR d (queriesLoopFn i w) (gen ^ j :: la) [])
      (cellOf (queriesLoopFn i w) v) := fun v ↦ by
    rw [← hσ', framesR_cells d L (canon_queriesFn i hw1 hw4).2]
  have hfn : queriesLoopFn (lvKind i) w = queriesLoopFn i w := by
    unfold queriesLoopFn lvKind; split <;> simp
  have hlw : ∀ t < 3,
      (siteWords d L (frR d (queriesLoopFn i w) (gen ^ j :: la) []) cellTabs.leanPcsLoopWords
        ((lvKind i * 4 + (w - 1)) * 3) 3).getD t 0 = σ (.n (leanPcsLoopVals.getD t 0)) :=
    fun t ht ↦ siteWords_getD d L hσ
      (fun t ht ↦ by rw [leanPcsLoopWords_at (lvKind_lt i) hw1 hw4 ht, hfn]) ht
  have hT : leanPcsTies w ≤ 256 := by show 3 + 6 * w ≤ 256; omega
  unfold walkedAtR walkedAtP walkedAt
  dsimp only
  rw [hσ', hlw 0 (by omega), hlw 1 (by omega), hlw 2 (by omega), hls.lanes256.logGTR_eq hT]
  have htie := logGTWith_lt gLanes (σ (.n (leanPcsLoopVals.getD 2 0))) (b := leanPcsTies w)
    (by show 0 < 3 + 6 * w; omega)
  rw [logGTWith_gLanes] at htie ⊢
  simp only [leanPcsLoopVals, List.getD_cons_zero, List.getD_cons_succ] at htie ⊢
  generalize logGT (σ (.n (valf% «lean_pcs_queries» «_loop0» "slot[1]"))) (leanPcsTies w) = tie at htie ⊢
  rw [pathWitnessR_eq d hls L hdl hw1 hw4 (show tie < 3 + 6 * w from htie), leafRowR_eq]
  rfl

/-- The walked paths by products are the walked paths, at the powers of path `j`. -/
theorem walkedsP_eq (T : CellTabs) (i w : ℕ) (links eqw tabs leaves reached : E) (la : List E) :
    ∀ n j, walkedsP T d L i w links eqw tabs leaves reached la (gen ^ leanPcsRec) n (gen ^ j)
        (links * gen ^ (leanPcsRec * j)) =
      (List.range' j n).map (walkedAtR T d L i w links eqw tabs leaves reached la)
  | 0, _ => rfl
  | n + 1, j => by
    have h1 : links * gen ^ (leanPcsRec * j) * gen ^ leanPcsRec = links * gen ^ (leanPcsRec * (j + 1)) := by
      rw [Nat.mul_succ, pow_add, mul_assoc]
    have h2 : gen ^ j * gen = gen ^ (j + 1) := (pow_succ gen j).symm
    show walkedAtP T d L i w links eqw tabs leaves reached la (gen ^ j)
        (links * gen ^ (leanPcsRec * j)) (links * gen ^ (leanPcsRec * j) * gen ^ leanPcsRec) ::
      walkedsP T d L i w links eqw tabs leaves reached la (gen ^ leanPcsRec) n (gen ^ j * gen)
        (links * gen ^ (leanPcsRec * j) * gen ^ leanPcsRec) = _
    rw [h1, h2, walkedsP_eq T i w links eqw tabs leaves reached la n (j + 1), List.range'_succ,
      List.map_cons]
    rfl

include hls hdl in
theorem walkedsR_eq (i : ℕ) {w : ℕ} (hw1 : 1 ≤ w) (hw4 : w ≤ 4)
    (links eqw tabs leaves reached : E) (la : List E) : ∀ n j,
    walkedsR cellTabs d L i w links eqw tabs leaves reached la n j =
      (List.range' j n).map
        (walkedAt (rdR d L) (framesR d L) i w links eqw tabs leaves reached la) := by
  intro n j
  unfold walkedsR
  dsimp only
  rw [walkedsP_eq]
  exact List.map_congr_left fun j _ ↦ walkedAtR_eq d hls L hdl i hw1 hw4 _ _ _ _ _ _ j

include hls hdl in
/-- **The walked paths off the sites are the witness's** (`leanPcsWalkOf`), `lean_pcs_tree`'s words read
at its specialization's cells. -/
theorem leanPcsWalkR_eq {n i : ℕ} (hw1 : 1 ≤ levelWindows n i) (hw4 : levelWindows n i ≤ 4)
    (args rets : List E) (queries tabs : E) :
    leanPcsWalkR cellTabs d L n i
        (siteWords d L (frR d (treeFn i) args rets) cellTabs.leanPcsTreeWords (lvKind i * 4) 4)
        queries tabs =
      leanPcsWalkOf (rdR d L) (framesR d L) n i (framesR d L (treeFn i) args rets) queries tabs := by
  generalize hσ' : framesR d L (treeFn i) args rets = σt
  have hσ : ∀ v, σt (.n v) = fwR d L (frR d (treeFn i) args rets) (cellOf (treeFn i) v) :=
    fun v ↦ by rw [← hσ', framesR_cells d L (canon_treeFn i)]
  have hfn : treeFn (lvKind i) = treeFn i := by unfold treeFn lvKind; split <;> simp
  have htw : ∀ t < 4,
      (siteWords d L (frR d (treeFn i) args rets) cellTabs.leanPcsTreeWords (lvKind i * 4) 4).getD t
        0 = σt (.n ((leanPcsTreeVals i).getD t 0)) :=
    fun t ht ↦ siteWords_getD d L hσ
      (fun t ht ↦ by rw [leanPcsTreeWords_at (lvKind_lt i) ht, hfn, leanPcsTreeVals_lvKind]) ht
  unfold leanPcsWalkR leanPcsWalkOf treeEqw
  dsimp only
  rw [htw 1 (by omega), htw 2 (by omega), htw 3 (by omega)]
  simp only [leanPcsTreeVals, List.getD_cons_zero, List.getD_cons_succ]
  generalize σt (.n (treeLeavesVal i)) = leaves
  generalize σt (.n (treeReachedVal i)) = reached
  generalize (if i = 0 then σt (.n (treeTabVal i))
    else σt (.n (treeTabVal i)) * gen ^ (2 ^ levelFolds i - 2)) = eqw
  generalize hσq' : framesR d L (queriesFn i (levelWindows n i))
    [leaves, reached, eqw, queries, tabs, gen ^ levelQueries n i] [0] = σq
  have hσq : ∀ v, σq (.n v) = fwR d L (frR d (queriesFn i (levelWindows n i))
      [leaves, reached, eqw, queries, tabs, gen ^ levelQueries n i] [0])
      (cellOf (queriesFn i (levelWindows n i)) v) := fun v ↦ by
    rw [← hσq', framesR_cells d L (canon_queriesFn i hw1 hw4).1]
  have hqn : queriesFn (lvKind i) (levelWindows n i) = queriesFn i (levelWindows n i) := by
    unfold queriesFn lvKind; split <;> simp
  have hqw : ∀ t < 2,
      (siteWords d L (frR d (queriesFn i (levelWindows n i))
        [leaves, reached, eqw, queries, tabs, gen ^ levelQueries n i] [0])
        cellTabs.leanPcsQueriesWords ((lvKind i * 4 + (levelWindows n i - 1)) * 2) 2).getD t 0 =
        σq (.n (leanPcsQueriesVals.getD t 0)) :=
    fun t ht ↦ siteWords_getD d L hσq
      (fun t ht ↦ by rw [leanPcsQueriesWords_at (lvKind_lt i) hw1 hw4 ht, hqn]) ht
  rw [hqw 0 (by omega), hqw 1 (by omega), walkedsR_eq d hls L hdl i hw1 hw4,
    ← List.range_eq_range']
  rfl

/-! ## The cap's siblings and the rebuilt openings -/

/-- A node off its cells from `p·g^off` on is `nodeAtOff`. -/
theorem nodeAtR_eq (p : E) (off : ℕ) :
    nodeAtR d L (p.limb 0 * addressOfIndex off) = nodeAtOff (rdR d L) p off := by
  have e1 : p.limb 0 * addressOfIndex off * Parameters.g = p.limb 0 * addressOfIndex (off + 1) :=
    (mul_assoc _ _ _).trans (congrArg (p.limb 0 * ·) (pow_succ Parameters.g off).symm)
  have e2 : p.limb 0 * addressOfIndex (off + 1) * Parameters.g =
      p.limb 0 * addressOfIndex (off + 2) :=
    (mul_assoc _ _ _).trans (congrArg (p.limb 0 * ·) (pow_succ Parameters.g (off + 1)).symm)
  unfold nodeAtR nodeAtOff
  rw [memRead_rdR d L, memRead_rdR d L, memRead_rdR d L, e1, e2]

/-- **`capDownR` on its two powers**: the cap's siblings of levels `pd + m - 1` down to `pd`, from
the leaves up, before `acc`. -/
theorem capDownR_eq (cap : E) (pd cd q : ℕ) : ∀ (m : ℕ) (acc : List Digest320), m ≤ cd →
    capDownR d L cap pd q m (addressOfIndex (3 * (q / 2 ^ (pd + m))))
        (addressOfIndex (3 * 2 ^ (cd + 1 - m))) acc =
      ((List.range m).map fun m ↦
        capLevel (capNode (rdR d L) cap) pd cd (pd + m) (besideAt (q / 2 ^ (pd + m)))) ++ acc
  | 0, _, _ => rfl
  | m + 1, acc, hm => by
    have hy : q / 2 ^ (pd + (m + 1)) = q / 2 ^ (pd + m) / 2 := by
      rw [show pd + (m + 1) = pd + m + 1 by omega, Nat.pow_succ, Nat.div_div_eq_div_mul]
    have hb : addressOfIndex (3 * 2 ^ (cd + 1 - (m + 1))) *
        addressOfIndex (3 * 2 ^ (cd + 1 - (m + 1))) = addressOfIndex (3 * 2 ^ (cd + 1 - m)) := by
      rw [Core.Memory.gpow_add', show cd + 1 - m = cd + 1 - (m + 1) + 1 by omega, Nat.pow_succ]
      exact congrArg addressOfIndex (by omega)
    have hn : ∀ x : K, x = addressOfIndex (3 * besideAt (q / 2 ^ (pd + m))) →
        nodeAtR d L (cap.limb 0 * addressOfIndex (3 * 2 ^ (cd + 1 - (m + 1))) * x) =
          capLevel (capNode (rdR d L) cap) pd cd (pd + m) (besideAt (q / 2 ^ (pd + m))) := by
      rintro x rfl
      rw [mul_assoc, Core.Memory.gpow_add', nodeAtR_eq]
      show _ = nodeAtOff (rdR d L) cap
        (3 * (2 ^ (pd + cd - (pd + m)) + besideAt (q / 2 ^ (pd + m))))
      rw [show pd + cd - (pd + m) = cd + 1 - (m + 1) by omega, Nat.mul_add]
    have ih := capDownR_eq cap pd cd q m
    simp only [capDownR]
    rw [hy, hb, List.range_succ, List.map_append, List.map_singleton, List.append_assoc,
      List.singleton_append]
    generalize q / 2 ^ (pd + m) = y at *
    have hs : addressOfIndex (3 * (y / 2)) * addressOfIndex (3 * (y / 2)) =
        addressOfIndex (6 * (y / 2)) :=
      (Core.Memory.gpow_add' _ _).trans (congrArg addressOfIndex (by omega))
    rw [hs]
    by_cases h0 : y % 2 = 0
    · have e0 : addressOfIndex (3 * y) * addressOfIndex 3 = addressOfIndex (3 * besideAt y) :=
        (Core.Memory.gpow_add' _ _).trans
          (congrArg addressOfIndex (by unfold besideAt; split <;> omega))
      rw [ite_eq_left h0, show 6 * (y / 2) = 3 * y by omega, ih _ (by omega), hn _ e0]
    · have e1 : addressOfIndex (6 * (y / 2)) = addressOfIndex (3 * besideAt y) :=
        congrArg addressOfIndex (by unfold besideAt; split <;> omega)
      rw [ite_eq_right h0, Core.Memory.gpow_add', show 6 * (y / 2) + 3 = 3 * y by omega,
        ih _ (by omega), hn _ e1]

/-- The cap's siblings off the memory are `capPath`'s on the cap in memory. -/
theorem capPathR_capPath (cap : E) (pd cd q : ℕ) :
    capPathR d L cap pd cd q =
      capPath (capLevel (capNode (rdR d L) cap) pd cd) pd (pd + cd) q := by
  have h3 : ∀ a : ℕ, addressOfIndex a * addressOfIndex a * addressOfIndex a =
      addressOfIndex (3 * a) := fun a ↦ by
    rw [Core.Memory.gpow_add', Core.Memory.gpow_add']
    exact congrArg addressOfIndex (by omega)
  have h6 : addressOfIndex 6 = addressOfIndex (3 * 2 ^ (cd + 1 - cd)) :=
    congrArg addressOfIndex (by simp)
  simp only [capPathR]
  rw [h3, h6, capDownR_eq d L cap pd cd q cd [] le_rfl, List.append_nil, capPath,
    Nat.add_sub_cancel_left]

theorem withCapR_fst (cap : E) (pd cd : ℕ) : ∀ ws : List Walked,
    (withCapR d L cap pd cd ws).map (fun p ↦ p.1) = ws
  | [] => rfl
  | w :: ws => by rw [withCapR, List.map_cons, withCapR_fst cap pd cd ws]

theorem withCapR_snd (cap : E) (pd cd : ℕ) : ∀ ws : List Walked,
    ∀ p ∈ withCapR d L cap pd cd ws, p.1.tie.code < 2 →
      p.2 = capPath (capLevel (capNode (rdR d L) cap) pd cd) pd (pd + cd) p.1.leafIndex
  | [], p, hp, _ => by simp [withCapR] at hp
  | w :: ws, p, hp, h => by
    rw [withCapR, List.mem_cons] at hp
    rcases hp with rfl | hp
    · rw [ite_eq_left h, capPathR_capPath]
    · exact withCapR_snd cap pd cd ws p hp h

end Level

/-- `fullStepP` at the cap's siblings is `fullStep`. -/
theorem fullStepP_eq (cap : ℕ → ℕ → Digest320) (depth height : ℕ) (ws : List Walked)
    (acc : List LeanPcs.Opening) (w : Walked) (cp : List Digest320)
    (h : w.tie.code < 2 → cp = capPath cap depth height w.leafIndex) :
    fullStepP depth ws acc w cp w.tie = fullStep cap depth height ws acc w := by
  unfold fullStep
  rcases ht : w.tie with _ | _ | _ | t
  · rw [ht] at h
    rw [h (by decide)]
    rfl
  · rw [ht] at h
    rw [h (by decide)]
    rfl
  · rfl
  · rfl

/-- **The fold over the walked paths with their caps' siblings is `fullOpenings`.** -/
theorem fullFromP_eq (cap : ℕ → ℕ → Digest320) (depth height : ℕ) (ws : List Walked)
    (cps : List (Walked × List Digest320)) (h1 : cps.map (fun p ↦ p.1) = ws)
    (h2 : ∀ p ∈ cps, p.1.tie.code < 2 → p.2 = capPath cap depth height p.1.leafIndex) :
    fullFromP depth ws cps [] = fullOpenings cap depth height ws := by
  have hlen : cps.length = ws.length := by rw [← h1, List.length_map]
  have key : ∀ m n, n + m = ws.length →
      fullFromP depth ws (cps.drop n) (fullUpTo cap depth height ws n) =
        fullUpTo cap depth height ws ws.length := by
    intro m
    induction m with
    | zero =>
      intro n hn
      rw [List.drop_eq_nil_of_le (by omega), fullFromP, show n = ws.length by omega]
    | succ m ih =>
      intro n hn
      have hlt : n < cps.length := by omega
      have hw : ws.getD n default = cps[n].1 := by
        rw [List.getD_eq_getElem?_getD, ← h1, List.getElem?_map, List.getElem?_eq_getElem hlt]
        rfl
      have e : fullUpTo cap depth height ws (n + 1) = fullUpTo cap depth height ws n ++
          [fullStepP depth ws (fullUpTo cap depth height ws n) cps[n].1 cps[n].2 cps[n].1.tie] := by
        show fullUpTo cap depth height ws n ++
          [fullStep cap depth height ws (fullUpTo cap depth height ws n) (ws.getD n default)] = _
        rw [hw, fullStepP_eq cap depth height ws _ cps[n].1 cps[n].2 (h2 _ (List.getElem_mem hlt))]
      rw [List.drop_eq_getElem_cons hlt, fullFromP, ← e]
      exact ih (n + 1) (by omega)
  exact key ws.length 0 (by omega)

/-! ## A level's phase -/

section Phase

variable (d : Dict) (hls : Lanes512 d) (L : MemoryImage κ) {dl₀ : K → Option ℕ}
  (hdl : DiscreteLogSpec (dlR d dl₀))

include hls hdl in
theorem queryMarksR_eq (full : List LeanPcs.Opening) (queries : E) : ∀ n q,
    queryMarksR d L full.toArray queries n q = (List.range' q n).map fun q ↦
      full.getD (idxLog (memRead (rdR d L) queries (qMark + q))) default
  | 0, _ => rfl
  | n + 1, q => by
    rw [queryMarksR, queryMarksR_eq full queries n (q + 1), List.range'_succ, List.map_cons,
      List.getD_toArray, idxLogR_idxLog hls hdl]
    rfl

include hls hdl in
/-- **A level's phase off the sites is the witness's** (`leanPcsPhaseOf`). -/
theorem leanPcsPhaseR_eq {n i : ℕ} (hw1 : 1 ≤ levelWindows n i) (hw4 : levelWindows n i ≤ 4)
    (args rets : List E) (queries tabs : E) :
    leanPcsPhaseR cellTabs d L n i (frR d (treeFn i) args rets) queries tabs =
      leanPcsPhaseOf (rdR d L) (framesR d L) n i (framesR d L (treeFn i) args rets) queries tabs := by
  have hσ : ∀ v, framesR d L (treeFn i) args rets (.n v) =
      fwR d L (frR d (treeFn i) args rets) (cellOf (treeFn i) v) :=
    fun v ↦ framesR_cells d L (canon_treeFn i) args rets v
  have hfn : treeFn (lvKind i) = treeFn i := by unfold treeFn lvKind; split <;> simp
  have hcap : (siteWords d L (frR d (treeFn i) args rets) cellTabs.leanPcsTreeWords (lvKind i * 4)
      4).getD 0 0 = framesR d L (treeFn i) args rets (.n (treeCapVal i)) :=
    siteWords_getD d L hσ (vals := fun t ↦ (leanPcsTreeVals i).getD t 0)
      (fun t ht ↦ by rw [leanPcsTreeWords_at (lvKind_lt i) ht, hfn, leanPcsTreeVals_lvKind])
      (t := 0) (by omega)
  unfold leanPcsPhaseR leanPcsPhaseOf
  dsimp only
  rw [leanPcsWalkR_eq d hls L hdl hw1 hw4, hcap, queryMarksR_eq d hls L hdl,
    fullFromP_eq (capLevel (capNode (rdR d L)
      (framesR d L (treeFn i) args rets (.n (treeCapVal i))))
      (qw * levelWindows n i) (levelCapDepth n i)) (qw * levelWindows n i)
      (qw * levelWindows n i + levelCapDepth n i) _ _ (withCapR_fst d L _ _ _ _)
      (withCapR_snd d L _ _ _ _), ← List.range_eq_range']

/-- `lean_pcs_open`'s words the levels read: its chain, shape, point and stream, and
`lean_pcs_final`'s returns. -/
def OpenWords (ow : Array E) (σo : Val) : Prop :=
  ow.getD 0 0 = σo (.n (val% «lean_pcs_open» "chain")) ∧
    ow.getD 1 0 = σo (.n (val% «lean_pcs_open» "shape")) ∧
    ow.getD 2 0 = σo (.n (val% «lean_pcs_open» "pt")) ∧
    ow.getD 3 0 = σo (.n (val% «lean_pcs_open» "stream")) ∧
    ow.getD 4 0 = σo (.n (val% «lean_pcs_open» "claim")) ∧
    ow.getD 5 0 = σo (.n (val% «lean_pcs_open» "yr_at_tail"))

/-- A run of `leanPcsWords`' reads of one function, at its cells. -/
theorem leanPcsWords_run {f k n : ℕ} (hk : k + n ≤ leanPcsWordsList.length)
    (hf : ∀ t < n, (leanPcsWordsList.getD (k + t) (0, 0)).1 = f) :
    ∀ t < n, siteAt cellTabs.leanPcsWords (k + t) = cellOf f (leanPcsWordsList.getD (k + t) (0, 0)).2 :=
  fun t ht ↦ by rw [leanPcsWords_at (by omega), hf t ht]

include hls hdl in
/-- **A level's phase of an opening proof off the sites is the witness's** (`leanPcsLevelOf`). -/
theorem leanPcsLevelR_eq {n : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) {σo : Val} {ow : Array E}
    (how : OpenWords ow σo) (tabs : E) {i : ℕ} (hi : i < levelCount n) :
    leanPcsLevelR cellTabs d L n ow tabs i = leanPcsLevelOf (rdR d L) (framesR d L) n σo tabs i := by
  obtain ⟨h0, h1, h2, -, h4, h5⟩ := how
  obtain ⟨hw1, hw4⟩ := levelWindows_range h16 h32 hi
  unfold leanPcsLevelR leanPcsLevelOf
  dsimp only
  rw [h0, h1, h2, h4, h5]
  generalize levelRecPtr (σo (.n (val% «lean_pcs_open» "chain"))) i = lv
  generalize levelShapePtr (σo (.n (val% «lean_pcs_open» "shape"))) i = ls
  generalize (if i = 0 then σo (.n (val% «lean_pcs_open» "pt"))
    else σo (.n (val% «lean_pcs_open» "pt")) * gen ^ (1 + leanPcsFold * i)) = pt
  by_cases hlast : i + 1 < levelCount n
  · rw [ite_eq_left hlast, ite_eq_left hlast]
    generalize hσ' : framesR d L (levelFn i) [lv, ls, pt, tabs] [] = σl
    have hσ : ∀ v, σl (.n v) = fwR d L (frR d (levelFn i) [lv, ls, pt, tabs] [])
        (cellOf (levelFn i) v) := fun v ↦ by
      rw [← hσ', framesR_cells d L (canon_levelFn i)]
    have hfn : levelFn (lvKind i) = levelFn i := by unfold levelFn lvKind; split <;> simp
    have hlw : ∀ t < 4,
        (siteWords d L (frR d (levelFn i) [lv, ls, pt, tabs] []) cellTabs.leanPcsLevelWords
          (lvKind i * 4) 4).getD t 0 = σl (.n (leanPcsLevelVals.getD t 0)) :=
      fun t ht ↦ siteWords_getD d L hσ
        (fun t ht ↦ by rw [leanPcsLevelWords_at (lvKind_lt i) ht, hfn]) ht
    rw [hlw 0 (by omega), hlw 1 (by omega), hlw 2 (by omega), hlw 3 (by omega)]
    simp only [leanPcsLevelVals, List.getD_cons_zero, List.getD_cons_succ]
    exact leanPcsPhaseR_eq d hls L hdl hw1 hw4 _ _ _ _
  · rw [ite_eq_right hlast, ite_eq_right hlast]
    generalize hσ' : framesR d L (fn_idx% «lean_pcs_final»)
      [lv, ls, pt, tabs, gen ^ (residualVars n - 1)]
      [σo (.n (val% «lean_pcs_open» "claim")), σo (.n (val% «lean_pcs_open» "yr_at_tail"))] = σl
    have hσ : ∀ v, σl (.n v) = fwR d L (frR d (fn_idx% «lean_pcs_final»)
        [lv, ls, pt, tabs, gen ^ (residualVars n - 1)]
        [σo (.n (val% «lean_pcs_open» "claim")), σo (.n (val% «lean_pcs_open» "yr_at_tail"))])
        (cellOf (fn_idx% «lean_pcs_final») v) := fun v ↦ by
      rw [← hσ', framesR_cells d L witness_lists_canon.2.2.2.2.2.2]
    have hrun := leanPcsWords_run (f := fn_idx% «lean_pcs_final») (k := 13) (n := 4) (by decide)
      (by decide)
    have hq : ∀ t < 4, (siteWords d L (frR d (fn_idx% «lean_pcs_final»)
        [lv, ls, pt, tabs, gen ^ (residualVars n - 1)]
        [σo (.n (val% «lean_pcs_open» "claim")), σo (.n (val% «lean_pcs_open» "yr_at_tail"))])
        cellTabs.leanPcsWords 13 4).getD t 0 = σl (.n (leanPcsWordsList.getD (13 + t) (0, 0)).2) :=
      fun t ht ↦ siteWords_getD d L hσ hrun ht
    rw [hq 0 (by omega), hq 1 (by omega), hq 2 (by omega), hq 3 (by omega)]
    exact leanPcsPhaseR_eq d hls L hdl hw1 hw4 _ _ _ _

include hls hdl in
theorem leanPcsLevelsR_eq {n : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) {σo : Val} {ow : Array E}
    (how : OpenWords ow σo) (tabs : E) : ∀ m i, i + m ≤ levelCount n →
    leanPcsLevelsR cellTabs d L n ow tabs m i =
      (List.range' i m).map (leanPcsLevelOf (rdR d L) (framesR d L) n σo tabs)
  | 0, _, _ => rfl
  | m + 1, i, h => by
    rw [leanPcsLevelsR, leanPcsLevelsR_eq h16 h32 how tabs m (i + 1) (by omega),
      leanPcsLevelR_eq d hls L hdl h16 h32 how tabs (show i < levelCount n by omega),
      List.range'_succ, List.map_cons]

/-! ## A claim, a statement -/

/-- A claim's bytes off the memory are those of the claim read (`claimAt`). -/
theorem claimBytesL_eq (n : ℕ) (point crec : E) :
    claimBytesL n (digestAtLanesR d L crec) (wordR d L (crec.limb 0 * addressOfIndex 5))
        (wordsFromR d L (point.limb 0) n) (wordR d L (crec.limb 0 * addressOfIndex 6)) =
      (claimAt (rdR d L) n point crec).encode := by
  have hp : (claimAt (rdR d L) n point crec).point = wordsFromR d L (point.limb 0) n := by
    rw [wordsFromR_eq, ← wordsAt_eq_wordsFrom]
    refine List.ext_getElem (by simp [claimAt, VerifySub.wordsAt]) fun j h1 h2 ↦ ?_
    simp [claimAt, VerifySub.wordsAt, memRead]
  rw [LeanPcs.Claim.encode_eq, length_point_claimAt, hp]
  simp only [claimBytesL, List.flatMap_cons, List.flatMap_append, List.flatMap_nil,
    List.append_nil, List.cons_append, List.nil_append, List.append_assoc]
  rfl

include hls hdl in
/-- **A claim and its opening proof off the sites are the witness's** (`leanPcsOpeningProofOf`). -/
theorem leanPcsOpeningProofR_eq (hl tabs : E) :
    leanPcsOpeningProofR cellTabs d L hl tabs = leanPcsOpeningProofOf (rdR d L) (framesR d L) hl tabs := by
  generalize hσc' : framesR d L (fn_idx% «lean_pcs_claim_opening_proof») [hl, tabs] [] = σc
  have hσc : ∀ v, σc (.n v) = fwR d L (frR d (fn_idx% «lean_pcs_claim_opening_proof») [hl, tabs] [])
      (cellOf (fn_idx% «lean_pcs_claim_opening_proof») v) := fun v ↦ by
    rw [← hσc', framesR_cells d L witness_lists_canon.2.2.2.2.1]
  have hrun := leanPcsWords_run (f := fn_idx% «lean_pcs_claim_opening_proof») (k := 3) (n := 4) (by decide)
    (by decide)
  have c0 : (siteWords d L (frR d (fn_idx% «lean_pcs_claim_opening_proof») [hl, tabs] []) cellTabs.leanPcsWords
      3 4).getD 0 0 = σc (.n (val% «lean_pcs_claim_opening_proof» "nsel")) :=
    siteWords_getD d L hσc hrun (t := 0) (by omega)
  have c1 : (siteWords d L (frR d (fn_idx% «lean_pcs_claim_opening_proof») [hl, tabs] []) cellTabs.leanPcsWords
      3 4).getD 1 0 = σc (.n (val% «lean_pcs_claim_opening_proof» "point")) :=
    siteWords_getD d L hσc hrun (t := 1) (by omega)
  have c2 : (siteWords d L (frR d (fn_idx% «lean_pcs_claim_opening_proof») [hl, tabs] []) cellTabs.leanPcsWords
      3 4).getD 2 0 = σc (.n (val% «lean_pcs_claim_opening_proof» "crec")) :=
    siteWords_getD d L hσc hrun (t := 2) (by omega)
  have c3 : (siteWords d L (frR d (fn_idx% «lean_pcs_claim_opening_proof») [hl, tabs] []) cellTabs.leanPcsWords
      3 4).getD 3 0 = σc (.n (val% «lean_pcs_claim_opening_proof» "oodp")) :=
    siteWords_getD d L hσc hrun (t := 3) (by omega)
  unfold leanPcsOpeningProofR leanPcsOpeningProofOf
  dsimp only
  rw [hσc', c0, c1, c2, c3, hls.lanes256.logGTR_eq (b := leanPcsNSizes) (by decide)]
  have hm := logGTWith_lt gLanes (σc (.n (val% «lean_pcs_claim_opening_proof» "nsel"))) (b := leanPcsNSizes)
    (by decide)
  rw [logGTWith_gLanes] at hm ⊢
  generalize logGT (σc (.n (val% «lean_pcs_claim_opening_proof» "nsel"))) leanPcsNSizes = m at hm ⊢
  have h16 : 16 ≤ leanPcsMinVars + m := by show 16 ≤ 16 + m; omega
  have h32 : leanPcsMinVars + m ≤ 32 := by
    have : m < 17 := hm
    show 16 + m ≤ 32; omega
  generalize hσo' : framesR d L (fn_idx% «lean_pcs_open»)
    [σc (.n (val% «lean_pcs_claim_opening_proof» "nsel")), σc (.n (val% «lean_pcs_claim_opening_proof» "crec")),
      σc (.n (val% «lean_pcs_claim_opening_proof» "point")), σc (.n (val% «lean_pcs_claim_opening_proof» "oodp")),
      tabs] [] = σo
  have hσo : ∀ v, σo (.n v) = fwR d L (frR d (fn_idx% «lean_pcs_open»)
      [σc (.n (val% «lean_pcs_claim_opening_proof» "nsel")), σc (.n (val% «lean_pcs_claim_opening_proof» "crec")),
        σc (.n (val% «lean_pcs_claim_opening_proof» "point")), σc (.n (val% «lean_pcs_claim_opening_proof» "oodp")),
        tabs] []) (cellOf (fn_idx% «lean_pcs_open») v) := fun v ↦ by
    rw [← hσo', framesR_cells d L witness_lists_canon.2.2.2.2.2.1]
  have hrunO := leanPcsWords_run (f := fn_idx% «lean_pcs_open») (k := 7) (n := 6) (by decide) (by decide)
  have how : OpenWords (siteWords d L (frR d (fn_idx% «lean_pcs_open»)
      [σc (.n (val% «lean_pcs_claim_opening_proof» "nsel")), σc (.n (val% «lean_pcs_claim_opening_proof» "crec")),
        σc (.n (val% «lean_pcs_claim_opening_proof» "point")), σc (.n (val% «lean_pcs_claim_opening_proof» "oodp")),
        tabs] []) cellTabs.leanPcsWords 7 6) σo :=
    ⟨siteWords_getD d L hσo hrunO (t := 0) (by omega),
      siteWords_getD d L hσo hrunO (t := 1) (by omega),
      siteWords_getD d L hσo hrunO (t := 2) (by omega),
      siteWords_getD d L hσo hrunO (t := 3) (by omega),
      siteWords_getD d L hσo hrunO (t := 4) (by omega),
      siteWords_getD d L hσo hrunO (t := 5) (by omega)⟩
  generalize siteWords d L (frR d (fn_idx% «lean_pcs_open»)
    [σc (.n (val% «lean_pcs_claim_opening_proof» "nsel")), σc (.n (val% «lean_pcs_claim_opening_proof» "crec")),
      σc (.n (val% «lean_pcs_claim_opening_proof» "point")), σc (.n (val% «lean_pcs_claim_opening_proof» "oodp")),
      tabs] []) cellTabs.leanPcsWords 7 6 = ow at how ⊢
  rw [claimBytesL_eq, leanPcsLevelsR_eq d hls L hdl h16 h32 how tabs _ 0 (by omega), how.2.2.2.1,
    wordsFromR_eq, ← wordsAt_eq_wordsFrom, ← List.range_eq_range']
  rfl

include hls hdl in
theorem leanPcsOpeningProofsR_eq (hl tabs : E) : ∀ m c,
    leanPcsOpeningProofsR cellTabs d L hl tabs m c =
      (List.range' c m).map fun c ↦ leanPcsOpeningProofOf (rdR d L) (framesR d L) (hashPtr hl c) tabs
  | 0, _ => rfl
  | m + 1, c => by
    rw [leanPcsOpeningProofsR, leanPcsOpeningProofsR_eq hl tabs m (c + 1), leanPcsOpeningProofR_eq d hls L hdl,
      List.range'_succ, List.map_cons]

include hls hdl in
/-- **Off the frame map's frame, the reader is `leanPcsWitOf`.** -/
theorem leanPcsWitR_eq (args rets : List E) :
    leanPcsWitR cellTabs d L (frR d (fn_idx% «verify_lean_pcs_statement») args rets) =
      leanPcsWitOf (rdR d L) (framesR d L (fn_idx% «verify_lean_pcs_statement») args rets)
        (framesR d L) := by
  generalize hσ' : framesR d L (fn_idx% «verify_lean_pcs_statement») args rets = σ
  have hσ : ∀ v, σ (.n v) = fwR d L (frR d (fn_idx% «verify_lean_pcs_statement») args rets)
      (cellOf (fn_idx% «verify_lean_pcs_statement») v) := fun v ↦ by
    rw [← hσ', framesR_cells d L witness_lists_canon.2.2.2.1]
  have hrun := leanPcsWords_run (f := fn_idx% «verify_lean_pcs_statement») (k := 0) (n := 3)
    (by decide) (by decide)
  have v0 : (siteWords d L (frR d (fn_idx% «verify_lean_pcs_statement») args rets)
      cellTabs.leanPcsWords 0 3).getD 0 0 = σ (.n (val% «verify_lean_pcs_statement» "hl")) :=
    siteWords_getD d L hσ hrun (t := 0) (by omega)
  have v1 : (siteWords d L (frR d (fn_idx% «verify_lean_pcs_statement») args rets)
      cellTabs.leanPcsWords 0 3).getD 1 0 = σ (.n (val% «verify_lean_pcs_statement» "tabs")) :=
    siteWords_getD d L hσ hrun (t := 1) (by omega)
  have v2 : (siteWords d L (frR d (fn_idx% «verify_lean_pcs_statement») args rets)
      cellTabs.leanPcsWords 0 3).getD 2 0 = σ (.n (val% «verify_lean_pcs_statement» "last")) :=
    siteWords_getD d L hσ hrun (t := 2) (by omega)
  unfold leanPcsWitR leanPcsWitOf
  dsimp only
  rw [v0, v1, v2, hls.lanes256.logGTR_eq (b := leanPcsMaxRaw) (by decide), leanPcsOpeningProofsR_eq d hls L hdl,
    ← List.range_eq_range']
  rfl

/-- **A claim hash off its lanes is `laneHash`'s**, which reads the cell of `p` alone. -/
theorem laneHashR_eq {p q : E} (h : p.limb 0 = q.limb 0) : laneHashR d L p = laneHash (rdR d L) q := by
  have hb : ((wordsFromR d L (p.limb 0) 5).flatMap fun w ↦ K.toBytes (w.limb 0)) =
      (List.range 5).flatMap fun i ↦ wordBytes (memRead (rdR d L) q i).c0.lane := by
    rw [wordsFromR_eq, wordsFrom_eq, List.flatMap_map, h]
    rfl
  refine Vector.ext fun i hi ↦ ?_
  simp only [laneHashR, laneHash, Ram.Decoder.vec40Of, Node.bytesVector, Vector.getElem_ofFn, hi, ↓reduceIte,
    Nat.zero_add, List.getD_toArray, hb]

theorem laneHashesR_eq (hl : E) : ∀ m c,
    laneHashesR d L (hl.limb 0) m c = (List.range' c m).map fun c ↦ laneHash (rdR d L) (hl * gen ^ (5 * c))
  | 0, _ => rfl
  | m + 1, c => by
    rw [laneHashesR, laneHashesR_eq hl m (c + 1), List.range'_succ, List.map_cons,
      laneHashR_eq d L (q := hl * gen ^ (5 * c)) (by rw [mul_gen_pow_eq, LeanVM.Core.Value.ofLimbs_limb0]; rfl)]

include hls in
/-- **A merge's claim hashes off the sites are `mergeHashesOf`'s** at the frame map `framesR`. -/
theorem mergeHashesR_eq (args rets : List E) :
    mergeHashesR cellTabs d L (frR d (fn_idx% «merge_lean_pcs_statements») args rets) =
      mergeHashesOf (rdR d L) (framesR d L (fn_idx% «merge_lean_pcs_statements») args rets) := by
  generalize hσ' : framesR d L (fn_idx% «merge_lean_pcs_statements») args rets = σ
  have hσ : ∀ v, σ (.n v) = fwR d L (frR d (fn_idx% «merge_lean_pcs_statements») args rets)
      (cellOf (fn_idx% «merge_lean_pcs_statements») v) := fun v ↦ by
    rw [← hσ', framesR_cells d L canon_merge_lean_pcs_statements]
  have hrun := leanPcsWords_run (f := fn_idx% «merge_lean_pcs_statements») (k := 17) (n := 3)
    (by decide) (by decide)
  have v0 : (siteWords d L (frR d (fn_idx% «merge_lean_pcs_statements») args rets)
      cellTabs.leanPcsWords 17 3).getD 0 0 = σ (.n (val% «merge_lean_pcs_statements» "hl")) :=
    siteWords_getD d L hσ hrun (t := 0) (by omega)
  have v1 : (siteWords d L (frR d (fn_idx% «merge_lean_pcs_statements») args rets)
      cellTabs.leanPcsWords 17 3).getD 1 0 = σ (.n (val% «merge_lean_pcs_statements» "m[0]")) :=
    siteWords_getD d L hσ hrun (t := 1) (by omega)
  have v2 : (siteWords d L (frR d (fn_idx% «merge_lean_pcs_statements») args rets)
      cellTabs.leanPcsWords 17 3).getD 2 0 = σ (.n (val% «merge_lean_pcs_statements» "m[1]")) :=
    siteWords_getD d L hσ hrun (t := 2) (by omega)
  unfold mergeHashesR mergeHashesOf
  dsimp only
  rw [v0, v1, v2, hls.lanes256.logGTR_eq (b := _root_.LeanPcs.maxClaimsPerStatement) (by decide),
    hls.lanes256.logGTR_eq (b := _root_.LeanPcs.maxClaimsPerStatement) (by decide), logGTWith_gLanes,
    laneHashesR_eq, laneHashesR_eq, ← List.range_eq_range', List.range'_eq_map_range, List.map_map]
  rfl

end Phase

end

end LeanVM.Guest.DecodeR
