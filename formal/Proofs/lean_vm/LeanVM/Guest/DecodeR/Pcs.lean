module

public import LeanVM.Guest.DecodeR.Whir
public import LeanVM.Guest.B1.Pcs.Witness
import LeanVM.ToMathlib.List
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«verify_lean_pcs_statement»
import LeanVM.Guest.Data.ValNames.«pcs_claim_opening»
import LeanVM.Guest.Data.ValNames.«pcs_open»
import LeanVM.Guest.Data.ValNames.«pcs_level__L»
import LeanVM.Guest.Data.ValNames.«pcs_final»
import LeanVM.Guest.Data.ValNames.«pcs_tree__L»
import LeanVM.Guest.Data.ValNames.«pcs_queries__L»
import LeanVM.Guest.Data.ValNames.«pcs_queries__L_loop0»

/-!
# A raw leanPCS statement's claims and openings, off the sites

`pcsWitR T d L dl₀ fo` reads what a `verify_lean_pcs_statement` call checked (`B1.Pcs.pcsWitOf`:
each claim's bytes with its opening's proof) off its frame `fo`, the dictionary `d` an argument and
every frame word at the sites' cells:

* a frame's words at a site's run of cells (`siteWords`);
* a `shake_window` or `shake_part` frame's node, siblings and nodes above (`shakeDataR`), the
  frames a `pcs_path` frame names (`walkFramesR`, `partFrameR`) and its walked path
  (`pathWitnessR`);
* a level's walked paths off its loop's frames (`walkedAtR`, `walkedsR`), each with the cap's
  siblings of its position off the memory where its tie reaches the cap (`capPathR`,
  `withCapR`), and their openings rebuilt (`fullFromP`: `LeanPcs.fullOpenings` with the cap's
  siblings given, `fullFromP_eq`), one a sampled query by its mark (`marksR`): `pcsPhaseR`;
* the levels (`pcsLevelR`, `pcsLevelsR`), a claim's bytes (`claimBytesL`) and its opening
  (`pcsOpeningR`), the statement's claims (`pcsOpeningsR`).

**`pcsWitR_eq`**: off a lane table of `256` powers and a logarithm, the reader is `pcsWitOf` of the
frame map's frame.
-/

namespace LeanVM.Guest.DecodeR

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Fast LeanVM.Guest.Sites
open LeanVM.Ram LeanVM.Guest.B1 LeanVM.Guest.B1.Pcs LeanVM.Protocol LeanVM.Protocol.Verifier
open LeanVM.Guest.Located LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile (Bytes Proof)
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
  let ws := siteWords d L fo a (row * pcsShakeReads) (3 + 6 * levels)
  (nodeOfCells (ws.getD 0 0) (ws.getD 1 0) (ws.getD 2 0),
    (List.range levels).map fun r ↦
      sibOfCells (ws.getD (3 + 6 * r) 0) (ws.getD (3 + 6 * r + 1) 0) (ws.getD (3 + 6 * r + 2) 0),
    (List.range levels).map fun r ↦
      nodeOfCells (ws.getD (3 + 6 * r + 3) 0) (ws.getD (3 + 6 * r + 4) 0)
        (ws.getD (3 + 6 * r + 5) 0))

/-- **The windows a walk hashed**, `n` of them from window `v`, off `pcs_path`'s words `pw`
(`walkFrames`): each one's `shake_window` frame's data. -/
def walkFramesR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (pw : Array E) :
    ℕ → ℕ → List (Digest320 × List Digest320 × List Digest320)
  | 0, _ => []
  | n + 1, v =>
    shakeDataR d L
        (frR d (shakeWindowNames.getD (logGTR d (pw.getD (2 + 3 * v) 0) (2 ^ qw)) 0)
          [pw.getD (2 + 3 * v + 1) 0] [pw.getD (2 + 3 * v + 2) 0])
        T.pcsWindowWords (logGTR d (pw.getD (2 + 3 * v) 0) (2 ^ qw)) qw ::
      walkFramesR T d L pw n (v + 1)

/-- **The part of a window a merged path hashed** (`partFrame`), off `pcs_path`'s words `pw`. -/
def partFrameR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (pw : Array E) (dd : ℕ) :
    List (Digest320 × List Digest320 × List Digest320) :=
  if ppB dd = 0 then [] else
    [shakeDataR d L
      (frR d (shakePartNames.getD (logGTR d (pw.getD 14 0) pcsPartArms) 0) [pw.getD 15 0]
        [pw.getD 16 0])
      T.pcsPartWords (logGTR d (pw.getD 14 0) pcsPartArms)
      (partLevels (logGTR d (pw.getD 14 0) pcsPartArms))]

/-- **The walked path of tie `c` and `w` windows off `pcs_path`'s frame `fo`** (`pathWitness`). -/
def pathWitnessR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (dl₀ : K → Option ℕ) (c w : ℕ)
    (fo : Option K) (q : ℕ) (row : List K) : Walked :=
  let pw := siteWords d L fo T.pcsPathWords (ppPlace c w * pcsPathReads) pcsPathReads
  let fs := if c < 2 then walkFramesR T d L pw w 0 else if c = 2 then []
    else walkFramesR T d L pw (ppI w (c - 3)) 0 ++ partFrameR T d L pw (c - 3)
  { leafIndex := q
    leaf := row
    tie := Tie.ofCode c
    owner := if 3 ≤ c then gLogR d dl₀ (pw.getD 1 0) else 0
    siblings := fs.flatMap fun f ↦ f.2.1
    nodes := (match fs with
        | [] => nodeOfCells (pw.getD 17 0) (pw.getD 18 0) (pw.getD 19 0)
        | f :: _ => f.1) :: fs.flatMap fun f ↦ f.2.2 }

/-- **A row of level `i` off its leaf's call's frame `fo`** (`leafRow`). -/
def leafRowR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (i : ℕ) (fo : Option K) : List K :=
  if i = 0 then (fwList d L fo (siteRun T.pcsLeaf0Row 0 pcsLanes0)).map fun x ↦ x.limb 0
  else rowOfWords (fwList d L fo (siteRun T.pcsLeaf1Row 0 pcsRowCells))

/-- The kind of level `i` in the sites' rows: `0` at level `0`, else `1`. -/
def lvKind (i : ℕ) : ℕ := if i = 0 then 0 else 1

/-- **The `j`-th walked path of level `i`** (`walkedAt`), off the loop's frame at `g^j`. -/
def walkedAtR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (dl₀ : K → Option ℕ) (i w : ℕ)
    (links eqw tabs leaves reached : E) (la : List E) (j : ℕ) : Walked :=
  let lw := siteWords d L (frR d (queriesLoopFn i w) (gen ^ j :: la) []) T.pcsLoopWords
    ((lvKind i * 4 + (w - 1)) * 3) 3
  let tie := logGTR d (lw.getD 2 0) (pcsTies w)
  pathWitnessR T d L dl₀ tie w
    (frR d (pcsPathName tie w)
      [lw.getD 1 0, pathRecPtr links j, links * gen ^ (pcsRec * j), links, gen ^ j, tabs, leaves,
        reached]
      [0])
    (kToNat ((wordR d L ((lw.getD 0 0).limb 0 * addressOfIndex 0)).limb 0))
    (leafRowR T d L i (frR d (leafFn i) [eqw, lw.getD 0 0] [lw.getD 1 0]))

/-- The walked paths `j, j + 1, …`, `n` of them. -/
def walkedsR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (dl₀ : K → Option ℕ) (i w : ℕ)
    (links eqw tabs leaves reached : E) (la : List E) : ℕ → ℕ → List Walked
  | 0, _ => []
  | n + 1, j =>
    walkedAtR T d L dl₀ i w links eqw tabs leaves reached la j ::
      walkedsR T d L dl₀ i w links eqw tabs leaves reached la n (j + 1)

/-- A node off its three cells at `p·g^off` (`nodeAtOff`). -/
def nodeAtR (d : Dict) (L : MemoryImage κ) (p : E) (off : ℕ) : Digest320 :=
  nodeOfCells (wordR d L (p.limb 0 * addressOfIndex off))
    (wordR d L (p.limb 0 * addressOfIndex (off + 1)))
    (wordR d L (p.limb 0 * addressOfIndex (off + 2)))

/-- **The siblings of position `q` inside the cap at `cap`**, of depth `cd` over leaves at level
`pd`, levels `pd + m, pd + m + 1, …`, `n` of them (`capPath` of `capLevel`, `capNode`). -/
def capPathR (d : Dict) (L : MemoryImage κ) (cap : E) (pd cd q : ℕ) : ℕ → ℕ → List Digest320
  | 0, _ => []
  | n + 1, m =>
    nodeAtR d L cap (3 * (2 ^ (pd + cd - (pd + m)) + besideAt (q / 2 ^ (pd + m)))) ::
      capPathR d L cap pd cd q n (m + 1)

/-- Each walked path with the cap's siblings of its position, read where its tie reaches the
cap. -/
def withCapR (d : Dict) (L : MemoryImage κ) (cap : E) (pd cd : ℕ) :
    List Walked → List (Walked × List Digest320)
  | [] => []
  | w :: ws =>
    (w, if w.tie.code < 2 then capPathR d L cap pd cd w.leafIndex cd 0 else []) ::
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
def marksR (d : Dict) (L : MemoryImage κ) (dl₀ : K → Option ℕ) (full : Array LeanPcs.Opening)
    (queries : E) : ℕ → ℕ → List LeanPcs.Opening
  | 0, _ => []
  | n + 1, q =>
    full.getD (gLogR d dl₀ (wordR d L (queries.limb 0 * addressOfIndex (qMark + q)))) default ::
      marksR d L dl₀ full queries n (q + 1)

/-- **The phase of level `i` of `2^n` words off `pcs_tree`'s frame `ft`** (`pcsPhaseOf`). -/
def pcsPhaseR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (dl₀ : K → Option ℕ) (n i : ℕ)
    (ft : Option K) (queries tabs : E) : List LeanPcs.Opening :=
  let w := levelWindows n i
  let cd := levelCapDepth n i
  let tw := siteWords d L ft T.pcsTreeWords (lvKind i * 3) 3
  let nG : E := gen ^ levelQueries n i
  let leaves := tw.getD 0 0 * gen ^ (3 * 2 ^ cd)
  let reached := tw.getD 1 0 * gen ^ 2 ^ cd
  let eqw := tw.getD 2 0 * gen ^ (2 ^ levelFolds i - 2)
  let qws := siteWords d L (frR d (queriesFn i w) [leaves, reached, eqw, queries, tabs, nG] [0])
    T.pcsQueriesWords ((lvKind i * 4 + (w - 1)) * 2) 2
  let ws := walkedsR T d L dl₀ i w (qws.getD 0 0) eqw tabs leaves reached
    [nG, qws.getD 0 0, queries, qws.getD 1 0, eqw, tabs, leaves, reached] (levelQueries n i) 0
  marksR d L dl₀ (fullFromP (qw * w) ws (withCapR d L (tw.getD 0 0) (qw * w) cd ws) []).toArray
    queries (levelQueries n i) 0

/-- **The phase of level `i` of the opening of `2^n` words** (`pcsLevelOf`), off `pcs_open`'s
words `ow`: its chain, shape, point, stream and `pcs_final`'s returns. -/
def pcsLevelR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (dl₀ : K → Option ℕ) (n : ℕ)
    (ow : Array E) (tabs : E) (i : ℕ) : List LeanPcs.Opening :=
  let lv := levelRecPtr (ow.getD 0 0) i
  let ls := levelShapePtr (ow.getD 1 0) i
  let pt := if i = 0 then ow.getD 2 0 else ow.getD 2 0 * gen ^ (1 + pcsFold * i)
  if i + 1 < levelCount n then
    let lw := siteWords d L (frR d (levelFn i) [lv, ls, pt, tabs] []) T.pcsLevelWords
      (lvKind i * 4) 4
    pcsPhaseR T d L dl₀ n i
      (frR d (treeFn i) (lw.getD 0 0 :: pt :: tabs :: treeShapeArgs n i)
        [lw.getD 1 0, lw.getD 2 0, lw.getD 3 0])
      (lw.getD 0 0) tabs
  else
    let lw := siteWords d L
      (frR d (fn_idx% «pcs_final») [lv, ls, pt, tabs, gen ^ (residualVars n - 1)]
        [ow.getD 4 0, ow.getD 5 0])
      T.pcsWords 13 4
    pcsPhaseR T d L dl₀ n i
      (frR d (treeFn i) (lw.getD 0 0 :: pt :: tabs :: treeShapeArgs n i)
        [lw.getD 1 0, lw.getD 2 0, lw.getD 3 0])
      (lw.getD 0 0) tabs

/-- The phases of levels `i, i + 1, …`, `m` of them. -/
def pcsLevelsR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (dl₀ : K → Option ℕ) (n : ℕ)
    (ow : Array E) (tabs : E) : ℕ → ℕ → List (List LeanPcs.Opening)
  | 0, _ => []
  | m + 1, i => pcsLevelR T d L dl₀ n ow tabs i :: pcsLevelsR T d L dl₀ n ow tabs m (i + 1)

/-- **A claim's bytes** (`LeanPcs.claimBytes` at the rate exponent `1`), its point a list. -/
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

/-- **One claim of a statement and its opening** (`pcsOpeningOf`), off its `pcs_claim_opening`
call at `hl`. -/
def pcsOpeningR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (dl₀ : K → Option ℕ)
    (hl tabs : E) : Bytes × Proof :=
  let cw := siteWords d L (frR d (fn_idx% «pcs_claim_opening») [hl, tabs] []) T.pcsWords 3 4
  let n := pcsMinVars + logGTR d (cw.getD 0 0) pcsNSizes
  let ow := siteWords d L
    (frR d (fn_idx% «pcs_open») [cw.getD 0 0, cw.getD 2 0, cw.getD 1 0, cw.getD 3 0, tabs] [])
    T.pcsWords 7 6
  (claimBytesL n (digestAtLanesR d L (cw.getD 2 0))
      (wordR d L ((cw.getD 2 0).limb 0 * addressOfIndex 5))
      (wordsFromR d L ((cw.getD 1 0).limb 0) n)
      (wordR d L ((cw.getD 2 0).limb 0 * addressOfIndex 6)),
    proofOfRead n (digestAtLanesR d L (cw.getD 2 0))
      (wordsFromR d L ((ow.getD 3 0).limb 0) (openScalars n))
      (pcsLevelsR T d L dl₀ n ow tabs (levelCount n) 0))

/-- Claims `c, c + 1, …` of a statement, `m` of them. -/
def pcsOpeningsR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (dl₀ : K → Option ℕ)
    (hl tabs : E) : ℕ → ℕ → List (Bytes × Proof)
  | 0, _ => []
  | m + 1, c =>
    pcsOpeningR T d L dl₀ (hashPtr hl c) tabs :: pcsOpeningsR T d L dl₀ hl tabs m (c + 1)

/-- **The claims and openings a `verify_lean_pcs_statement` call checked, off its frame `fo`**
(`pcsWitOf`). -/
def pcsWitR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (dl₀ : K → Option ℕ) (fo : Option K) :
    List (Bytes × Proof) :=
  let vw := siteWords d L fo T.pcsWords 0 3
  pcsOpeningsR T d L dl₀ (vw.getD 0 0) (vw.getD 1 0) (logGTR d (vw.getD 2 0) pcsMaxClaims + 1) 0

/-! ## The specializations are functions' indices -/

theorem canon_getD_all {l : List ℕ} (h : l.all isFunctionIndex = true) {i : ℕ}
    (hi : i < l.length) : canonIndex (l.getD i 0) = l.getD i 0 := by
  rw [List.getD_eq_getElem _ _ hi]
  exact canon_of_isFunctionIndex (List.all_eq_true.mp h _ (List.getElem_mem hi))

theorem canon_levelFn (i : ℕ) : canonIndex (levelFn i) = levelFn i := by
  unfold levelFn; split <;> decide +kernel

theorem canon_treeFn (i : ℕ) : canonIndex (treeFn i) = treeFn i := by
  unfold treeFn; split <;> decide +kernel

theorem canon_leafFn (i : ℕ) : canonIndex (leafFn i) = leafFn i := by
  unfold leafFn; split <;> decide +kernel

theorem canon_queriesFn (i : ℕ) {w : ℕ} (hw1 : 1 ≤ w) (hw4 : w ≤ 4) :
    canonIndex (queriesFn i w) = queriesFn i w ∧
      canonIndex (queriesLoopFn i w) = queriesLoopFn i w := by
  have h : ∀ v < 4, (canonIndex (queriesFn 0 (v + 1)) = queriesFn 0 (v + 1) ∧
        canonIndex (queriesLoopFn 0 (v + 1)) = queriesLoopFn 0 (v + 1)) ∧
      canonIndex (queriesFn 1 (v + 1)) = queriesFn 1 (v + 1) ∧
        canonIndex (queriesLoopFn 1 (v + 1)) = queriesLoopFn 1 (v + 1) := by decide +kernel
  have hv := h (w - 1) (by omega)
  rw [show w - 1 + 1 = w by omega] at hv
  by_cases hi : i = 0
  · subst hi; exact hv.1
  · have e1 : queriesFn i w = queriesFn 1 w := by unfold queriesFn; rw [ite_eq_right hi, ite_eq_right (by omega)]
    have e2 : queriesLoopFn i w = queriesLoopFn 1 w := by
      unfold queriesLoopFn; rw [ite_eq_right hi, ite_eq_right (by omega)]
    rw [e1, e2]; exact hv.2

theorem witness_lists_canon : pcsPathNames.all isFunctionIndex = true ∧
    shakeWindowNames.all isFunctionIndex = true ∧ shakePartNames.all isFunctionIndex = true ∧
    canonIndex (fn_idx% «verify_lean_pcs_statement») = fn_idx% «verify_lean_pcs_statement» ∧
    canonIndex (fn_idx% «pcs_claim_opening») = fn_idx% «pcs_claim_opening» ∧
    canonIndex (fn_idx% «pcs_open») = fn_idx% «pcs_open» ∧
    canonIndex (fn_idx% «pcs_final») = fn_idx% «pcs_final» := by
  decide +kernel

theorem canon_pcsPathName {c w : ℕ} (hw1 : 1 ≤ w) (hw4 : w ≤ 4) (hc : c < 3 + 6 * w) :
    canonIndex (pcsPathName c w) = pcsPathName c w :=
  canon_getD_all witness_lists_canon.1 (ppPlace_shape w hw1 hw4 c hc).1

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

theorem pcsShakeVal_in (k levels : ℕ) {t : ℕ} (ht : t < 3) : pcsShakeVal k levels t = 1 + t := by
  unfold pcsShakeVal; rw [ite_eq_left ht]

theorem pcsShakeVal_sib (k : ℕ) {levels r j : ℕ} (hr : r < levels) (hj : j < 3) :
    pcsShakeVal k levels (3 + 6 * r + j) = shC k r + j := by
  have e1 : (3 + 6 * r + j - 3) / 6 = r := by omega
  have e2 : (3 + 6 * r + j - 3) % 6 = j := by omega
  unfold pcsShakeVal
  rw [ite_eq_right (by omega), e1, e2, ite_eq_left hr, ite_eq_left hj]

theorem pcsShakeVal_node (k : ℕ) {levels r j : ℕ} (hr : r < levels) (hj : j < 3) :
    pcsShakeVal k levels (3 + 6 * r + (3 + j)) = shO k r + j := by
  have e1 : (3 + 6 * r + (3 + j) - 3) / 6 = r := by omega
  have e2 : (3 + 6 * r + (3 + j) - 3) % 6 = 3 + j := by omega
  unfold pcsShakeVal
  rw [ite_eq_right (by omega), e1, e2, ite_eq_left hr, ite_eq_right (by omega), Nat.add_sub_cancel_left]

/-- A shake frame's data as the witness reads it. -/
def frameData (f : ℕ × ℕ × Val) : Digest320 × List Digest320 × List Digest320 :=
  (frameNodeIn f.2.2, frameSibs f.1 f.2.1 f.2.2, frameNodes f.1 f.2.1 f.2.2)

/-- **A shake frame's data off the sites is the witness's**, the site's row the frame's
function's words at order bits `k` and `levels` levels. -/
theorem shakeDataR_eq (d : Dict) (L : MemoryImage κ) {σ : Val} {fo : Option K} {f : ℕ}
    (hσ : ∀ v, σ (.n v) = fwR d L fo (cellOf f v)) {a : Array ℕ} {row k levels : ℕ}
    (h : ∀ t < pcsShakeReads, siteAt a (row * pcsShakeReads + t) = cellOf f (pcsShakeVal k levels t))
    (hl : levels ≤ qw) :
    shakeDataR d L fo a row levels = frameData (k, levels, σ) := by
  have hq : qw = 6 := by decide
  have hR : pcsShakeReads = 39 := rfl
  rw [hq] at hl
  have hw : ∀ t < 3 + 6 * levels,
      (siteWords d L fo a (row * pcsShakeReads) (3 + 6 * levels)).getD t 0 =
        σ (.n (pcsShakeVal k levels t)) := fun t ht ↦
    siteWords_getD d L hσ (fun t ht ↦ h t (by rw [hR]; omega)) ht
  unfold shakeDataR frameData frameNodeIn frameSibs frameNodes
  dsimp only
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · show nodeOfCells _ _ _ = nodeOfCells _ _ _
    rw [hw 0 (by omega), hw 1 (by omega), hw 2 (by omega), pcsShakeVal_in k levels (by omega),
      pcsShakeVal_in k levels (by omega), pcsShakeVal_in k levels (by omega)]
  · refine List.map_congr_left fun r hr ↦ ?_
    have hr := List.mem_range.mp hr
    have s0 : pcsShakeVal k levels (3 + 6 * r) = shC k r := pcsShakeVal_sib k (j := 0) hr (by omega)
    rw [hw (3 + 6 * r) (by omega), hw (3 + 6 * r + 1) (by omega), hw (3 + 6 * r + 2) (by omega),
      s0, pcsShakeVal_sib k hr (by omega), pcsShakeVal_sib k hr (by omega)]
  · refine List.map_congr_left fun r hr ↦ ?_
    have hr := List.mem_range.mp hr
    have n0 : pcsShakeVal k levels (3 + 6 * r + 3) = shO k r :=
      pcsShakeVal_node k (j := 0) hr (by omega)
    have n1 : pcsShakeVal k levels (3 + 6 * r + 4) = shO k r + 1 :=
      pcsShakeVal_node k (j := 1) hr (by omega)
    have n2 : pcsShakeVal k levels (3 + 6 * r + 5) = shO k r + 2 :=
      pcsShakeVal_node k (j := 2) hr (by omega)
    rw [hw (3 + 6 * r + 3) (by omega), hw (3 + 6 * r + 4) (by omega), hw (3 + 6 * r + 5) (by omega),
      n0, n1, n2]

/-! ## A walked path at `pcs_path`'s frame -/

/-- The witness's path through its frames' data. -/
theorem pathWitness_data (c w : ℕ) (rd : Reader) (V : FrameMap) (σ : Val) (q : ℕ)
    (row : List K) :
    pathWitness c w rd V σ q row =
      { leafIndex := q
        leaf := row
        tie := Tie.ofCode c
        owner := if 3 ≤ c then Main.gLog (σ (.n (ppOwner (c - 3)))) else 0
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

theorem pcsPathVal_win (c w : ℕ) {v j : ℕ} (hv : v < pathWindows c w) (hv4 : v < 4)
    (hj : j < 3) :
    pcsPathVal c w (2 + 3 * v + j) =
      if j = 0 then pwAt (pathK0 c) v
      else if j = 1 then (pwUp ppLeaf (pathK0 c) v).idx else pwRun (pathK0 c) v := by
  have e1 : (2 + 3 * v + j - 2) / 3 = v := by omega
  have e2 : (2 + 3 * v + j - 2) % 3 = j := by omega
  unfold pcsPathVal
  rw [ite_eq_right (by omega), ite_eq_left (by omega), e1, e2]
  unfold pathWindows at hv
  unfold pathK0
  rw [ite_eq_left hv]

theorem pwUp_n (k0 v : ℕ) : pwUp ppLeaf k0 v = .n (pwUp ppLeaf k0 v).idx := by
  unfold pwUp; split <;> rfl

section Path

variable (d : Dict) (hls : Lanes256 d) (L : MemoryImage κ) {c w : ℕ} {σ : Val} {pw : Array E}
include hls

/-- **The walked windows off the sites are the witness's** (`walkFrames`). -/
theorem walkFramesR_eq (hpw : ∀ t < pcsPathReads, pw.getD t 0 = σ (.n (pcsPathVal c w t)))
    (hn4 : pathWindows c w ≤ 4) : ∀ n v, v + n ≤ pathWindows c w →
      walkFramesR cellTabs d L pw n v =
        ((List.range' v n).map fun v ↦
          (logGT (σ (.n (pwAt (pathK0 c) v))) (2 ^ qw), qw,
            framesR d L (shakeWindowNames.getD (logGT (σ (.n (pwAt (pathK0 c) v))) (2 ^ qw)) 0)
              [σ (pwUp ppLeaf (pathK0 c) v)] [σ (.n (pwRun (pathK0 c) v))])).map frameData
  | 0, _, _ => rfl
  | n + 1, v, h => by
    have hR : pcsPathReads = 20 := rfl
    have hq : (2 : ℕ) ^ qw = 64 := by decide
    have h0 := pcsPathVal_win c w (v := v) (j := 0) (by omega) (by omega) (by omega)
    have h1 := pcsPathVal_win c w (v := v) (j := 1) (by omega) (by omega) (by omega)
    have h2 := pcsPathVal_win c w (v := v) (j := 2) (by omega) (by omega) (by omega)
    rw [ite_eq_left rfl] at h0
    rw [ite_eq_right (by omega), ite_eq_left rfl] at h1
    rw [ite_eq_right (by omega), ite_eq_right (by omega)] at h2
    rw [walkFramesR, walkFramesR_eq hpw hn4 n (v + 1) (by omega), List.range'_succ, List.map_cons,
      List.map_cons]
    rw [show 2 + 3 * v = 2 + 3 * v + 0 from rfl, hpw (2 + 3 * v + 0) (by rw [hR]; omega),
      hpw (2 + 3 * v + 0 + 1) (by rw [hR]; omega), hpw (2 + 3 * v + 0 + 2) (by rw [hR]; omega),
      show 2 + 3 * v + 0 + 1 = 2 + 3 * v + 1 from rfl,
      show 2 + 3 * v + 0 + 2 = 2 + 3 * v + 2 from rfl, h0, h1, h2, ← pwUp_n,
      hls.logGTR_eq (b := 2 ^ qw) (by rw [hq]; omega)]
    have hk := logGTWith_lt gLanes (σ (.n (pwAt (pathK0 c) v))) (b := 2 ^ qw) (by rw [hq]; omega)
    rw [logGTWith_gLanes] at hk ⊢
    generalize logGT (σ (.n (pwAt (pathK0 c) v))) (2 ^ qw) = k at hk ⊢
    rw [hq] at hk
    have hcan := canon_getD_all witness_lists_canon.2.1 (i := k) hk
    refine congrArg (· :: _) ?_
    exact shakeDataR_eq d L (framesR_cells d L hcan _ _)
      (fun t ht ↦ pcsWindowWords_at hk ht) (le_refl _)

end Path

end

end LeanVM.Guest.DecodeR
