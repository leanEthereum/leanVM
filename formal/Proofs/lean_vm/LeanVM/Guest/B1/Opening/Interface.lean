/-
  LeanVM.Guest.B1.Opening.Interface

  The interface of a level's opened queries (`opening_queries`, with `opening_first`, its inline
  `opening_query`, `open_query`, `walk_path` and `walk_link`): what a call establishes of the
  paths it walks and of the ties between them (`MeaningOpeningQueries`).
-/

module

public import LeanVM.Guest.B1.Bits.QueryWindowsT
public import LeanVM.Guest.B1.Opening.QueriesT
public import LeanVM.Guest.QueryRecord
public import LeanVM.Guest.B1.Opening.Level0Weights
public import LeanVM.Protocol.RunWithHash
public import LeanVM.Facts.MerkleLeaf

/-!
# A level's opened queries: the interface

`opening_queries(cap, flags, eqw, queries, tabs, n_iters_g, odd_g, n_last, zeros)` with the
compile-time `(base, folds, path_depth)` (`LeanVM/Guest/Program/`) opens the queries
a level of the stacked WHIR opening samples, in the order of their positions, a query at the
position of the one before it again: the native verifier reads a pruned opening of the distinct
positions (`openWith`, `Spec/Verifier/Transcript.lean`). Its counts: `n_iters_g = g^N`
iterations, two paths each at level `0` (`base = 1`) after one alone when `odd_g = g`, one each
deeper. Path `k`:

* names a sampled query, the slot `s_k < n` (`n_last = g^(n - 1)`), marks its record `oqMark odd k`
  (`queries[qMark + s_k]`), and takes the query's position `q_k` (`queries[s_k] = eOfNat q_k`) and
  windows (`decode_query_windows`');
* hints the row: at level `0` the leaf's cells, two of its words of `K` each, a word for each of the first `2^folds - z` lanes, the others zero and left out, `zeros = g^z` (`level0_row`, `level0_rows`); deeper the leaf's `3·2^folds` words of `K`, two a
  cell, three cells for every two lanes of `E`, the middle cell's limbs exposed (`split_limbs`);
* folds the row's lanes at the level's challenges `alphas` (`foldRow`) with the caller's words at `eqw`, into
  the query's fold cell (`queries[qFold + s_k]`): deeper the lanes' dot product with the eq table
  (`eqw[l] = eqKernel(alphas)_l`), at level `0` two of the leaf's cells with their weights (`l0Weights`);
* hashes the row and climbs `path_depth` levels by hinted siblings (`walk_path`);
* ties its path to the one before it (`walk_link`, the hinted tie class). The first path, and a
  path at a larger cap leaf than the one before it, flag their cap leaf and land on its cells
  (`CapPinned`). A path parting from the one before it at level `t` below the cap has the same
  position above bit `t`, where it holds `1` and that one `0`, each one's sibling at level `t` the
  other's node, and the same siblings above (`TiedAt`). A path at the position of the one before
  it has its leaf digest, its siblings and its fold (`SameAt`).

So the positions do not decrease, two neighbours at two positions are the paths of one tree, and
two at one position are one path with one fold (`B1/Opening/Level.lean`, with the cap's check).
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-! ## The Merkle path -/

/-- `climb` at the deployed hash: the node a path reaches. -/
def climbD (leaf : Digest256) (q : ℕ) (sibs : List Digest256) : Digest256 :=
  Id.run (Compile.climbWithHash (m := Id) keccak256 leaf q sibs)

/-- The node a path reaches after its first `l` levels. -/
def climbNode (leaf : Digest256) (q : ℕ) (sibs : List Digest256) (l : ℕ) : Digest256 :=
  climbD leaf q (sibs.take l)

/-! ## The row and its fold -/

/-- The `K` words of a row: at most `2^folds` at level `0` (`base = 1`), `3·2^folds` deeper. -/
def rowLen (base folds : ℕ) : ℕ := if base = 1 then 2 ^ folds else 3 * 2 ^ folds

/-- The index `whirLevels`' `lanesOf` reads a row of a level of shape `base` at: `0` at level `0`
(`base = 1`), `1` deeper. -/
def baseIndex (base : ℕ) : ℕ := if base = 1 then 0 else 1

@[simp] theorem baseIndex_one : baseIndex 1 = 0 := rfl

@[simp] theorem baseIndex_zero : baseIndex 0 = 1 := rfl

/-- The lanes at the index of level `lvl`'s shape are those at `lvl`. -/
theorem lanesOf_baseIndex (lvl fold : ℕ) :
    lanesOf (baseIndex (if lvl = 0 then 1 else 0)) fold = lanesOf lvl fold := by
  funext row
  by_cases h : lvl = 0 <;> simp [baseIndex, lanesOf, h]

/-- **Lane `u` of a level-0 row is word `u` of its leaf**, zero at or past the leaf's length. -/
theorem getD_lanesOf_zero (fold : ℕ) (row : List K) (u : ℕ) :
    (lanesOf 0 fold row).getD u 0 = ofK (row.getD u 0) := by
  simp only [lanesOf, ↓reduceIte, List.getD_eq_getElem?_getD]
  rcases Nat.lt_or_ge u row.length with hu | hu
  · rw [List.getElem?_append_left (by simpa using hu), List.getElem?_map,
      List.getElem?_eq_getElem hu]
    simp
  · have hu' : (row.map ofK).length ≤ u := by simpa using hu
    rw [List.getElem?_append_right hu', List.getElem?_replicate, List.getElem?_eq_none hu]
    split <;> simp

/-- A level-0 row of `2^fold` words is its own lanes. -/
theorem lanesOf_zero_of_length {fold : ℕ} {row : List K} (h : row.length = 2 ^ fold) :
    lanesOf 0 fold row = row.map ofK := by
  simp [lanesOf, h]

/-- A level-0 row of at most `2^fold` words has `2^fold` lanes. -/
theorem length_lanesOf_zero {fold : ℕ} {row : List K} (h : row.length ≤ 2 ^ fold) :
    (lanesOf 0 fold row).length = 2 ^ fold := by
  simp only [lanesOf, ↓reduceIte, List.length_append, List.length_map, List.length_replicate]
  omega

/-- A deeper row's lanes are its words regrouped into `E`. -/
theorem lanesOf_of_ne_zero {index : ℕ} (h : index ≠ 0) (fold : ℕ) (row : List K) :
    lanesOf index fold row = extRow row := by
  simp [lanesOf, h]

/-- The eq table of the level's challenges at `eqw`: entry `l < 2^|alphas|` is
`eqKernel(alphas)_l` (`level_queries`' `eqtree`). -/
def EqwAt (rd : Reader) (eqw : E) (alphas : List E) : Prop :=
  ∀ l < 2 ^ alphas.length, LoadHolds rd eqw l ((eqKernel alphas).getD l 0)

/-- The `n` words at `p`. -/
def WordsAt (rd : Reader) (p : E) (xs : List E) : Prop :=
  ∀ c < xs.length, LoadHolds rd p c (xs.getD c 0)

/-- What a level's rows fold by at `eqw`, from its challenges `alphas`: at level `0` the weights of a row's cells
(`l0Weights`, `level_queries`' `level0_weights`), deeper the eq table (`EqwAt`). -/
def FoldTabAt (rd : Reader) (base : ℕ) (eqw : E) (alphas : List E) : Prop :=
  if base = 1 then WordsAt rd eqw (l0Weights alphas) else EqwAt rd eqw alphas

/-- The words `FoldTabAt` reads. -/
def foldTabLen (base folds : ℕ) : ℕ := if base = 1 then 24 else 2 ^ folds

/-! ## An opened position -/

/-- An opened position's witness: its position, its row and its siblings below the cap. -/
abbrev QW : Type := ℕ × List K × List Digest256

/-- An opened position's value: its row's fold at the level's challenges. -/
def qwFold (base : ℕ) (alphas : List E) (w : QW) : E :=
  foldRow (lanesOf (baseIndex base) alphas.length w.2.1) alphas

/-- An opened path's node at level `l`: its leaf's digest climbed `l` levels. -/
def qwNode (w : QW) (l : ℕ) : Digest256 := climbNode (merkleLeafDigest w.2.1) w.1 w.2.2 l

/-- **The records name positions**: record `j < n` whose window pointer `queries[qWins + j]` is `bp`
holds a position `q < 2^depth`, its word `queries[j] = eOfNat q`, and `bp` names a frame run holding
`q`'s windows `g^(qwVal …)` (what `decode_query_windows` writes, `MeaningDecodeQueryWindows`). -/
def QueryRecsOk (rd : Reader) (queries : E) (n depth cd : ℕ) : Prop :=
  ∀ j < n, ∀ bp, LoadHolds rd queries (qWins + j) bp →
    ∃ q < 2 ^ depth, LoadHolds rd queries j (eOfNat q) ∧
      FrameRun rd bp (qwN depth cd) fun i ↦ gen ^ qwVal depth cd q i

/-- **An opened query** of shape `sh` at a level of `n` queries and cap depth `cd`, the slot
`slot` with the witness `w = (q, row, sibs)`: the slot is a query's, whose record holds the
position `q < 2^(pd + cd)`, the mark `mark` and the row's fold at any `folds` challenges whose
weights `eqw` holds (`FoldTabAt`); the siblings have the shape's length, and the row too deeper, at level 0
the `2^folds - z` words of the lanes the commitment holds, `zeros = g^z`. -/
def PathOpens (sh : OqShape) (cd n : ℕ) (rd : Reader) (queries zeros : E)
    (eqw mark : E) (slot : ℕ) (w : QW) : Prop :=
  slot < n ∧ w.1 < 2 ^ (sh.pd + cd) ∧ LoadHolds rd queries slot (eOfNat w.1) ∧
    LoadHolds rd queries (qMark + slot) mark ∧
    (∀ alphas : List E, alphas.length = sh.folds → FoldTabAt rd sh.base eqw alphas →
      LoadHolds rd queries (qFold + slot) (qwFold sh.base alphas w)) ∧
    (sh.base ≠ 1 → w.2.1.length = rowLen sh.base sh.folds) ∧ w.2.2.length = sh.pd ∧
    (sh.base = 1 → ∃ z < l0Zeros, zeros = gen ^ z ∧ w.2.1.length = 2 ^ sh.folds - z)

/-- **A path lands on its cap leaf**, `pd` levels up: its node there is in the leaf's cells, at
the cap pointer the caller offsets past the levels above (`capL = cap·g^(2^(cd+1))`), and the
leaf is flagged (`flagsL = flags·g^(2^cd)`). -/
def CapPinned (rd : Reader) (pd : ℕ) (capL flagsL : E) (w : QW) : Prop :=
  LoadHolds rd capL (2 * (w.1 / 2 ^ pd)) (digestHalves (qwNode w pd)).1 ∧
    LoadHolds rd capL (2 * (w.1 / 2 ^ pd) + 1) (digestHalves (qwNode w pd)).2 ∧
    LoadHolds rd flagsL (w.1 / 2 ^ pd) 1

/-- **Two paths part at level `t`**, `w` before `w'`: one position above bit `t`, which is `0` in
`w` and `1` in `w'`; each one's sibling at level `t` is the other's node; the same siblings
above, below `pd`. -/
def TiedAt (pd t : ℕ) (w w' : QW) : Prop :=
  w.1 / 2 ^ (t + 1) = w'.1 / 2 ^ (t + 1) ∧ w.1 / 2 ^ t % 2 = 0 ∧ w'.1 / 2 ^ t % 2 = 1 ∧
    w'.2.2.getD t default = qwNode w t ∧ w.2.2.getD t default = qwNode w' t ∧
    ∀ l, t < l → l < pd → w'.2.2.getD l default = w.2.2.getD l default

/-- **A path tied to the one before it** (`walk_link`): at a larger cap leaf, on whose cells it
lands (tie class `1`), or parting from it at a level below the cap (`2 + t`). -/
def PathTied (rd : Reader) (pd : ℕ) (capL flagsL : E) (w w' : QW) : Prop :=
  (w.1 / 2 ^ pd < w'.1 / 2 ^ pd ∧ CapPinned rd pd capL flagsL w') ∨ ∃ t < pd, TiedAt pd t w w'

/-- **A path at the position of the one before it** (`walk_link`'s tie class `pd + 2`): the same
position, leaf digest and siblings, so the same path. -/
def SameAt (w w' : QW) : Prop :=
  w'.1 = w.1 ∧ merkleLeafDigest w'.2.1 = merkleLeafDigest w.2.1 ∧ w'.2.2 = w.2.2

/-! ## `opening_queries` -/

/-- The paths at `n_iters_g = g^N`: `odd + 2N` at level 0, `N` deeper. -/
def oqCount (odd base N : ℕ) : ℕ := if base = 1 then odd + 2 * N else N

/-- Path `k`'s mark, after `odd` paths alone: `0` for the odd first, `g^(k - odd)` for the
iterations' (`x` deeper, `x²` and `x²·g` at level 0). -/
def oqMark (odd k : ℕ) : E := if k < odd then 0 else gen ^ (k - odd)

/-- **`opening_queries`, its paths those of `ws`**, of shape `sh` at a level of `n` queries and cap
depth `cd`, on `[capL, flagsL, eqw, queries, tabs, n_iters_g, odd_g, n_last, zeros]`, the loop's
`N` iterations and `odd ≤ base`: `n_iters_g = g^N`, at level 0 `odd_g = g^odd` (deeper the function
does not read it), `ws` has `oqCount odd base N` paths; for some slots, path `k` opens its slot's
query marked `oqMark odd k` (`PathOpens`, its fold at any challenges whose weights `eqw` holds,
`FoldTabAt`), the first lands on its cap leaf (`CapPinned`) and each later one is tied to the one before
it (`PathTied`) or at its position with its fold (`SameAt`). -/
def MeaningOpeningQueries (sh : OqShape) (cd n N odd : ℕ) (rd : Reader) (ws : List QW) :
    List E → List E → Prop
  | [capL, flagsL, eqw, queries, _, nG, oddG, _, zeros], rets =>
      rets = [] ∧ nG = gen ^ N ∧ N < ordG ∧ (sh.base = 1 → oddG = gen ^ odd) ∧ odd ≤ sh.base ∧
        ws.length = oqCount odd sh.base N ∧
        ∃ slots : List ℕ, slots.length = ws.length ∧
          (0 < ws.length → CapPinned rd sh.pd capL flagsL (ws.getD 0 default)) ∧
          (∀ k < ws.length, PathOpens sh cd n rd queries zeros eqw (oqMark odd k)
            (slots.getD k 0) (ws.getD k default)) ∧
          ∀ k, k + 1 < ws.length →
            PathTied rd sh.pd capL flagsL (ws.getD k default) (ws.getD (k + 1) default) ∨
              SameAt (ws.getD k default) (ws.getD (k + 1) default) ∧
                ∀ alphas : List E, alphas.length = sh.folds → FoldTabAt rd sh.base eqw alphas →
                  qwFold sh.base alphas (ws.getD (k + 1) default) =
                    qwFold sh.base alphas (ws.getD k default)
  | _, _ => False

end
end LeanVM.Guest.B1
