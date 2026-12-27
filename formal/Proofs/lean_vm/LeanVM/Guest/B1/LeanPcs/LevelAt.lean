/-
  LeanVM.Guest.B1.LeanPcs.LevelAt

  `lean_pcs_level`'s placed statement: the honest words of a level before the final one, where its
  buffers and its sponge's run lie, and what its caller lays out.
-/

module

public import LeanVM.Guest.B1.LeanPcs.Placed
public import LeanVM.Guest.B1.LeanPcs.LevelComplete
public import LeanVM.Guest.B1.LeanPcs.RoundsPlaced
public import LeanVM.Guest.B1.Place.SqAtE
public import LeanVM.Protocol.LeanPcs.AgreeOwnedHonest
public import LeanVM.Guest.B1.Common.Layout
public import LeanVM.Guest.B1.KeccakGkr.LoopRuns

/-!
# `lean_pcs_level`, placed: the statement

`lean_pcs_level(lv, ls, pt, tabs)` keeps two `HeapBuf`s, the out-of-domain point and the query records,
and three permutations' runs in its frame. It stores the pointers to the buffers and to the last
run in the record its caller owns, so the words its caller lays out depend on where its frame lies:
the statement is `PlacedAtF`.

* `levelOodAt`, `levelQueriesAt`, `levelFsAt`: the out-of-domain point's buffer, the query
  records' buffer and the run of `λ`'s permutation, the level entered at `fp`.
* `sqWord`, `sqPos`, `levelPosW`, `levelFoldsW`, `levelMarksW`: the words and the positions a
  state's squeezes give, the positions' cells, the rows' folds and the marks, at any level.
* `LevelHonest`: what an accepted level read and drew, as its call sees it; `LevelHonest.Ok`: the
  fold rounds run, the next root's second scalar is two limbs, the query grind passes and the
  openings are at the sampled positions.
* `levelQueriesW`: the query records' buffer: the positions, the windows' pointers, the marks and
  the folds, each from its offset, zero between.
* `levelQueriesW_pos`, `levelQueriesW_wins`, `levelQueriesW_marks`, `levelQueriesW_folds`: the
  buffer's word at an index of each region; `levelQueriesW_subs`, `length_levelQueriesW`: the
  four regions as slices of the buffer, and its length, where the first three fit.
* `LevelOut`: what the call hands back: no word, and its two buffers then the run of `λ`'s
  permutation.
* `LevelTreeKid`: what a level's statement, final or not, takes of its tree.
* `LeanPcsLevelPlaced n i H`: the placed statement, on the caller's words.
-/

namespace LeanVM.Guest.B1.LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.B1 LeanVM.Guest.Memory
open LeanVM.Core.Value LeanVM.Core.Memory LeanVM.Guest.Budget
open LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier hiding Layout
open LeanVM.Protocol.Compile (dsObserve dsPowNonce challengeOf)
open LeanVM.Guest.B1.Main (Layout MemL RegionL)
open LeanVM.Guest.B1.VerifySub (ptr)
open LeanVM.Guest.B1.Whir (zeroOf)
open _root_.LeanPcs

@[expose] public noncomputable section

variable {cert : FnId → V → ℕ}

/-! ## Where the level's own words lie -/

/-- The out-of-domain point's buffer, `lean_pcs_level` entered at `fp`: its first `HeapBuf`, after its
frame. -/
def levelOodAt (i fp : ℕ) : ℕ := fp + LeanVM.Guest.Deployed.fs (levelFn i)

/-- The query records' buffer: its second `HeapBuf`, after the out-of-domain point's. -/
def levelQueriesAt (i fp : ℕ) : ℕ := levelOodAt i fp + (leanPcsMuMin + leanPcsMus)

/-- The run of the next root's permutation, in the frame. -/
def levelRootRunAt (cert : FnId → V → ℕ) (i fp : ℕ) : ℕ :=
  fp + cert (levelFn i) (.n LevelV.sz)

/-- The run of the query grind's permutation, in the frame. -/
def levelQueryRunAt (cert : FnId → V → ℕ) (i fp : ℕ) : ℕ :=
  fp + cert (levelFn i) (.n LevelV.sq)

/-- The run of `λ`'s permutation, in the frame: the sponge the next level starts from. -/
def levelFsAt (cert : FnId → V → ℕ) (i fp : ℕ) : ℕ :=
  fp + cert (levelFn i) (.n LevelV.sl)

/-! ## The queries' words

What a level, final or not, draws and writes for its queries, by the state `Q` its positions are
drawn from, its fold challenges and its openings. -/

/-- The positions' squeeze `j`, from the state `Q`. -/
def sqWord (Q : KeccakState) (j : ℕ) : E := challengeOf (sqStates Q j)

/-- Position `k` the squeezes from `Q` give at a tree of depth `d`: every squeeze gives
`192 / d`. -/
def sqPos (Q : KeccakState) (d k : ℕ) : ℕ := qwPosOf d (sqWord Q (k / (192 / d))) (k % (192 / d))

/-- The positions' cells of level `i` of `2^n` words: every squeeze's, as words. -/
def levelPosW (Q : KeccakState) (n i : ℕ) : List E :=
  (List.range (levelSqueezes n i * (192 / levelDepth n i))).map fun k ↦
    eOfNat (sqPos Q (levelDepth n i) k)

/-- The rows' folds at level `i`'s challenges, a query each. -/
def levelFoldsW (i : ℕ) (alphas : List E) (openings : List LeanPcs.Opening) : List E :=
  openings.map fun o ↦ foldRow (lanesOf (levelBase i) o.leaf) alphas

/-- The marks the tree writes: each query's place among the queries sorted by position. -/
def levelMarksW (openings : List LeanPcs.Opening) : List E :=
  (List.range openings.length).map fun s ↦
    gen ^ ((Prover.leanPcsOpenedQueries openings).map (·.2)).idxOf s

/-! ## The honest words -/

/-- **What an accepted level before the final one read and drew**, as its call sees it: the sponge
`S` and the claim it starts from, its tree's root, the fold rounds' words, their challenges, the
claim and the sponge after them, the next root's two scalars, the out-of-domain value, the query
nonce, and its queries' openings in the order they were sampled. -/
structure LevelHonest where
  S : KeccakState
  claim : E
  root : Digest320
  rounds : List (E × E × E)
  alphas : List E
  claim1 : E
  S1 : KeccakState
  x0 : E
  x1 : E
  y0 : E
  nn : E
  openings : List LeanPcs.Opening

namespace LevelHonest

variable (H : LevelHonest)

/-- The state the out-of-domain point is drawn from. -/
abbrev S2 : KeccakState := rootState H.S1 H.x0 H.x1

/-- The out-of-domain point of a level that leaves `mu` variables. -/
def oodW (mu : ℕ) : List E :=
  challengeOf H.S2 :: ((⟨H.S2, []⟩ : Fs).squeezeN (mu - 1)).1

/-- The state after the out-of-domain point. -/
def S3 (mu : ℕ) : KeccakState := ((⟨H.S2, []⟩ : Fs).squeezeN (mu - 1)).2.state

/-- The state the positions are drawn from. -/
def Q (mu : ℕ) : KeccakState := queryState (H.S3 mu) H.y0 H.nn

/-- The state after the positions' `sq` squeezes. -/
def S5 (mu sq : ℕ) : KeccakState := sqStates (H.Q mu) (sq - 1)

/-- The state `λ` is drawn from: the sponge the next level starts from. -/
def S6 (mu sq : ℕ) : KeccakState := lamState (H.S5 mu sq)

/-- The level's batching challenge. -/
def lam (mu sq : ℕ) : E := challengeOf (H.S6 mu sq)

/-- The word the level stores as `λ`'s inverse: the inverse of `λ` plus its zero flag. -/
def lamInv (mu sq : ℕ) : E := (H.lam mu sq + zeroOf (H.lam mu sq))⁻¹

/-- **The level is accepted**, at level `i` of `2^n` words: its fold rounds run from its sponge and
claim, the next root's second scalar has two limbs, the query grind passes, its openings are its
queries', at the positions the squeezes give, each row has the level's width, and the opened
queries walk to the level's root. -/
structure Ok (n i : ℕ) : Prop where
  rounds : H.rounds.length = levelFold i
  run : foldRun (levelFoldGrind n i) H.rounds H.S H.claim = some (H.alphas, H.claim1, H.S1)
  x1 : H.x1.limb 2 = 0
  grind : ((⟨H.S3 (levelVars n i), []⟩ : Fs).absorb H.y0 dsObserve).GrindOk
    Whir.queryGrindingBits H.nn
  queries : H.openings.length = levelQueries n i
  at_pos : ∀ s < levelQueries n i,
    (H.openings.getD s default).leafIndex = sqPos (H.Q (levelVars n i)) (levelDepth n i) s
  rows : ∀ o ∈ H.openings, o.leaf.length = rowLen (levelBase i) (levelFolds i)
  walk : Walk treeHash H.root (levelDepth n i) ((Prover.leanPcsOpenedQueries H.openings).map (·.1))

end LevelHonest

/-! ## The level's buffers -/

/-- **The query records' buffer**: the positions from `0`, the windows' pointers from `qWins`, the
marks from `qMark` and the folds from `qFold`, zero between. -/
def levelQueriesW (pos wins marks folds : List E) : List E :=
  pos ++ List.replicate (qWins - pos.length) 0 ++
    (wins ++ List.replicate (qMark - qWins - wins.length) 0) ++
    (marks ++ List.replicate (qFold - qMark - marks.length) 0) ++ folds

private theorem pad_length {l : List E} {m : ℕ} (h : l.length ≤ m) :
    (l ++ List.replicate (m - l.length) (0 : E)).length = m := by
  rw [List.length_append, List.length_replicate]
  omega

/-- The buffer's word at a position's index. -/
theorem levelQueriesW_pos (pos wins marks folds : List E) {k : ℕ} (hk : k < pos.length) :
    (levelQueriesW pos wins marks folds)[k]? = pos[k]? := by
  unfold levelQueriesW
  rw [List.getElem?_append_left (by simp only [List.length_append]; omega),
    List.getElem?_append_left (by simp only [List.length_append]; omega),
    List.getElem?_append_left (by simp only [List.length_append]; omega),
    List.getElem?_append_left hk]

/-- The buffer's word at a windows' pointer's index. -/
theorem levelQueriesW_wins (pos wins marks folds : List E) (hp : pos.length ≤ qWins) {k : ℕ}
    (hk : k < wins.length) : (levelQueriesW pos wins marks folds)[qWins + k]? = wins[k]? := by
  have hP := pad_length hp
  unfold levelQueriesW
  rw [List.getElem?_append_left
      (by rw [List.length_append, List.length_append, hP]; simp only [List.length_append]; omega),
    List.getElem?_append_left
        (by rw [List.length_append, hP]; simp only [List.length_append]; omega),
    List.getElem?_append_right (by rw [hP]; omega), hP, Nat.add_sub_cancel_left,
    List.getElem?_append_left hk]

/-- The buffer's word at a mark's index. -/
theorem levelQueriesW_marks (pos wins marks folds : List E) (hp : pos.length ≤ qWins)
    (hw : wins.length ≤ qMark - qWins) (hqm : qWins ≤ qMark) {k : ℕ} (hk : k < marks.length) :
    (levelQueriesW pos wins marks folds)[qMark + k]? = marks[k]? := by
  have hP := pad_length hp
  have hW := pad_length hw
  have hPW : ((pos ++ List.replicate (qWins - pos.length) (0 : E)) ++
      (wins ++ List.replicate (qMark - qWins - wins.length) 0)).length = qMark := by
    rw [List.length_append, hP, hW]
    omega
  unfold levelQueriesW
  rw [List.getElem?_append_left
      (by rw [List.length_append, hPW]; simp only [List.length_append]; omega),
    List.getElem?_append_right (by rw [hPW]; omega), hPW, Nat.add_sub_cancel_left,
    List.getElem?_append_left hk]

/-- The buffer's word at a fold's index. -/
theorem levelQueriesW_folds (pos wins marks folds : List E) (hp : pos.length ≤ qWins)
    (hw : wins.length ≤ qMark - qWins) (hm : marks.length ≤ qFold - qMark) (hqm : qWins ≤ qMark)
    (hmf : qMark ≤ qFold) (k : ℕ) :
    (levelQueriesW pos wins marks folds)[qFold + k]? = folds[k]? := by
  have hP := pad_length hp
  have hW := pad_length hw
  have hM := pad_length hm
  have hAll : (((pos ++ List.replicate (qWins - pos.length) (0 : E)) ++
      (wins ++ List.replicate (qMark - qWins - wins.length) 0)) ++
      (marks ++ List.replicate (qFold - qMark - marks.length) 0)).length = qFold := by
    rw [List.length_append, List.length_append, hP, hW, hM]
    omega
  unfold levelQueriesW
  rw [List.getElem?_append_right (by rw [hAll]; omega), hAll, Nat.add_sub_cancel_left]

/-- **The runs inside the buffer**, where each of its first three regions fits `qWins` words: the
positions from `0`, the windows' pointers from `qWins`, the marks from `qMark` and the folds from
`qFold`. -/
theorem levelQueriesW_subs {pos wins marks folds : List E} (hp : pos.length ≤ qWins)
    (hw : wins.length ≤ qWins) (hm : marks.length ≤ qWins) :
    SubAt (levelQueriesW pos wins marks folds) 0 pos ∧
    SubAt (levelQueriesW pos wins marks folds) qWins wins ∧
    SubAt (levelQueriesW pos wins marks folds) qMark marks ∧
    SubAt (levelQueriesW pos wins marks folds) qFold folds := by
  have c1 : qWins + qWins ≤ qMark := by decide
  have c2 : qMark + qWins ≤ qFold := by decide
  have hw' : wins.length ≤ qMark - qWins := by omega
  have hm' : marks.length ≤ qFold - qMark := by omega
  refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_, fun j hj ↦ ?_, fun j hj ↦ ?_⟩
  · rw [Nat.zero_add, levelQueriesW_pos _ _ _ _ hj]
    exact List.getElem?_eq_getElem hj
  · rw [levelQueriesW_wins _ _ _ _ hp hj]
    exact List.getElem?_eq_getElem hj
  · rw [levelQueriesW_marks _ _ _ _ hp hw' (by omega) hj]
    exact List.getElem?_eq_getElem hj
  · rw [levelQueriesW_folds _ _ _ _ hp hw' hm' (by omega) (by omega)]
    exact List.getElem?_eq_getElem hj

/-- The buffer's length, where each of its first three regions fits `qWins` words. -/
theorem length_levelQueriesW {pos wins marks folds : List E} (hp : pos.length ≤ qWins)
    (hw : wins.length ≤ qWins) (hm : marks.length ≤ qWins) :
    (levelQueriesW pos wins marks folds).length = qFold + folds.length := by
  have c1 : qWins + qWins ≤ qMark := by decide
  have c2 : qMark + qWins ≤ qFold := by decide
  simp only [levelQueriesW, List.length_append, List.length_replicate]
  omega

/-- **What `lean_pcs_level` hands back**, entered at `fp`: no word, and of its own block the
out-of-domain point's buffer, the query records' buffer, whose windows' pointers `wins` name runs
of its positions' decoders, and the run of `λ`'s permutation. -/
def LevelOut (cert : FnId → V → ℕ) (H : LevelHonest) (n i : ℕ) : ℕ → List E → Layout → Prop := fun fp rets Lout ↦
  rets = [] ∧ ∃ wins : List E, wins.length = levelSqueezes n i * (192 / levelDepth n i) ∧
    Lout = [(levelOodAt i fp, H.oodW (levelVars n i)),
      (levelQueriesAt i fp, levelQueriesW (levelPosW (H.Q (levelVars n i)) n i) wins
        (levelMarksW H.openings) (levelFoldsW i H.alphas H.openings)),
      (levelFsAt cert i fp, cellsList (H.S6 (levelVars n i) (levelSqueezes n i)))]

/-! ## The tree -/

/-- A position's windows' words at level `i` of `2^n` words. -/
def levelWinsW (n i q : ℕ) : List E :=
  (List.range (qwN (levelDepth n i) (levelCapDepth n i))).map fun k ↦
    gen ^ qwVal (levelDepth n i) (levelCapDepth n i) q k

/-- **What a level's placed statement takes of its tree**, at level `i` of `2^n` words, final or not, on its openings at the positions `pos`, its fold challenges and its root: on a layout holding the tables, the fold challenges at `ptE` and, of the query records at `queriesE`, the queries' windows' pointers, their marks and their folds, and each query's windows behind its pointer, the tree's call is complete, placed, at its shape, popping the level's Merkle hints, and returns the root's node. -/
def LevelTreeKid (cert : FnId → V → ℕ) (n i : ℕ) (openings : List LeanPcs.Opening)
    (alphas : List E) (root : Digest320) (pos : ℕ → ℕ) : Prop :=
  ∀ (Lin : Layout) (sqE queriesE ptE : ℕ) (winsE : ℕ → ℕ),
    (sqE, expTabAllWords) ∈ Lin → (ptE, alphas) ∈ Lin →
    (queriesE + qWins, (List.range (levelQueries n i)).map fun s ↦ ptr (winsE s)) ∈ Lin →
    (queriesE + qMark, levelMarksW openings) ∈ Lin →
    (queriesE + qFold, levelFoldsW i alphas openings) ∈ Lin →
    (∀ s < levelQueries n i, (winsE s, levelWinsW n i (pos s)) ∈ Lin) →
    PlacedAt cert (treeFn i) Lin
      ([ptr queriesE, ptr ptE, ptr sqE * gen ^ winTabAt] ++ treeShapeArgs n i)
      (Returns (digestOdd root)) (treeShp n i) (Prover.leanPcsLevelHints openings)

/-! ## The statement -/

/-- **`lean_pcs_level` is complete, placed**, at level `i` of `2^n` words on the accepted level `H`.
The caller's words, the level entered at `fp`, hold: the tables; the level's start (the sponge's
pointer, the stream's cursor, the claim and the root's two scalars); its glue cells (the pointers
to its two buffers, `λ`, its inverse and the scale); the next level's start (the pointer to `λ`'s
permutation's run, the cursor past the level's words, the claim plus `λ` times the out-of-domain
value, the next root's scalars); the shape's cells it loads; the sponge's cells; the stream's
words it reads; and the fold challenges it writes at `pt`. Its tree has the shape `levelShp n i`,
pops the level's Merkle hints and is exact at every node. -/
def LeanPcsLevelPlaced (cert : FnId → V → ℕ) (H : LevelHonest) (n i : ℕ) : Prop :=
  ∀ (lvE lsE ptE sqE fsE curE : ℕ) (Lin : ℕ → Layout),
    (∀ fp, (sqE, expTabAllWords) ∈ Lin fp) →
    (∀ fp, (lvE, [ptr fsE, ptr curE, H.claim, (rootScalars H.root).1,
      (rootScalars H.root).2]) ∈ Lin fp) →
    (∀ fp, (lvE + lvQueries, [ptr (levelQueriesAt i fp),
      H.lam (levelVars n i) (levelSqueezes n i), H.lamInv (levelVars n i) (levelSqueezes n i),
      H.lam (levelVars n i) (levelSqueezes n i) * H.lam (levelVars n i) (levelSqueezes n i) *
        H.lam (levelVars n i) (levelSqueezes n i) ^ levelQueries n i,
      ptr (levelOodAt i fp)]) ∈ Lin fp) →
    (∀ fp, (lvE + leanPcsLv, [ptr (levelFsAt cert i fp),
      ptr (curE + roundLen (levelFoldGrind n i) * levelFold i + 4),
      H.claim1 + H.lam (levelVars n i) (levelSqueezes n i) * H.y0, H.x0, H.x1]) ∈ Lin fp) →
    (∀ fp, (lsE + lsQ, [gen ^ levelQueries n i]) ∈ Lin fp) →
    (∀ fp, (lsE + lsSqz, [gen ^ (levelSqueezes n i - 2), gen ^ levelFoldGrind n i,
      gen ^ levelPair n i, gen ^ (levelCapDepth n i - leanPcsCapMin),
      gen ^ (levelWindows n i - 1)]) ∈ Lin fp) →
    (∀ fp, (lsE + lsMusel, [gen ^ (levelVars n i - leanPcsMuMin), gen ^ levelVars n i]) ∈ Lin fp) →
    (∀ fp, (fsE, cellsList H.S) ∈ Lin fp) →
    (∀ fp, (curE, foldWords (levelFoldGrind n i) H.rounds ++ [H.x0, H.x1, H.y0, H.nn]) ∈
      Lin fp) →
    (∀ fp, (ptE, H.alphas) ∈ Lin fp) →
    PlacedAtF cert (levelFn i) Lin [ptr lvE, ptr lsE, ptr ptE, ptr sqE * gen ^ winTabAt]
      (LevelOut cert H n i) (levelShp n i) (Prover.leanPcsLevelHints H.openings)

end
end LeanVM.Guest.B1.LeanPcs
