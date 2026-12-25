/-
  LeanVM.Guest.B1.Pcs.FinalAt

  `pcs_final`'s placed statement: the honest words of the final level, its three buffers, and
  what its caller lays out.
-/

module

public import LeanVM.Guest.B1.Pcs.FinalNode
public import LeanVM.Guest.B1.Pcs.FinalComplete
public import LeanVM.Protocol.Pcs.AgreeOwnedHonest

/-!
# `pcs_final`, placed: the statement

`pcs_final(lv, ls, pt, tabs, yi)` keeps three `HeapBuf`s, the final polynomial, its scaled copy and
the query records, and returns two words and no buffer: the statement is `PlacedAt`.

* `FinalHonest`: what an accepted final level read and drew, as its call sees it;
  `FinalHonest.Ok`: the fold rounds run, the final polynomial has `2^Y` words, the query grind
  passes, the openings are at the sampled positions and agree with the polynomial, and the closing
  rounds run.
* `finalPosW`, `finalHsW`: the positions' cells and the scaled copy.
* `FinalTreeKid`: what the statement takes of the level's tree.
* `PcsFinalPlaced H n`: the placed statement, on the caller's words.
-/

namespace LeanVM.Guest.B1.Pcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Core.Value LeanVM.Core.Memory LeanVM.Guest.Memory LeanVM.Guest.Budget
open LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier hiding Layout
open LeanVM.Protocol.Compile (dsObserve challengeOf)
open LeanVM.Guest.B1.Main (Layout MemL RegionL)
open LeanVM.Guest.B1.VerifySub (ptr)
open LeanVM.Guest.B1.Whir (specLanes)
open LeanPcs

@[expose] public noncomputable section

variable {cert : FnId → V → ℕ}

/-! ## The honest words -/

/-- **What an accepted final level read and drew**, as its call sees it: the sponge `S` and the
claim it starts from, its tree's root, the fold rounds' words, their challenges, the claim and the
sponge after them, the final polynomial, the query nonce, the closing rounds' words, their
challenges, their claim and the sponge after them, and its queries' openings in the order they
were sampled. -/
structure FinalHonest where
  S : KeccakState
  claim : E
  root : Digest320
  rounds : List (E × E × E)
  alphas : List E
  claim1 : E
  S1 : KeccakState
  fold : List E
  nn : E
  crounds : List (E × E × E)
  tail : List E
  claimF : E
  S2 : KeccakState
  openings : List LeanPcs.Opening

namespace FinalHonest

variable (H : FinalHonest)

/-- The state the positions are drawn from: the query nonce's permutation, after the final
polynomial. -/
def Q : KeccakState := ((⟨H.S1, []⟩ : Fs).absorbAll H.fold dsObserve).nonceState H.nn

/-- The positions' squeeze `j`. -/
def word (j : ℕ) : E := challengeOf (sqStates H.Q j)

/-- The state after the positions' `sq` squeezes: the sponge the closing rounds start from. -/
def S5 (sq : ℕ) : KeccakState := sqStates H.Q (sq - 1)

/-- Position `k` the squeezes give at a tree of depth `d`: every squeeze gives `192 / d`. -/
def pos (d k : ℕ) : ℕ := qwPosOf d (H.word (k / (192 / d))) (k % (192 / d))

/-- The rows' folds at the level's challenges, a query each. -/
def folds (i : ℕ) : List E :=
  H.openings.map fun o ↦ foldRow (lanesOf (levelBase i) o.leaf) H.alphas

/-- The marks the tree writes: each query's place among the queries sorted by position. -/
def marks : List E :=
  (List.range H.openings.length).map fun s ↦
    gen ^ ((Prover.pcsOpenedQueries H.openings).map (·.2)).idxOf s

/-- **The final level is accepted**, for `2^n` words: its fold rounds run from its sponge and
claim, the final polynomial has `2^Y` words, the query grind passes, its openings are its
queries', at the positions the squeezes give, each row's fold is the polynomial at its position,
the closing rounds run from the sponge the positions' squeezes left, each row has the level's
width, and the opened queries walk to the level's root. -/
structure Ok (n : ℕ) : Prop where
  rounds : H.rounds.length = pcsFold
  run : foldRun (levelFoldGrind n (levelCount n - 1)) H.rounds H.S H.claim =
    some (H.alphas, H.claim1, H.S1)
  fold : H.fold.length = 2 ^ residualVars n
  grind : ((⟨H.S1, []⟩ : Fs).absorbAll H.fold dsObserve).GrindOk Whir.queryGrindingBits H.nn
  queries : H.openings.length = levelQueries n (levelCount n - 1)
  at_pos : ∀ s < levelQueries n (levelCount n - 1),
    (H.openings.getD s default).leafIndex = H.pos (levelDepth n (levelCount n - 1)) s
  check : ∀ s < levelQueries n (levelCount n - 1),
    foldRow (specLanes (levelCount n - 1) (H.openings.getD s default).leaf) H.alphas =
      novelEval H.fold (subspaceAt (residualVars n)
        (K.ofBits (H.pos (levelDepth n (levelCount n - 1)) s)))
  crounds : H.crounds.length = residualVars n
  close : foldRun 0 H.crounds (H.S5 (levelSqueezes n (levelCount n - 1))) H.claim1 =
    some (H.tail, H.claimF, H.S2)
  rows : ∀ o ∈ H.openings,
    o.leaf.length = rowLen (levelBase (levelCount n - 1)) (levelFolds (levelCount n - 1))
  walk : Walk treeHash H.root (levelDepth n (levelCount n - 1))
    ((Prover.pcsOpenedQueries H.openings).map (·.1))

end FinalHonest

/-! ## The level's buffers -/

/-- The positions' cells of the final level of `2^n` words: every squeeze's, as words. -/
def finalPosW (H : FinalHonest) (n : ℕ) : List E :=
  (List.range (levelSqueezes n (levelCount n - 1) *
    (192 / levelDepth n (levelCount n - 1)))).map fun k ↦
      eOfNat (H.pos (levelDepth n (levelCount n - 1)) k)

/-- The final polynomial's scaled copy: each coefficient times its normalizer. -/
def finalHsW (H : FinalHonest) (n : ℕ) : List E :=
  (List.range (2 ^ residualVars n)).map fun c ↦
    H.fold.getD c 0 * ofK (hsNorm (residualVars n) (residualVars n) c)

/-! ## The tree -/

/-- **What the final level's placed statement takes of its tree**: on a layout holding the
tables, the fold challenges at `ptE` and, of the query records at `queriesE`, the queries'
positions, their windows' pointers, their marks and their folds, and each query's windows behind
its pointer, the tree's call is complete, placed, at its shape, popping the level's Merkle hints,
and returns the root's node. -/
def FinalTreeKid (cert : FnId → V → ℕ) (H : FinalHonest) (n : ℕ) : Prop :=
  ∀ (Lin : Layout) (sqE queriesE ptE : ℕ) (winsE : ℕ → ℕ),
    (sqE, expTabAllWords) ∈ Lin → (ptE, H.alphas) ∈ Lin →
    (queriesE, (finalPosW H n).take (levelQueries n (levelCount n - 1))) ∈ Lin →
    (queriesE + qWins,
      (List.range (levelQueries n (levelCount n - 1))).map fun s ↦ ptr (winsE s)) ∈ Lin →
    (queriesE + qMark, H.marks) ∈ Lin →
    (queriesE + qFold, H.folds (levelCount n - 1)) ∈ Lin →
    (∀ s < levelQueries n (levelCount n - 1),
      (winsE s, levelWinsW n (levelCount n - 1)
        (H.pos (levelDepth n (levelCount n - 1)) s)) ∈ Lin) →
    PlacedAt cert fn_idx% «pcs_tree__L0_L5» Lin
      ([ptr queriesE, ptr ptE, ptr sqE * gen ^ winTabAt] ++ treeShapeArgs n (levelCount n - 1))
      (Returns (digestOdd H.root)) (treeShp n (levelCount n - 1))
      (Prover.pcsLevelHints (decide (levelCount n - 1 = 0)) H.openings)

/-! ## The statement -/

/-- **`pcs_final` is complete, placed**, for `2^n` words on the accepted final level `H`. The
caller's words hold: the tables; the level's start (the sponge's pointer, the stream's cursor, the
claim and the root's two scalars); the sponge's cells; the shape's cells it loads (the queries'
count, then the squeezes less two, the grind's bits, the pair, the cap's selector and the
windows'); the stream's words it reads (the fold rounds', the final polynomial, the query nonce
and the closing rounds'); and the challenges it writes at `pt`, the level's then the closing
rounds'. It returns the closing claim and the polynomial at the closing challenges; its tree has
the shape `finalShp n (levelCount n - 1)`, pops the level's Merkle hints and is exact at every
node. -/
def PcsFinalPlaced (cert : FnId → V → ℕ) (H : FinalHonest) (n : ℕ) : Prop :=
  ∀ (lvE lsE ptE sqE fsE curE : ℕ) (Lin : Layout),
    (sqE, expTabAllWords) ∈ Lin →
    (lvE, [ptr fsE, ptr curE, H.claim, (rootScalars H.root).1, (rootScalars H.root).2]) ∈ Lin →
    (fsE, cellsList H.S) ∈ Lin →
    (lsE + lsQ, [gen ^ levelQueries n (levelCount n - 1)]) ∈ Lin →
    (lsE + lsSqz, [gen ^ (levelSqueezes n (levelCount n - 1) - 2),
      gen ^ levelFoldGrind n (levelCount n - 1), gen ^ levelPair n (levelCount n - 1),
      gen ^ (levelCapDepth n (levelCount n - 1) - pcsCapMin),
      gen ^ (levelWindows n (levelCount n - 1) - 1)]) ∈ Lin →
    (curE, foldWords (levelFoldGrind n (levelCount n - 1)) H.rounds ++
      (H.fold ++ [H.nn] ++ foldWords 0 H.crounds)) ∈ Lin →
    (ptE, H.alphas ++ H.tail) ∈ Lin →
    PlacedAt cert fn_idx% «pcs_final» Lin
      [ptr lvE, ptr lsE, ptr ptE, ptr sqE * gen ^ winTabAt, gen ^ (residualVars n - 1)]
      (Returns [H.claimF, multilinearEval H.fold H.tail]) (finalShp n (levelCount n - 1))
      (Prover.pcsLevelHints (decide (levelCount n - 1 = 0)) H.openings)

end
end LeanVM.Guest.B1.Pcs
