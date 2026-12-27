/-
  LeanVM.Guest.B1.LeanPcs.FinalAt

  `lean_pcs_final`'s placed statement: the honest words of the final level and what its caller lays
  out.
-/

module

public import LeanVM.Guest.B1.LeanPcs.FinalComplete
public import LeanVM.Guest.B1.LeanPcs.LevelAt
public import LeanVM.Guest.B1.KeccakGkr.FlatGRBE
public import LeanVM.Protocol.LeanPcs.AgreeOwnedHonest

/-!
# `lean_pcs_final`, placed: the statement

`lean_pcs_final(lv, ls, pt, tabs, yi)` keeps two `HeapBuf`s, the final polynomial and the query
records, and returns two words and no buffer: the statement is `PlacedAt`.

* `FinalHonest`: what an accepted final level read and drew, as its call sees it;
  `FinalHonest.Ok`: the fold rounds run, the final polynomial has `2^Y` words, the query grind
  passes, the openings are at the sampled positions and agree with the polynomial, and the closing
  rounds run.
* `LeanPcsFinalPlaced H n`: the placed statement, on the caller's words.
* `completeAtDTBR_of_fbt`: a function complete at the frame pointer on words that do not depend on
  it, whose result is fixed, is complete placed returning that result and no buffer.
* `CompleteAtFBT.chooseRun`: a callee that returns a pointer to a run it wrote returns it at an
  address that is a function of its frame pointer.
* `FinalSel`: the level's three selectors at a valuation.
-/

namespace LeanVM.Guest.B1.LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Core.Value LeanVM.Core.Memory LeanVM.Guest.Memory LeanVM.Guest.Budget LeanVM.Guest.Count
open LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier hiding Layout
open LeanVM.Protocol.Compile (dsObserve challengeOf)
open LeanVM.Guest.B1.Main (Layout MemL RegionL)
open LeanVM.Guest.B1.VerifySub (ptr)
open LeanVM.Guest.B1.Whir (specLanes)
open _root_.LeanPcs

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

/-- The state after the positions' `sq` squeezes: the sponge the closing rounds start from. -/
def S5 (sq : ℕ) : KeccakState := sqStates H.Q (sq - 1)

/-- **The final level is accepted**, for `2^n` words: its fold rounds run from its sponge and
claim, the final polynomial has `2^Y` words, the query grind passes, its openings are its
queries', at the positions the squeezes give, each row's fold is the polynomial at its position,
the closing rounds run from the sponge the positions' squeezes left, each row has the level's
width, and the opened queries walk to the level's root. -/
structure Ok (n : ℕ) : Prop where
  rounds : H.rounds.length = leanPcsFold
  run : foldRun (levelFoldGrind n (levelCount n - 1)) H.rounds H.S H.claim =
    some (H.alphas, H.claim1, H.S1)
  fold : H.fold.length = 2 ^ residualVars n
  grind : ((⟨H.S1, []⟩ : Fs).absorbAll H.fold dsObserve).GrindOk Whir.queryGrindingBits H.nn
  queries : H.openings.length = levelQueries n (levelCount n - 1)
  at_pos : ∀ s < levelQueries n (levelCount n - 1),
    (H.openings.getD s default).leafIndex = sqPos H.Q (levelDepth n (levelCount n - 1)) s
  check : ∀ s < levelQueries n (levelCount n - 1),
    foldRow (specLanes (levelCount n - 1) (H.openings.getD s default).leaf) H.alphas =
      novelEval H.fold (subspaceAt (residualVars n)
        (K.ofBits (sqPos H.Q (levelDepth n (levelCount n - 1)) s)))
  crounds : H.crounds.length = residualVars n
  close : foldRun 0 H.crounds (H.S5 (levelSqueezes n (levelCount n - 1))) H.claim1 =
    some (H.tail, H.claimF, H.S2)
  rows : ∀ o ∈ H.openings,
    o.leaf.length = rowLen (levelBase (levelCount n - 1)) (levelFolds (levelCount n - 1))
  walk : Walk treeHash H.root (levelDepth n (levelCount n - 1))
    ((Prover.leanPcsOpenedQueries H.openings).map (·.1))

end FinalHonest

/-! ## The statement -/

/-- **`lean_pcs_final` is complete, placed**, for `2^n` words on the accepted final level `H`. The
caller's words hold: the tables; the level's start (the sponge's pointer, the stream's cursor, the
claim and the root's two scalars); the sponge's cells; the shape's cells it loads (the queries'
count, then the squeezes less two, the grind's bits, the pair, the cap's selector and the
windows'); the stream's words it reads (the fold rounds', the final polynomial, the query nonce
and the closing rounds'); and the challenges it writes at `pt`, the level's then the closing
rounds'. It returns the closing claim and the polynomial at the closing challenges; its tree has
the shape `finalShp n (levelCount n - 1)`, pops the level's Merkle hints and is exact at every
node. -/
def LeanPcsFinalPlaced (cert : FnId → V → ℕ) (H : FinalHonest) (n : ℕ) : Prop :=
  ∀ (lvE lsE ptE sqE fsE curE : ℕ) (Lin : Layout),
    (sqE, expTabAllWords) ∈ Lin →
    (lvE, [ptr fsE, ptr curE, H.claim, (rootScalars H.root).1, (rootScalars H.root).2]) ∈ Lin →
    (fsE, cellsList H.S) ∈ Lin →
    (lsE + lsQ, [gen ^ levelQueries n (levelCount n - 1)]) ∈ Lin →
    (lsE + lsSqz, [gen ^ (levelSqueezes n (levelCount n - 1) - 2),
      gen ^ levelFoldGrind n (levelCount n - 1), gen ^ levelPair n (levelCount n - 1),
      gen ^ (levelCapDepth n (levelCount n - 1) - leanPcsCapMin),
      gen ^ (levelWindows n (levelCount n - 1) - 1)]) ∈ Lin →
    (curE, foldWords (levelFoldGrind n (levelCount n - 1)) H.rounds ++
      (H.fold ++ [H.nn] ++ foldWords 0 H.crounds)) ∈ Lin →
    (ptE, H.alphas ++ H.tail) ∈ Lin →
    PlacedAt cert fn_idx% «lean_pcs_final» Lin
      [ptr lvE, ptr lsE, ptr ptE, ptr sqE * gen ^ winTabAt, gen ^ (residualVars n - 1)]
      (Returns [H.claimF, multilinearEval H.fold H.tail]) (finalShp n (levelCount n - 1))
      (Prover.leanPcsLevelHints H.openings)

/-! ## Forms of completeness -/

/-- **Complete at the frame pointer on fixed words, with a fixed result, is complete placed
returning no buffer**: the returned layout joins the function's own, and the trees' predicate is
weakened knowing the tree's name and that it is valid. -/
theorem completeAtDTBR_of_fbt {fs : FnId → ℕ} {cert : FnId → V → ℕ} {κ : ℕ} {f : FnId}
    {Lin : Layout} {args : List E} {Out : ℕ → List E → Layout → Prop}
    {T T' : Reader → Tree → Prop} {B : ℕ} {rets0 : List E}
    (h : CompleteAtFBT fs cert κ f (fun _ ↦ Lin) args Out T B)
    (hO : ∀ fp rets L, Out fp rets L → rets = rets0)
    (hT : ∀ rd t rets, t.name = f → t.Valid coreProgram rd args rets → T rd t → T' rd t) :
    CompleteAtDTBR fs cert κ f Lin args (Returns rets0) T' B := fun fp ↦ by
  obtain ⟨n, Lown, rets, Lout, hn, ho, hw, hd, hr⟩ := h fp
  refine ⟨n, Lout ++ Lown, rets, [], hn, ⟨hO fp rets Lout ho, rfl⟩, hw, hd, fun rd hl hm ↦ ?_⟩
  obtain ⟨t, ⟨h1, h2, h3, h4, h5, h6, -⟩, hTt⟩ := hr rd hl hm
  exact ⟨t, ⟨h1, h2, h3, h4, h5, h6, fun i hi ↦ by
    obtain ⟨q, hq, -⟩ := hi
    exact absurd hq List.not_mem_nil⟩, hT rd t rets h1 h2 hTt⟩

/-- **A callee on fixed words that returns a pointer to a run it wrote** (`RunOut`) returns it at
an address that is a function of its frame pointer. -/
theorem CompleteAtFBT.chooseRun {fs : FnId → ℕ} {cert : FnId → V → ℕ} {κ : ℕ} {f : FnId}
    {Lin : Layout} {args : List E} {S : KeccakState} {pre post : List E}
    {T : Reader → Tree → Prop} {B : ℕ}
    (h : CompleteAtFBT fs cert κ f (fun _ ↦ Lin) args (fun _ ↦ RunOut S pre post) T B) :
    ∃ q : ℕ → ℕ, CompleteAtFBT fs cert κ f (fun _ ↦ Lin) args
      (fun fp rets L ↦ rets = pre ++ ofK (addressOfIndex (q fp)) :: post ∧
        L = [(q fp, cellsList S)]) T B := by
  unfold CompleteAtFBT at h
  choose n Lown rets Lout hn ho hw hd hr using h
  have ho' : ∀ fp, ∃ q, rets fp = pre ++ ofK (addressOfIndex q) :: post ∧
      Lout fp = [(q, cellsList S)] := ho
  choose q hq1 hq2 using ho'
  exact ⟨q, fun fp ↦ ⟨n fp, Lown fp, rets fp, Lout fp, hn fp, ⟨hq1 fp, hq2 fp⟩, hw fp, hd fp,
    hr fp⟩⟩

/-! ## The level's selectors -/

/-- **The level's selectors at a valuation**: the grind's bits, the final polynomial's selector
and the pair, each in the exponent. -/
def FinalSel (n : ℕ) (σ : Val) : Prop :=
  logG (σ (.n FinalV.grind)) = levelFoldGrind n (levelCount n - 1) ∧
    logG (σ (.n FinalV.yrsel)) = residualVars n - 1 ∧
    logG (σ (.n FinalV.pair)) = levelPair n (levelCount n - 1)

end
end LeanVM.Guest.B1.LeanPcs
