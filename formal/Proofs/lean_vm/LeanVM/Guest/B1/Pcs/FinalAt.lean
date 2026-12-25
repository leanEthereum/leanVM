/-
  LeanVM.Guest.B1.Pcs.FinalAt

  `pcs_final`'s placed statement: the honest words of the final level, its three buffers, what
  its caller lays out, and the statement from the node at its honest valuation.
-/

module

public import LeanVM.Guest.B1.Pcs.FinalNode
public import LeanVM.Guest.B1.Pcs.FinalComplete
public import LeanVM.Guest.B1.Pcs.LevelAt
public import LeanVM.Guest.B1.KeccakGkr.FlatGRBE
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
* `PcsFinalPlaced H n`: the placed statement, on the caller's words.
* `completeAtDTBR_of_fbt`: a function complete at the frame pointer on words that do not depend on
  it, whose result is fixed, is complete placed returning that result and no buffer.
* `CompleteAtDTBR.chooseRun`: a callee that returns a pointer to a run it wrote returns it at an
  address that is a function of its frame pointer.
* `finalKid_of_placedAt`: a callee placed at callee `j`'s shape and pops is complete at the frame
  pointer by trees of `FinalKidT`.
* `FinalSel`: the level's three selectors at a valuation.
* **`pcs_final_placed_of_node`**: `PcsFinalPlaced H n` from the node at a valuation whose
  dispatches are in range, at the level's selectors, its path's events exact and its callees'
  trees of `FinalKidT`, within the words of `finalShp`.
-/

namespace LeanVM.Guest.B1.Pcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Core.Value LeanVM.Core.Memory LeanVM.Guest.Memory LeanVM.Guest.Budget LeanVM.Guest.Count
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

/-- **A callee that returns a pointer to a run it wrote** (`RunOut`) returns it at an address that
is a function of its frame pointer. -/
theorem CompleteAtDTBR.chooseRun {fs : FnId → ℕ} {cert : FnId → V → ℕ} {κ : ℕ} {f : FnId}
    {Lin : Layout} {args : List E} {S : KeccakState} {pre post : List E}
    {T : Reader → Tree → Prop} {B : ℕ}
    (h : CompleteAtDTBR fs cert κ f Lin args (RunOut S pre post) T B) :
    ∃ q : ℕ → ℕ, CompleteAtFBT fs cert κ f (fun _ ↦ Lin) args
      (fun fp rets L ↦ rets = pre ++ ofK (addressOfIndex (q fp)) :: post ∧
        L = [(q fp, cellsList S)]) T B := by
  unfold CompleteAtDTBR at h
  choose n Lown rets Lout hn ho hw hd hr using h
  unfold RunOut at ho
  choose q hq1 hq2 using ho
  exact ⟨q, fun fp ↦ ⟨n fp, Lown fp, rets fp, Lout fp, hn fp, ⟨hq1 fp, hq2 fp⟩, hw fp, hd fp,
    hr fp⟩⟩

/-- **A placed callee is callee `j` of `pcs_final`**: complete at the frame pointer by trees of
`FinalKidT`, from its placed lemma at callee `j`'s shape and pops. -/
theorem finalKid_of_placedAt {openings : List LeanPcs.Opening} {n j : ℕ} {Lin : Layout}
    {args : List E} {Out : List E → Layout → Prop}
    (h : PlacedAt cert ((finalKidNames n).getD j 0) Lin args Out ((finalKidShps n).getD j (.skip 0))
      ((finalKidPops n openings).getD j [])) :
    ∃ v, ((finalKidShps n).getD j (.skip 0)).eval true wcertOf LeanVM.Guest.Deployed.fs = some v ∧
      CompleteAtFBT LeanVM.Guest.Deployed.fs cert 16 ((finalKidNames n).getD j 0)
        (fun _ ↦ Lin) args (fun _ ↦ Out) (FinalKidT openings n) v := by
  obtain ⟨v, hv, hc⟩ := h
  exact ⟨v, hv, CompleteAtFBT.monoN (fun fp ↦ hc fp) fun _ _ _ hn _ hp ↦ ⟨j, hn, hp⟩⟩

/-! ## The statement from the node -/

/-- **The level's selectors at a valuation**: the grind's bits at the value `8`, the final
polynomial's selector at `4` and the pair at `10`, each in the exponent. -/
def FinalSel (n : ℕ) (σ : Val) : Prop :=
  logG (σ (.n 8)) = levelFoldGrind n (levelCount n - 1) ∧
    logG (σ (.n 4)) = residualVars n - 1 ∧ logG (σ (.n 10)) = levelPair n (levelCount n - 1)

/-- **`pcs_final` is complete, placed, from its node**: for `2^n` words, where its callees'
functions are distinct and `v` is the words of `finalShp`, if on the caller's words the function
is complete at the frame pointer within `v`, returning the closing claim and the polynomial at the
closing challenges, by the node at a valuation whose dispatches are in range, at the level's
selectors, its path's events exact and its callees' trees of `FinalKidT`, then
`PcsFinalPlaced H n`. -/
theorem pcs_final_placed_of_node {n : ℕ} (H : FinalHonest) (hnd : (finalKidNames n).Nodup) {v : ℕ}
    (hv : (finalShp n (levelCount n - 1)).eval true wcertOf LeanVM.Guest.Deployed.fs = some v)
    (hnode : ∀ (lvE lsE ptE sqE fsE curE : ℕ) (Lin : Layout),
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
      CompleteAtFBT LeanVM.Guest.Deployed.fs cert 16 fn_idx% «pcs_final»
        (fun _ ↦ Lin)
        [ptr lvE, ptr lsE, ptr ptE, ptr sqE * gen ^ winTabAt, gen ^ (residualVars n - 1)]
        (fun _ rets _ ↦ rets = [H.claimF, multilinearEval H.fold H.tail])
        (fun rd t ↦ ∃ σ ks bufs, t = .node fn_idx% «pcs_final» σ bufs ks ∧
          (∀ s ∈ finalFlat, DispOk σ s) ∧ (∀ e ∈ finalFlat.flatMap (flEvs σ), e.Exact rd σ) ∧
          FinalSel n σ ∧
          KidsT (flatCalls finalFlat σ) (List.replicate 8 (FinalKidT H.openings n rd)) ks) v) :
    PcsFinalPlaced cert H n := by
  intro lvE lsE ptE sqE fsE curE Lin hsq hlv hfs hlsq hls hcur hpt
  refine ⟨v, hv, completeAtDTBR_of_fbt
    (hnode lvE lsE ptE sqE fsE curE Lin hsq hlv hfs hlsq hls hcur hpt) (fun _ _ _ h ↦ h)
    fun rd t rets hn hval hT ↦ ?_⟩
  obtain ⟨σ, ks, bufs, rfl, hdo, hex, ⟨h8, h4, h10⟩, hK⟩ := hT
  exact finalNode_placedT H.openings hnd hval hdo hex h8 h4 h10 hK

end
end LeanVM.Guest.B1.Pcs
