/-
  LeanVM.Guest.B1.Pcs.OpenChainC

  The levels of an accepted leanPCS opening, read off the verifier's run: each level's honest words,
  chained, and the terminal's equation on the guest's words.
-/

module

public import LeanVM.Guest.B1.Pcs.StepInv
public import LeanVM.Guest.B1.Pcs.LevelAt
public import LeanVM.Guest.B1.Pcs.FinalAt
public import LeanVM.Guest.B1.Pcs.OpenChain
public import LeanVM.Guest.B1.Pcs.Level
public import LeanVM.Guest.Pcs.Streams
public import LeanVM.Guest.Pcs.ReadAgrees
import LeanVM.Guest.Pcs.Ties
import LeanVM.Guest.B1.Common.Run
import LeanVM.Protocol.Compile.Prog
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The levels of an accepted opening

`OpenChain.lean` joins the levels' runs into a run of the whole opening. This module goes the other
way, with no reference to the guest's code or to a memory: the verifier's typed run of an accepted
opening is read level by level (`StepInv.lean`), and each level's words are put in the form its
placed statement takes (`LevelHonest`, `FinalHonest`).

* `sqStates_squeezeN`, `sqSample_sqStates`: the positions' squeezes as the guest's states;
* `LevelHonest.words`, `LevelHonest.data`, `FinalHonest.words`, `FinalHonest.data`: a level's
  scalars, and what it read and drew as the roles' records;
* **`level_inv`**, **`final_inv`**: an accepted run of a level's step, from a sponge the guest
  carries and any claim of the guest's, is an accepted level (`LevelHonest.Ok`, `FinalHonest.Ok`)
  whose words and openings head the stream and the phases;
* `ChainC n i S g root Hs F`: the levels `Hs` from level `i` and the final level `F` are accepted,
  each from the sponge, the claim and the root the one before leaves;
* **`levels_inv`**: an accepted run of the levels from level `i` is a chain, with the end's inner
  weight and target as `OpenChain.lean`'s sums over it;
* **`open_inv`**: an opening the honest prover reads is a chain from the claim's seed, the scalars
  and the openings read its levels', with the terminal's equation on the guest's words and
  agreeing phases;
* `streamLen`, `ChainC.stream_le`: the scalars read fit the guest's `PCS_STREAM_CAP`;
* `LevelHonest.folds_fn`: a level's folds are a function of its positions, where its openings
  agree.
-/

@[expose] public section

namespace LeanVM.Guest.B1.Pcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Guest.Memory LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier
open LeanVM.Protocol.Compile (Bytes Proof VerifierProgram Sponge dsObserve dsPowNonce challengeOf)
open LeanVM.Guest.B1.Whir (levelBatched specLanes oodPt oodQ sqPositions sqSample sqCount
  fs_of_pend squeezeN_pend squeezeN_length)
open LeanPcs

/-! ## The squeezes -/

/-- The sponge after `t` squeezes from a state is the guest's `t`-th state, nothing waiting. -/
theorem sqStates_squeezeN : ∀ (t : ℕ) (S : KeccakState),
    ((⟨S, []⟩ : Fs).squeezeN t).2 = ⟨sqStates S t, []⟩
  | 0, _ => rfl
  | t + 1, S => by
    rw [Fs.squeezeN_succ]
    show ((⟨(⟨S, []⟩ : Fs).perm, []⟩ : Fs).squeezeN t).2 = _
    rw [sqStates_squeezeN t, sqStates_succ']

/-- The positions' samples from a state's challenge are its squeezes' states' challenges. -/
theorem sqSample_sqStates (Q : KeccakState) : ∀ j, sqSample (challengeOf Q) Q j =
    challengeOf (sqStates Q j)
  | 0 => rfl
  | t + 1 => by
    rw [sqSample, ite_eq_right (Nat.succ_ne_zero t), Nat.add_sub_cancel, sqStates_squeezeN]
    rfl

/-- The out-of-domain point from a state: the next root's permutation's challenge, then its
squeezes. -/
private theorem oodPt_root (S : KeccakState) (x0 x1 : E) (m : ℕ) :
    oodPt ⟨S, []⟩ x0 x1 (m + 1) =
      (challengeOf (rootState S x0 x1) :: ((⟨rootState S x0 x1, []⟩ : Fs).squeezeN m).1,
        ((⟨rootState S x0 x1, []⟩ : Fs).squeezeN m).2) := by
  have h : (⟨S, []⟩ : Fs).absorbAll [x0, x1] dsObserve =
      ⟨S, [(x0, dsObserve), (x1, dsObserve)]⟩ := by
    simp [Fs.absorbAll, Fs.absorb, Compile.rateScalars]
  rw [oodPt, h]
  rfl

/-- An accepted run of a sequence: its first part's, then the rest's. -/
private theorem runPcs_bind {α β : Type} {p : VerifierProgram α} {f : α → VerifierProgram β}
    {st : LeanPcs.TypedState} {r : β × LeanPcs.TypedState} (h : runPcs (p.bind f) st = some r) :
    ∃ a st1, runPcs p st = some (a, st1) ∧ runPcs (f a) st1 = some r := by
  have h' := h
  simp only [runPcs] at h'
  rw [LeanPcs.runTyped_bind] at h'
  rcases hp : LeanPcs.runTyped (m := Id) (shake256_320With (M := Id) keccakF1600) keccakF1600 p
      st with _ | ⟨a, st1⟩
  · rw [hp] at h'
    exact absurd (show (none : Option (β × LeanPcs.TypedState)) = some r from h') (by simp)
  · rw [hp] at h'
    exact ⟨a, st1, hp, h'⟩

/-! ## A level's words -/

/-- **The scalars a level before the final one reads**: its fold rounds' words, the next root's two
scalars, the out-of-domain value and the query nonce. -/
def LevelHonest.words (H : LevelHonest) (n i : ℕ) : List E :=
  foldWords (levelFoldGrind n i) H.rounds ++ [H.x0, H.x1, H.y0, H.nn]

/-- **What an accepted level read and drew**, as the roles' record. -/
def LevelHonest.data (H : LevelHonest) (n i : ℕ) : LevelData where
  xs := H.words n i
  alphas := H.alphas
  phase := H.openings
  queries := H.openings.map (·.leafIndex)
  lam := H.lam (levelVars n i) (levelSqueezes n i)
  oodPoint := H.oodW (levelVars n i)
  oodValue := H.y0
  state := H.S6 (levelVars n i) (levelSqueezes n i)
  nextRoot := rootOfScalars (H.x0, H.x1)

/-- **The scalars the final level reads**: its fold rounds' words, the final polynomial, the query
nonce and the closing rounds' words. -/
def FinalHonest.words (F : FinalHonest) (n : ℕ) : List E :=
  foldWords (levelFoldGrind n (levelCount n - 1)) F.rounds ++
    (F.fold ++ [F.nn] ++ foldWords 0 F.crounds)

/-- **What the accepted final level read and drew**, as the roles' record. -/
def FinalHonest.data (F : FinalHonest) (n : ℕ) : FinalData where
  xs := F.words n
  alphas := F.alphas
  tail := F.tail
  phase := F.openings

/-! ## A level, backwards -/

/-- The entry of an accepted phase at a query: its position. -/
private theorem phase_index {phase : List LeanPcs.Opening} {qs : List ℕ}
    (hidx : phase.map (·.leafIndex) = qs) {s : ℕ} (hs : s < qs.length) :
    (phase.getD s default).leafIndex = qs.getD s 0 := by
  have hsl : s < phase.length := by rw [← hidx, List.length_map] at hs; exact hs
  rw [← hidx, List.getD_eq_getElem _ _ hsl,
    List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hsl), List.getElem_map]

/-- Position `s` of the sampled positions, by the guest's squeezes' states. -/
private theorem sqPositions_getD (d : ℕ) (Q : KeccakState) {count s : ℕ} (hs : s < count) :
    (sqPositions d (sqSample (challengeOf Q) Q) count).getD s 0 =
      qwPosOf d (challengeOf (sqStates Q (s / (192 / d)))) (s % (192 / d)) := by
  rw [sqPositions, List.getD_eq_getElem _ _ (by rw [List.length_map, List.length_range]; exact hs),
    List.getElem_map, List.getElem_range, sqSample_sqStates]

/-- The words of a row of level `i`'s tree, as the guest counts them. -/
theorem levelWidth_eq_rowLen (i : ℕ) : levelWidth i = rowLen (levelBase i) (levelFolds i) := by
  rcases i with _ | i
  · decide
  · have h : rowLen (levelBase (i + 1)) (levelFolds (i + 1)) = rowLen 0 pcsFold := by
      rw [levelBase, levelFolds, ite_eq_right (Nat.succ_ne_zero i),
        ite_eq_right (Nat.succ_ne_zero i)]
    rw [h, levelWidth, ite_eq_right (Nat.succ_ne_zero i)]
    decide

/-- **An accepted phase's openings**: each row has the tree's width, and, where they agree and sit
at positions of the tree, they are in the order of the walk to its root. -/
private theorem phase_walk {root : Digest320} {height width : ℕ} {qs : List ℕ}
    {phase : List LeanPcs.Opening}
    (hopen : Id.run (LeanPcs.openPhaseWithHash (m := Id) treeHash root height width width qs
      phase) = some (phase.map (·.leaf)))
    (hag : PhaseAgrees treeHash phase) (hlt : ∀ o ∈ phase, o.leafIndex < 2 ^ height) :
    (∀ o ∈ phase, o.leaf.length = width) ∧
      Walk treeHash root height ((Prover.pcsOpenedQueries phase).map (·.1)) := by
  obtain ⟨hshape, rfl, hall⟩ := LeanPcs.openPhase_some treeHash hopen
  refine ⟨fun o ho ↦ ?_, LeanPcs.walk_pcsOpenedQueries treeHash (width := width - width + width)
    hag (fun o ho ↦ ?_) hlt⟩
  · rw [(hshape o ho).1.1]
    omega
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ho
    have h1 := LeanPcs.openAll_openOne treeHash _ _ _ _ hall k
      (by rw [List.length_map]; exact hk) hk
    rw [List.getElem_map] at h1
    exact h1

/-- **A level before the final one, backwards, in the guest's words**: an accepted run of level
`i`'s step of an opening of `2^n` words, from a sponge the guest carries as `⟨S, []⟩`, the root
`root` its commitment, on any Spec state `ws` whose folds leave the level its variables and on
phases that agree, is an accepted level `H` from `S`, any claim `g` and `root`: the stream starts
with its words and the phases with its openings, the step returns the Spec's state glued with its
claims, the Spec's claim after the folds the guest's plus the deficit `(ws.claim - g)` times the
challenges, and leaves the sponge of `λ`'s permutation and the next root. -/
theorem level_inv {n i : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) (hi : i + 1 < levelCount n)
    {ws : WhirState} {S : KeccakState} {sp : Sponge} (hs : (⟨S, []⟩ : Fs).Carries sp)
    {xs : List E} {os : List (List LeanPcs.Opening)} {R : List (Digest320 × ℕ × ℕ × ℕ)}
    {root : Digest320} (hR : R.length = i + 1) (hroot : R[i]? = some (levelRoot n i root))
    (hlen : ws.alphas.length + levelFold i + levelVars n i = n)
    (hag : ∀ ph ∈ os, PhaseAgrees treeHash ph) (g : E) {a : WhirState}
    {st' : LeanPcs.TypedState}
    (h : runPcs (levelStep n i (levelAt n i) (levelAt n (i + 1)).whir ws) ⟨sp, xs, os, R⟩ =
      some (a, st')) :
    ∃ (H : LevelHonest) (xs' : List E) (orest : List (List LeanPcs.Opening)),
      H.S = S ∧ H.claim = g ∧ H.root = root ∧ H.Ok n i ∧ H.x1.c2 = 0 ∧
      xs = H.words n i ++ xs' ∧ os = H.openings :: orest ∧
      a = glueLevel { ws with claim := H.claim1 + (ws.claim - g) * H.alphas.prod,
                              alphas := ws.alphas ++ H.alphas }
        (H.data n i).lam (levelVars n i) (H.data n i).oodPoint H.y0 (H.data n i).queries
        (powers (H.data n i).lam (H.data n i).queries.length) ((H.data n i).batched i) ∧
      (⟨H.S6 (levelVars n i) (levelSqueezes n i), []⟩ : Fs).Carries st'.sponge ∧
      st' = ⟨st'.sponge, xs', orest,
        R ++ [levelRoot n (i + 1) (rootOfScalars (H.x0, H.x1))]⟩ := by
  have hin : i < levelCount n := by omega
  obtain ⟨-, -, -, -, hPlt, hPD, -, -, -, -, -, -, -, -, -, -, hmuB⟩ := levelTables h16 h32 hin
  obtain ⟨hmuMin, -⟩ := hmuB hi
  have hP1 : 1 ≤ 192 / levelDepth n i := by
    have := pairDepth_pos hPlt
    rwa [show pairDepth (levelPair n i) = levelDepth n i from hPD] at this
  have hQpos := levelQueries_pos h16 h32 hin
  have hvars : n - (ws.alphas.length + levelFold i) = levelVars n i := by omega
  obtain ⟨rounds, as, claim', S', root', height, width, row, x0, x1, y0, nn, mu, qs, F3, phase,
    xs', orest, hrl, hfold, hrt, hx1, hmu, hok, hqs, hF3, hopen, hxs, hos, ha, hcar, hst⟩ :=
    levelStep_inv (level := levelAt n i) (next := (levelAt n (i + 1)).whir) hs
      (show i < R.length by omega)
      (show 1 ≤ 192 / (n - (ws.alphas.length + levelFold i) + levelRate i) by
        rw [hvars]; exact hP1)
      hQpos h
  have hrl' : rounds.length = levelFold i := hrl
  have hal : as.length = levelFold i := (length_foldRun hfold).trans hrl'
  have hmu' : mu = levelVars n i := by
    rw [hmu, List.length_append, hal]
    exact hvars
  subst hmu'
  -- the commitment
  have er := Option.some.inj (hroot.symm.trans hrt)
  rw [levelRoot] at er
  simp only [Prod.mk.injEq] at er
  obtain ⟨rfl, rfl, rfl, rfl⟩ := er
  -- the out-of-domain point and the positions' state
  obtain ⟨m, hm⟩ : ∃ m, levelVars n i = m + 1 := ⟨levelVars n i - 1, by
    have : pcsMuMin = 6 := rfl
    omega⟩
  have hPt : oodPt ⟨S', []⟩ x0 x1 (levelVars n i) =
      (challengeOf (rootState S' x0 x1) ::
        ((⟨rootState S' x0 x1, []⟩ : Fs).squeezeN (levelVars n i - 1)).1,
        ((⟨rootState S' x0 x1, []⟩ : Fs).squeezeN (levelVars n i - 1)).2) := by
    rw [hm, oodPt_root, Nat.add_sub_cancel]
  have hG2 : ((⟨rootState S' x0 x1, []⟩ : Fs).squeezeN (levelVars n i - 1)).2 =
      ⟨((⟨rootState S' x0 x1, []⟩ : Fs).squeezeN (levelVars n i - 1)).2.state, []⟩ :=
    fs_of_pend (squeezeN_pend rfl _)
  have hQe : oodQ ⟨S', []⟩ x0 x1 (levelVars n i) y0 nn =
      queryState ((⟨rootState S' x0 x1, []⟩ : Fs).squeezeN (levelVars n i - 1)).2.state y0
        nn := by
    rw [oodQ, hPt]
    dsimp only
    rw [hG2]
    rfl
  rw [hQe] at hqs hF3
  rw [hPt] at hok ha
  dsimp only at hok ha
  rw [hG2] at hok
  have hqs' : qs = sqPositions (levelDepth n i)
      (sqSample (challengeOf (queryState ((⟨rootState S' x0 x1, []⟩ : Fs).squeezeN
        (levelVars n i - 1)).2.state y0 nn))
        (queryState ((⟨rootState S' x0 x1, []⟩ : Fs).squeezeN (levelVars n i - 1)).2.state y0
          nn)) (levelQueries n i) := hqs
  have hF3' : F3 = ⟨sqStates (queryState ((⟨rootState S' x0 x1, []⟩ : Fs).squeezeN
      (levelVars n i - 1)).2.state y0 nn) (levelSqueezes n i - 1), []⟩ := by
    rw [hF3, sqStates_squeezeN]
    rfl
  have hql : qs.length = levelQueries n i := by
    rw [hqs', sqPositions, List.length_map, List.length_range]
  have hopen' : Id.run (LeanPcs.openPhaseWithHash (m := Id) treeHash root (levelDepth n i)
      (levelWidth i) (levelWidth i) qs phase) = some (phase.map (·.leaf)) := hopen
  have hidx : phase.map (·.leafIndex) = qs := (LeanPcs.openPhase_some treeHash hopen').2.1
  have hpl : phase.length = levelQueries n i := by rw [← hql, ← hidx, List.length_map]
  subst hF3'
  have hlt : ∀ o ∈ phase, o.leafIndex < 2 ^ levelDepth n i := by
    intro o ho
    obtain ⟨s, hs, rfl⟩ := List.getElem_of_mem ho
    have hsq : s < levelQueries n i := by rw [← hpl]; exact hs
    rw [← List.getD_eq_getElem phase default hs, phase_index hidx (by rw [hql]; exact hsq), hqs',
      sqPositions_getD _ _ hsq]
    exact qwPosOf_lt _ _ _
  obtain ⟨hrows, hwalk⟩ := phase_walk hopen'
    (hag phase (by rw [hos]; exact List.mem_cons_self)) hlt
  refine ⟨⟨S, g, root, rounds, as, claim' + (g - ws.claim) * as.prod, S', x0, x1, y0, nn, phase⟩,
    xs', orest, rfl, rfl, rfl, ⟨hrl', ?_, hx1, hok, hpl, fun s hs ↦ ?_,
      fun o ho ↦ (hrows o ho).trans (levelWidth_eq_rowLen i), hwalk⟩, hx1, hxs, hos, ?_, hcar,
    ?_⟩
  · exact foldRun_claim hfold g
  · rw [phase_index hidx (by rw [hql]; exact hs), hqs', sqPositions_getD _ _ hs]
    rfl
  · have hc : claim' + (g - ws.claim) * as.prod + (ws.claim - g) * as.prod = claim' := by ring
    have e : ({ ws with claim := claim', alphas := ws.alphas ++ as } : WhirState) =
        { ws with claim := claim' + (g - ws.claim) * as.prod + (ws.claim - g) * as.prod,
                  alphas := ws.alphas ++ as } := by rw [hc]
    rw [ha, ← hidx, levelBatched_eq_batched, e]
    rfl
  · refine hst.trans ?_
    have hroot' : (rootOfScalars (x0, x1), levelHeight (levelVars n i) (levelAt n (i + 1)).whir,
        3 * 2 ^ (levelAt n (i + 1)).whir.fold, 3 * 2 ^ (levelAt n (i + 1)).whir.fold) =
        levelRoot n (i + 1) (rootOfScalars (x0, x1)) := by
      rw [levelRoot, levelHeight_succ]
      exact congrArg (fun w ↦ (rootOfScalars (x0, x1), levelDepth n (i + 1), w, w))
        (levelWidth_succ i)
    rw [hroot']

/-! ## The final level, backwards -/

/-- The final level's variables are the final polynomial's. -/
theorem levelVars_last {n : ℕ} (h16 : 16 ≤ n) :
    levelVars n (levelCount n - 1) = residualVars n := by
  unfold levelVars residualVars levelCount
  omega

/-- A level after the first folds `PCS_FOLD` variables. -/
theorem levelFold_pos {i : ℕ} (hi : i ≠ 0) : levelFold i = pcsFold := by
  have h1 : pcsFold = levelFold 1 := constTables.2.2.2.2.2.1
  rw [h1, levelFold, levelFold, ite_eq_right hi, ite_eq_right Nat.one_ne_zero]

/-- **The final level, backwards, in the guest's words**: an accepted run of the final level's
step of an opening of `2^n` words, from a sponge the guest carries as `⟨S, []⟩`, the root `root`
its commitment, on any Spec state `ws` whose folds leave the level its variables and on phases
that agree, is an accepted final level `F` from `S`, any claim `g` and `root`: the stream starts
with its words and the phases with its openings, and the end the step returns has the final
polynomial's value as its residual and, as its target, the guest's closing claim plus the deficit
`(ws.claim - g)` times the challenges. -/
theorem final_inv {n i : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) (hi : i + 1 = levelCount n)
    {ws : WhirState} {S : KeccakState} {sp : Sponge} (hs : (⟨S, []⟩ : Fs).Carries sp)
    {xs : List E} {os : List (List LeanPcs.Opening)} {R : List (Digest320 × ℕ × ℕ × ℕ)}
    {root : Digest320} (hroot : R[i]? = some (levelRoot n i root))
    (hlen : ws.alphas.length + levelFold i + levelVars n i = n)
    (hag : ∀ ph ∈ os, PhaseAgrees treeHash ph) (g : E) {e : OpenEnd}
    {st' : LeanPcs.TypedState}
    (h : runPcs (finalStep n (levelFold 0) i (levelAt n i) ws) ⟨sp, xs, os, R⟩ = some (e, st')) :
    ∃ (F : FinalHonest) (xs' : List E) (orest : List (List LeanPcs.Opening)),
      F.S = S ∧ F.claim = g ∧ F.root = root ∧ F.Ok n ∧
      xs = F.words n ++ xs' ∧ os = F.openings :: orest ∧
      e.point = (ws.alphas ++ F.alphas ++ F.tail).drop (levelFold 0) ++
        (ws.alphas ++ F.alphas ++ F.tail).take (levelFold 0) ∧
      e.inner = gluedWeight ws.glued (ws.alphas ++ F.alphas ++ F.tail) ∧
      e.residual = multilinearEval F.fold F.tail ∧
      e.target = F.claimF + (ws.claim - g) * (F.alphas ++ F.tail).prod ∧
      st' = ⟨st'.sponge, xs', orest, R⟩ := by
  obtain rfl : i = levelCount n - 1 := by omega
  have hL := levelCount_bounds h16 h32
  have hin : levelCount n - 1 < levelCount n := by omega
  obtain ⟨-, -, -, -, hPlt, hPD, -, -, -, -, -, -, -, -, -, -, -⟩ := levelTables h16 h32 hin
  have hP1 : 1 ≤ 192 / levelDepth n (levelCount n - 1) := by
    have := pairDepth_pos hPlt
    rwa [show pairDepth (levelPair n (levelCount n - 1)) = levelDepth n (levelCount n - 1) from
      hPD] at this
  have hQpos := levelQueries_pos h16 h32 hin
  have hvars : n - (ws.alphas.length + levelFold (levelCount n - 1)) =
      levelVars n (levelCount n - 1) := by omega
  have hres := levelVars_last h16
  obtain ⟨rounds, as, claim1, S1, root', height, width, row, mu, fold, nn, qs, F3, phase, crounds,
    tail, claimF, S2, xs', orest, hrl, hfold, hrt, hmu, hfl, hok, hqs, hF3, hpl, hopen, hreq, hcl,
    hclose, hxs, hos, he, -, hst⟩ :=
    finalStep_inv (level := levelAt n (levelCount n - 1)) hs
      (show 1 ≤ 192 / (n - (ws.alphas.length + levelFold (levelCount n - 1)) +
          levelRate (levelCount n - 1)) by
        rw [hvars]; exact hP1)
      hQpos h
  have hrl' : rounds.length = levelFold (levelCount n - 1) := hrl
  have hal : as.length = levelFold (levelCount n - 1) := (length_foldRun hfold).trans hrl'
  have hmu' : mu = levelVars n (levelCount n - 1) := by
    rw [hmu, List.length_append, hal]
    exact hvars
  subst hmu'
  have er := Option.some.inj (hroot.symm.trans hrt)
  rw [levelRoot] at er
  simp only [Prod.mk.injEq] at er
  obtain ⟨rfl, rfl, rfl, rfl⟩ := er
  have hqs' : qs = sqPositions (levelDepth n (levelCount n - 1))
      (sqSample (challengeOf (((⟨S1, []⟩ : Fs).absorbAll fold dsObserve).nonceState nn))
        (((⟨S1, []⟩ : Fs).absorbAll fold dsObserve).nonceState nn))
      (levelQueries n (levelCount n - 1)) := hqs
  have hF3' : F3 = ⟨sqStates (((⟨S1, []⟩ : Fs).absorbAll fold dsObserve).nonceState nn)
      (levelSqueezes n (levelCount n - 1) - 1), []⟩ := by
    rw [hF3, sqStates_squeezeN]
    rfl
  have hql : qs.length = levelQueries n (levelCount n - 1) := by
    rw [hqs', sqPositions, List.length_map, List.length_range]
  have hopen' : Id.run (LeanPcs.openPhaseWithHash (m := Id) treeHash root
      (levelDepth n (levelCount n - 1)) (levelWidth (levelCount n - 1))
      (levelWidth (levelCount n - 1)) qs phase) = some (phase.map (·.leaf)) := hopen
  have hidx : phase.map (·.leafIndex) = qs := (LeanPcs.openPhase_some treeHash hopen').2.1
  have hpl' : phase.length = levelQueries n (levelCount n - 1) := hpl.trans hql
  subst hF3'
  subst he
  have hlt : ∀ o ∈ phase, o.leafIndex < 2 ^ levelDepth n (levelCount n - 1) := by
    intro o ho
    obtain ⟨s, hs, rfl⟩ := List.getElem_of_mem ho
    have hsq : s < levelQueries n (levelCount n - 1) := by rw [← hpl']; exact hs
    rw [← List.getD_eq_getElem phase default hs, phase_index hidx (by rw [hql]; exact hsq), hqs',
      sqPositions_getD _ _ hsq]
    exact qwPosOf_lt _ _ _
  obtain ⟨hrows, hwalk⟩ := phase_walk hopen'
    (hag phase (by rw [hos]; exact List.mem_cons_self)) hlt
  refine ⟨⟨S, g, root, rounds, as, claim1 + (g - ws.claim) * as.prod, S1, fold, nn, crounds, tail,
      claimF + (claim1 + (g - ws.claim) * as.prod - claim1) * tail.prod, S2, phase⟩, xs', orest,
    rfl, rfl, rfl, ⟨hrl'.trans (levelFold_pos (by omega)), foldRun_claim hfold g, hres ▸ hfl, hok,
      hpl', fun s hs ↦ ?_, fun s hs ↦ ?_, hres ▸ hcl, foldRun_claim hclose _,
      fun o ho ↦ (hrows o ho).trans (levelWidth_eq_rowLen _), hwalk⟩, hxs, hos, rfl, rfl,
    rfl, ?_, hst⟩
  · rw [phase_index hidx (by rw [hql]; exact hs), hqs', sqPositions_getD _ _ hs]
    rfl
  · have h1 : s < qs.length := by rw [hql]; exact hs
    have h2 : s < phase.length := by rw [hpl']; exact hs
    have hr := hreq s h1 h2
    rw [← List.getD_eq_getElem phase default h2, ← List.getD_eq_getElem qs 0 h1, hqs',
      sqPositions_getD _ _ hs, hres] at hr
    exact hr
  · show claimF = claimF + (claim1 + (g - ws.claim) * as.prod - claim1) * tail.prod +
      (ws.claim - g) * (as ++ tail).prod
    rw [List.prod_append]
    ring

/-! ## The chain -/

/-- What the levels `Hs`, the first of them level `i`, read and drew, as the roles' records. -/
def chainData (n : ℕ) : ℕ → List LevelHonest → List LevelData
  | _, [] => []
  | i, H :: Hs => H.data n i :: chainData n (i + 1) Hs

/-- The scalars the levels `Hs` read, the first of them level `i`. -/
def chainWords (n : ℕ) : ℕ → List LevelHonest → List E
  | _, [] => []
  | i, H :: Hs => H.words n i ++ chainWords n (i + 1) Hs

/-- **The levels `Hs` from level `i` and the final level `F` of an opening of `2^n` words are
accepted, in a chain** from the sponge `S`, the guest's claim `g` and the root `root`: each level
starts from the sponge of the `λ` of the level before, the claim its folds left plus `λ` times its
out-of-domain value, and the root it read. -/
inductive ChainC (n : ℕ) :
    ℕ → KeccakState → E → Digest320 → List LevelHonest → FinalHonest → Prop
  | final {i : ℕ} {S : KeccakState} {g : E} {root : Digest320} {F : FinalHonest} :
      i + 1 = levelCount n → F.S = S → F.claim = g → F.root = root → F.Ok n →
      ChainC n i S g root [] F
  | level {i : ℕ} {S : KeccakState} {g : E} {root : Digest320} {H : LevelHonest}
      {Hs : List LevelHonest} {F : FinalHonest} :
      i + 1 < levelCount n → H.S = S → H.claim = g → H.root = root → H.Ok n i → H.x1.c2 = 0 →
      ChainC n (i + 1) (H.S6 (levelVars n i) (levelSqueezes n i))
        (H.claim1 + H.lam (levelVars n i) (levelSqueezes n i) * H.y0)
        (rootOfScalars (H.x0, H.x1)) Hs F →
      ChainC n i S g root (H :: Hs) F

/-- **The levels of an accepted opening, from level `i`**: an accepted run of the levels from
level `i` of an opening of `2^n` words, from a sponge the guest carries as `⟨S, []⟩`, the root
`root` the last commitment read, on any Spec state `ws` whose folds leave level `i` its variables
and on phases that agree, is a chain of accepted levels from `S`, any claim `g` of the guest's and
`root`. The stream is their words and what the run left, the phases their openings and those left.
The end has the final polynomial's value as its residual, every challenge rotated left by level
`0`'s folds as its point, the state's glued claims' weight and the chain's (`gluedTerms`) as its
inner weight, and as its target the guest's closing claim, the deficit `ws.claim - g` times the
chain's challenges, and the chain's query batches (`deficitTerms`). -/
theorem levels_inv {n : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) :
    ∀ (c i : ℕ), i + c + 1 = levelCount n → ∀ (ws : WhirState) (S : KeccakState) (sp : Sponge),
      (⟨S, []⟩ : Fs).Carries sp → ∀ (xs : List E) (os : List (List LeanPcs.Opening))
        (R : List (Digest320 × ℕ × ℕ × ℕ)) (root : Digest320), R.length = i + 1 →
        R[i]? = some (levelRoot n i root) →
        ws.alphas.length + levelFold i + levelVars n i = n →
        (∀ ph ∈ os, PhaseAgrees treeHash ph) →
        ∀ (g : E) (e : OpenEnd) (st' : LeanPcs.TypedState),
          runPcs (whirLevelsOpen n (levelFold 0) i ((levelsOf n).drop i) ws) ⟨sp, xs, os, R⟩ =
            some (e, st') →
          ∃ (Hs : List LevelHonest) (F : FinalHonest),
            ChainC n i S g root Hs F ∧
            xs = chainWords n i Hs ++ F.words n ++ st'.stream ∧
            os = Hs.map (·.openings) ++ [F.openings] ++ st'.openings ∧
            e.residual = multilinearEval F.fold F.tail ∧
            e.point = (ws.alphas ++ tailPoint (chainData n i Hs) (F.data n)).drop (levelFold 0) ++
              (ws.alphas ++ tailPoint (chainData n i Hs) (F.data n)).take (levelFold 0) ∧
            e.inner = gluedWeight ws.glued (ws.alphas ++ tailPoint (chainData n i Hs) (F.data n)) +
              gluedTerms n (F.data n) i (chainData n i Hs) ∧
            e.target = F.claimF + (ws.claim - g) * (tailPoint (chainData n i Hs) (F.data n)).prod +
              deficitTerms (F.data n) i (chainData n i Hs)
  | 0, i, hi, ws, S, sp, hs, xs, os, R, root, _, hroot, hlen, hag, g, e, st', h => by
    have hL := levelCount_bounds h16 h32
    have hdrop : (levelsOf n).drop i = [levelAt n i] := by
      rw [levelsOf_drop (by omega), List.drop_eq_nil_of_le (by rw [length_levelsOf]; omega)]
    rw [hdrop, whirLevelsOpen_singleton] at h
    obtain ⟨F, xs', orest, hS, hg, hr, hok, hxs, hos, hpt, hin, hres, htg, hst⟩ :=
      final_inv h16 h32 (by omega) hs hroot hlen hag g h
    have hx' : st'.stream = xs' := congrArg (·.stream) hst
    have ho' : st'.openings = orest := congrArg (·.openings) hst
    have hT : tailPoint (chainData n i []) (F.data n) = F.alphas ++ F.tail := rfl
    refine ⟨[], F, .final (by omega) hS hg hr hok, ?_, ?_, hres, ?_, ?_, ?_⟩
    · rw [hx']
      exact hxs
    · rw [ho']
      exact hos
    · rw [hpt, hT, List.append_assoc]
    · rw [hin, hT, List.append_assoc]
      exact (add_zero _).symm
    · rw [htg, hT]
      exact (add_zero _).symm
  | c + 1, i, hi, ws, S, sp, hs, xs, os, R, root, hR, hroot, hlen, hag, g, e, st', h => by
    have hi1 : i + 1 < levelCount n := by omega
    rw [levelsOf_drop (show i < levelCount n by omega), levelsOf_drop hi1,
      whirLevelsOpen_cons] at h
    obtain ⟨a, st1, h1, h2⟩ := runPcs_bind h
    obtain ⟨H, xs1, os1, hS, hg, hr, hok, hx1, hxs, hos, ha, hcar, hst1⟩ :=
      level_inv h16 h32 hi1 hs hR hroot hlen hag g h1
    rw [hst1, ← levelsOf_drop hi1] at h2
    have hal : H.alphas.length = levelFold i := (length_foldRun hok.run).trans hok.rounds
    have hf1 : levelFold (i + 1) ≤ levelVars n i := by
      have h5 : levelFold (i + 1) = 5 := by
        rw [levelFold, ite_eq_right (Nat.succ_ne_zero i)]
        rfl
      rw [h5]
      simp only [levelVars]
      unfold levelCount at hi1
      omega
    have hac : a.alphas = ws.alphas ++ (H.data n i).alphas := by
      rw [ha]
      rfl
    have hcl : a.claim = H.claim1 + (ws.claim - g) * (H.data n i).alphas.prod +
        (H.data n i).lam * H.y0 + (H.data n i).lam * (H.data n i).lam * (H.data n i).batched i := by
      rw [ha]
      rfl
    obtain ⟨Hs, F, hch, hxs2, hos2, hres, hpt, hin, htg⟩ := levels_inv h16 h32 c (i + 1) (by omega)
      a _ _ hcar xs1 os1 _ (rootOfScalars (H.x0, H.x1))
      (by rw [List.length_append, hR]; rfl)
      (by rw [List.getElem?_append_right (by omega), hR, Nat.sub_self]; rfl)
      (by
        rw [hac]
        show (ws.alphas ++ H.alphas).length + _ + _ = n
        rw [List.length_append, hal, levelVars_succ]
        omega)
      (fun ph hph ↦ hag ph (by rw [hos]; exact List.mem_cons_of_mem _ hph))
      (H.claim1 + (H.data n i).lam * H.y0) e st' h2
    have hT : ws.alphas ++ tailPoint (H.data n i :: chainData n (i + 1) Hs) (F.data n) =
        ws.alphas ++ (H.data n i).alphas ++ tailPoint (chainData n (i + 1) Hs) (F.data n) := by
      rw [tailPoint_cons, List.append_assoc]
    have hgw : gluedWeight a.glued
        (ws.alphas ++ (H.data n i).alphas ++ tailPoint (chainData n (i + 1) Hs) (F.data n)) =
        gluedWeight ws.glued
            (ws.alphas ++ (H.data n i).alphas ++ tailPoint (chainData n (i + 1) Hs) (F.data n)) +
          (H.data n i).lam * eqEval (H.data n i).oodPoint
            (tailPoint (chainData n (i + 1) Hs) (F.data n)) +
          (H.data n i).lam * (H.data n i).lam * inducedWeight (levelVars n i) (H.data n i).queries
            (powers (H.data n i).lam (H.data n i).queries.length)
            (tailPoint (chainData n (i + 1) Hs) (F.data n)) := by
      rw [ha]
      show List.foldl _ 0 (ws.glued ++ [_, _]) = _
      rw [List.foldl_append, List.foldl_cons, List.foldl_cons, List.foldl_nil, gluedWeight]
      dsimp only
      rw [show (H.data n i).alphas = H.alphas from rfl, List.drop_left]
    rw [hac] at hpt hin
    refine ⟨H :: Hs, F, .level hi1 hS hg hr hok hx1 hch, ?_, ?_, hres, ?_, ?_, ?_⟩
    · rw [hxs, hxs2]
      simp only [chainWords, List.append_assoc]
    · rw [hos, hos2]
      rfl
    · show e.point = (ws.alphas ++ tailPoint (H.data n i :: chainData n (i + 1) Hs)
          (F.data n)).drop (levelFold 0) ++
        (ws.alphas ++ tailPoint (H.data n i :: chainData n (i + 1) Hs) (F.data n)).take
          (levelFold 0)
      rw [hT]
      exact hpt
    · show e.inner = gluedWeight ws.glued
          (ws.alphas ++ tailPoint (H.data n i :: chainData n (i + 1) Hs) (F.data n)) +
        gluedTerms n (F.data n) i (H.data n i :: chainData n (i + 1) Hs)
      rw [hT, hin, gluedTerms, hgw]
      ring
    · show e.target = F.claimF + (ws.claim - g) *
          (tailPoint (H.data n i :: chainData n (i + 1) Hs) (F.data n)).prod +
        deficitTerms (F.data n) i (H.data n i :: chainData n (i + 1) Hs)
      rw [htg, tailPoint_cons, List.prod_append, deficitTerms, hcl]
      ring

/-! ## The whole opening -/

/-- The sponge an opening starts from: the claim's seed, nothing waiting. -/
def openSeedFs (n : ℕ) (commitment : Commitment) (claim : PcsClaim n) : Fs :=
  ⟨claimSeedWith (M := Id) keccakF1600 ⟨n, 1⟩ commitment claim, []⟩

/-- **A claim's bytes determine it**, at a size of leanPCS. -/
theorem claimBytes_inj {n : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) {c c' : Commitment}
    {cl cl' : PcsClaim n} (h : claimBytes ⟨n, 1⟩ c' cl' = claimBytes ⟨n, 1⟩ c cl) :
    c' = c ∧ cl' = cl := by
  have hv : (⟨n, 1⟩ : LeanPcs.Shape).Valid :=
    show minVariables ≤ n ∧ n ≤ maxVariables ∧ 1 ≤ 1 ∧ 1 ≤ 4 from ⟨h16, h32, le_rfl, by norm_num⟩
  have e1 := decodeClaim_claimBytes ⟨n, 1⟩ c' cl' hv
  have e2 := decodeClaim_claimBytes ⟨n, 1⟩ c cl hv
  rw [h, e2] at e1
  have e := eq_of_heq (Sigma.mk.inj (Option.some.inj e1)).2
  exact ⟨(Prod.mk.inj e).1.symm, (Prod.mk.inj e).2.symm⟩

/-- **An accepted opening is a chain of accepted levels**: where the honest prover reads the
opening `proof` of the claim `claim` on `commitment`, of `2^n` words, the size is leanPCS's and
there are levels before the final one and a final level, accepted in a chain from the sponge after
the seed's first challenge `ε`, the claim `value + ε · oodValue` and the commitment's root; the
scalars read are their words and the openings read theirs, in order; and the terminal's equation
holds of the guest's words: the chain's glued weights and the two batched claims' weight, times the
final polynomial's value, is the closing claim and the chain's query batches. -/
theorem open_inv {n : ℕ} {commitment : Commitment} {claim : PcsClaim n} {proof : Proof}
    {read : LeanPcs.Read}
    (h : LeanVM.Guest.Prover.pcsRead (claimBytes ⟨n, 1⟩ commitment claim) proof =
      some (n, read)) :
    16 ≤ n ∧ n ≤ 32 ∧ ∃ (Hs : List LevelHonest) (F : FinalHonest),
      ChainC n 0 (openSeedFs n commitment claim).squeeze.2.state
        (claim.value + (openSeedFs n commitment claim).squeeze.1 * commitment.oodValue)
        commitment.root Hs F ∧
      read.scalars = chainWords n 0 Hs ++ F.words n ∧
      read.openings = Hs.map (·.openings) ++ [F.openings] ∧
      (gluedTerms n (F.data n) 0 (chainData n 0 Hs) +
          batchedWeight claim.point.toList
            (oodPointWith (M := Id) keccakF1600 ⟨n, 1⟩ commitment.root)
            (openSeedFs n commitment claim).squeeze.1
            ((tailPoint (chainData n 0 Hs) (F.data n)).drop (levelFold 0) ++
              (tailPoint (chainData n 0 Hs) (F.data n)).take (levelFold 0))) *
        multilinearEval F.fold F.tail =
        F.claimF + deficitTerms (F.data n) 0 (chainData n 0 Hs) ∧
      ∀ ph ∈ read.openings, PhaseAgrees treeHash ph := by
  obtain ⟨commitment', claim', first, rest, h16, h32, hb, hl, hv, hread⟩ :=
    LeanPcs.pcsRead_eq_some h
  obtain ⟨rfl, rfl⟩ := claimBytes_inj h16 h32 hb
  have hagree := LeanPcs.openRead_agrees keccakF1600 hread
  refine ⟨h16, h32, ?_⟩
  have hL := levelCount_bounds h16 h32
  have hle : first :: rest = levelsOf n := Option.some.inj (hl.symm.trans (ladder_eq h16 h32))
  have h0 := levelsOf_drop (n := n) (i := 0) (by omega)
  rw [List.drop_zero] at h0
  obtain ⟨read', epsilon, opened, sponge, roots, hread', hrun, hacc⟩ :=
    LeanPcs.runTyped_of_verifyWith keccakF1600 hl hv
  obtain rfl : read' = read := Option.some.inj (hread'.symm.trans hread)
  obtain rfl : first = levelAt n 0 := by
    rw [h0] at hle
    exact (List.cons.inj hle).1
  rw [hle] at hrun
  -- the program
  have hfold : (((levelsOf n).head?.map (·.whir.fold)).getD 0) = levelFold 0 := by
    rw [h0]
    rfl
  have hprog : whirOpen (levelsOf n) n claim'.value commitment'.oodValue =
      VerifierProgram.sampleChallenge.bind fun epsilon ↦
        (whirLevelsOpen n (levelFold 0) 0 ((levelsOf n).drop 0)
          ⟨claim'.value + epsilon * commitment'.oodValue, [], []⟩).bind fun opened ↦
            .ret (epsilon, opened) := by
    rw [List.drop_zero, ← hfold]
    rfl
  have hrun' : runPcs (whirOpen (levelsOf n) n claim'.value commitment'.oodValue)
      ⟨⟨claimSeedWith (M := Id) keccakF1600 ⟨n, 1⟩ commitment' claim', [], none⟩, read'.scalars,
        read'.openings, openRoots ⟨n, 1⟩ commitment' (levelAt n 0)⟩ =
      some ((epsilon, opened), ⟨sponge, [], [], roots⟩) := hrun
  rw [hprog] at hrun'
  obtain ⟨eps, st1, hs1, hrest⟩ := runPcs_bind hrun'
  -- the first challenge
  obtain ⟨sp1, hc1, hr1⟩ := RunsTo.of_b1 spongeOnly_sampleChallenge
    (runsTo_sampleE (openSeedFs n commitment' claim'))
    (openRoots ⟨n, 1⟩ commitment' (levelAt n 0))
    ⟨claimSeedWith (M := Id) keccakF1600 ⟨n, 1⟩ commitment' claim', [], none⟩ ⟨rfl, rfl, rfl⟩
    read'.scalars read'.openings
  rw [List.nil_append, List.nil_append] at hr1
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hs1.symm.trans hr1))
  -- the levels
  obtain ⟨opened', st2, hlev, hret⟩ := runPcs_bind hrest
  have hret' : (((openSeedFs n commitment' claim').squeeze.1, opened'), st2) =
      ((epsilon, opened), (⟨sponge, [], [], roots⟩ : LeanPcs.TypedState)) := Option.some.inj hret
  obtain ⟨hp, rfl⟩ := Prod.mk.inj hret'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
  obtain ⟨Hs, F, hch, hxs, hos, hres, hpt, hin, htg⟩ := levels_inv h16 h32 (levelCount n - 1) 0
    (by omega)
    ⟨claim'.value + (openSeedFs n commitment' claim').squeeze.1 * commitment'.oodValue, [], []⟩
    (openSeedFs n commitment' claim').squeeze.2.state sp1 hc1 read'.scalars read'.openings _
    commitment'.root (by rw [openRoots_eq]; rfl) (by rw [openRoots_eq]; rfl)
    (by
      show 0 + levelFold 0 + levelVars n 0 = n
      rw [levelVars_zero]
      have : levelFold 0 ≤ 16 := by decide
      omega)
    hagree
    (claim'.value + (openSeedFs n commitment' claim').squeeze.1 * commitment'.oodValue) opened' _
    hlev
  refine ⟨Hs, F, hch, hxs.trans (List.append_nil _), hos.trans (List.append_nil _), ?_, hagree⟩
  have hacc' : (opened'.inner + batchedWeight claim'.point.toList
      (oodPointWith (M := Id) keccakF1600 ⟨n, 1⟩ commitment'.root)
      (openSeedFs n commitment' claim').squeeze.1 opened'.point) * opened'.residual =
      opened'.target := hacc
  rw [hin, hpt, hres, htg] at hacc'
  dsimp only at hacc'
  rw [sub_self, zero_mul, add_zero, List.nil_append,
    show gluedWeight ([] : List GluedClaim) (tailPoint (chainData n 0 Hs) (F.data n)) = 0 from rfl,
    zero_add] at hacc'
  exact hacc'

/-! ## The words' count -/

/-- The scalars level `i` before the final one reads. -/
def levelWordsLen (n i : ℕ) : ℕ := roundLen (levelFoldGrind n i) * levelFold i + 4

/-- The scalars the final level reads. -/
def finalWordsLen (n : ℕ) : ℕ :=
  roundLen (levelFoldGrind n (levelCount n - 1)) * pcsFold +
    (2 ^ residualVars n + 1 + 2 * residualVars n)

/-- The scalars an opening of `2^n` words reads. -/
def streamLen (n : ℕ) : ℕ :=
  ((List.range' 0 (levelCount n - 1)).map (levelWordsLen n)).sum + finalWordsLen n

theorem LevelHonest.Ok.length_words {H : LevelHonest} {n i : ℕ} (h : H.Ok n i) :
    (H.words n i).length = levelWordsLen n i := by
  rw [LevelHonest.words, List.length_append, length_foldWords, h.rounds]
  rfl

theorem FinalHonest.Ok.length_words {F : FinalHonest} {n : ℕ} (h : F.Ok n) :
    (F.words n).length = finalWordsLen n := by
  rw [FinalHonest.words, List.length_append, List.length_append, List.length_append,
    length_foldWords, length_foldWords, h.rounds, h.fold, h.crounds]
  rfl

namespace ChainC

variable {n i : ℕ} {S : KeccakState} {g : E} {root : Digest320} {Hs : List LevelHonest}
  {F : FinalHonest}

/-- A chain has every level before the final one. -/
theorem length (h : ChainC n i S g root Hs F) : i + Hs.length + 1 = levelCount n := by
  induction h with
  | final hi _ _ _ _ => exact hi
  | level _ _ _ _ _ _ _ ih => rw [List.length_cons]; omega

/-- A chain's final level is accepted. -/
theorem finalOk (h : ChainC n i S g root Hs F) : F.Ok n := by
  induction h with
  | final _ _ _ _ hok => exact hok
  | level _ _ _ _ _ _ _ ih => exact ih

/-- The scalars a chain's levels read, by their count. -/
theorem length_words (h : ChainC n i S g root Hs F) :
    (chainWords n i Hs).length = ((List.range' i Hs.length).map (levelWordsLen n)).sum := by
  induction h with
  | final _ _ _ _ _ => rfl
  | level _ _ _ _ hok _ _ ih =>
    rw [chainWords, List.length_append, hok.length_words, ih, List.length_cons, List.range'_succ,
      List.map_cons, List.sum_cons]

end ChainC

/-- **Every size's scalars fit the stream's buffer.** -/
theorem streamLen_le_all :
    (List.range' 16 17).all (fun n ↦ Nat.ble (streamLen n) pcsStreamCap) = true := by
  decide +kernel

/-- **The scalars an accepted opening reads fit the stream's buffer**, `PCS_STREAM_CAP` words. -/
theorem ChainC.stream_le {n : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) {S : KeccakState} {g : E}
    {root : Digest320} {Hs : List LevelHonest} {F : FinalHonest}
    (h : ChainC n 0 S g root Hs F) :
    (chainWords n 0 Hs ++ F.words n).length ≤ pcsStreamCap := by
  have hl := h.length
  have hle := Nat.le_of_ble_eq_true (List.all_eq_true.mp streamLen_le_all n
    (List.mem_range'_1.mpr ⟨h16, by omega⟩))
  rw [List.length_append, h.length_words, h.finalOk.length_words,
    show Hs.length = levelCount n - 1 by omega]
  exact hle

/-! ## The folds are a function of the positions -/

/-- A level's tree has fewer than `64` levels. -/
theorem levelDepth_le {n i : ℕ} (h32 : n ≤ 32) (hi : i < 6) : levelDepth n i ≤ 64 := by
  unfold levelDepth levelVars levelRate
  split <;> omega

/-- **A level's folds are a function of its positions**, where its openings agree: two queries at
one position read one leaf. -/
theorem LevelHonest.folds_fn {H : LevelHonest} {n i : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32)
    (hi : i + 1 < levelCount n) (hok : H.Ok n i) (hag : PhaseAgrees treeHash H.openings) :
    ∃ fo : E → E, ∀ k < levelQueries n i,
      ((H.data n i).folds i).getD k 0 = fo (eOfNat ((H.data n i).queries.getD k 0)) := by
  classical
  have hL := levelCount_bounds h16 h32
  have hlt : ∀ o ∈ H.openings, o.leafIndex < 2 ^ 64 := by
    intro o ho
    obtain ⟨s, hs, rfl⟩ := List.getElem_of_mem ho
    rw [← List.getD_eq_getElem _ default hs, hok.at_pos s (by rw [← hok.queries]; exact hs),
      LevelHonest.pos]
    exact lt_of_lt_of_le (qwPosOf_lt _ _ _)
      (Nat.pow_le_pow_right (by norm_num) (levelDepth_le h32 (by omega)))
  refine ⟨fun x ↦ if h : ∃ o ∈ H.openings, eOfNat o.leafIndex = x then
    foldRow (lanesOf (levelBase i) h.choose.leaf) H.alphas else 0, fun k hk ↦ ?_⟩
  have hkl : k < H.openings.length := by rw [hok.queries]; exact hk
  have e1 : ((H.data n i).folds i).getD k 0 =
      foldRow (lanesOf (levelBase i) H.openings[k].leaf) H.alphas := by
    show (H.openings.map _).getD k 0 = _
    rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hkl), List.getElem_map]
    rfl
  have e2 : (H.data n i).queries.getD k 0 = H.openings[k].leafIndex := by
    show (H.openings.map _).getD k 0 = _
    rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hkl), List.getElem_map]
  have hex : ∃ o ∈ H.openings, eOfNat o.leafIndex = eOfNat H.openings[k].leafIndex :=
    ⟨_, List.getElem_mem hkl, rfl⟩
  rw [e1, e2]
  dsimp only
  rw [dite_eq_left hex]
  obtain ⟨hm, he⟩ := hex.choose_spec
  rw [(hag _ hm _ (List.getElem_mem hkl)).1
      (eOfNat_inj (hlt _ hm) (hlt _ (List.getElem_mem hkl)) he)]

end LeanVM.Guest.B1.Pcs

end
