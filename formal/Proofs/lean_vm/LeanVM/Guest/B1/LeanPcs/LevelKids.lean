/-
  LeanVM.Guest.B1.LeanPcs.LevelKids

  A leanPCS level's callees at the accepted level's words: those every level calls, complete by
  trees of any predicate, and `lean_pcs_level`'s own, complete by trees of `LevelKidT`.
-/

module

public import LeanVM.Guest.B1.LeanPcs.LevelNode
public import LeanVM.Guest.B1.LeanPcs.LevelLeaves
public import LeanVM.Guest.B1.KeccakGkr.FlatGRBE
public import LeanVM.Guest.B1.VerifySub.DeployedRuns
import Mathlib.Tactic.IntervalCases

/-!
# A level's callees

`completeAt_flatGRBK` takes the callees complete by trees of one predicate.

* `levelPosL`, `levelTreeL`, `levelPosRuns`, `levelPosLast`: the words the positions' arm and the
  tree read at level `i` of `2^n` words, final or not, and what the positions' arm hands back.
* `levelBufW`, `levelBuf_consts`, `levelBuf_nums`: the query records' buffer, its regions and its
  lengths.
* `levelKid_fold`, `levelKid_pos`, `levelKid_tree`: the fold rounds, the positions and the tree,
  the callees `lean_pcs_level` and `lean_pcs_final` share, complete by trees of any predicate that holds of
  the callee's placed tree.
* `levelKid_ood`, `levelKid_isZero`, `levelKid_power`: `lean_pcs_level`'s other callees at the accepted
  level `H`, by trees of `LevelKidT`, each within the bound of its entry of the level's shape.
-/

namespace LeanVM.Guest.B1.LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.B1 LeanVM.Guest.Memory
open LeanVM.Core.Value LeanVM.Core.Memory LeanVM.Guest.Budget LeanVM.Guest.Count
open LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier hiding Layout
open LeanVM.Protocol.Compile (challengeOf)
open LeanVM.Guest.B1.Main (Layout MemL RegionL)
open LeanVM.Guest.B1.VerifySub (ptr)
open LeanVM.Guest.B1.Whir (zeroOf)
open _root_.LeanPcs

@[expose] public noncomputable section

variable {cert : FnId → V → ℕ}

/-! ## The words any level's callees read -/

/-- **The positions' words** at level `i` of `2^n` words, the arm entered at `p`: the run at `rE`
of the state `Q` the positions are drawn from, in the query records at `qE` the positions and the
pointers to the arm's decoders' runs, and the tables. -/
def levelPosL (cert : FnId → V → ℕ) (Q : KeccakState) (n i : ℕ) (loop : FnId) (rE qE sqE p : ℕ) :
    Layout :=
  [(rE, cellsList Q), (qE, levelPosW Q n i), (qE + qWins, levelWinPtrs cert n i loop p),
    (sqE, expTabAllWords)]

/-- **The tree's words** at level `i` of `2^n` words, the positions' arm entered at `p`, the query
records at `qE`: the tables, the challenges, the queries' windows' pointers, marks and folds, and
each query's windows. -/
def levelTreeL (cert : FnId → V → ℕ) (Q : KeccakState) (n i : ℕ) (loop : FnId) (alphas : List E)
    (openings : List LeanPcs.Opening) (sqE ptE qE p : ℕ) : Layout :=
  [(sqE, expTabAllWords), (ptE, alphas),
    (qE + qWins, (List.range (levelQueries n i)).map fun s ↦ ptr (levelWinsE cert n i loop p s)),
    (qE + qMark, levelMarksW openings), (qE + qFold, levelFoldsW i alphas openings)] ++
  (List.range (levelQueries n i)).map fun s ↦
    (levelWinsE cert n i loop p s, levelWinsW n i (sqPos Q (levelDepth n i) s))

/-- The runs the positions' arm hands back, entered at `p` with the helper's loop `loop`, its
squeezes drawn from `Q`: its decoders' and its loop's. -/
abbrev levelPosRuns (cert : FnId → V → ℕ) (Q : KeccakState) (n i : ℕ) (loop : FnId) (p : ℕ) :
    Layout :=
  lpRuns LeanVM.Guest.Deployed.fs cert (leanPcsPositionsArms.getD (levelPair n i) 0) loop
    (levelSqueezes n i) (levelDepth n i) (levelCapDepth n i) Q (sqWord Q) p

/-- The pointer the positions' arm returns, entered at `p` on the sponge behind `t0`: to its last
row's run. -/
abbrev levelPosLast (cert : FnId → V → ℕ) (n i : ℕ) (loop : FnId) (p : ℕ) (t0 : E) : E :=
  lpLast LeanVM.Guest.Deployed.fs cert (leanPcsPositionsArms.getD (levelPair n i) 0) loop
    (levelSqueezes n i) (levelDepth n i) (levelCapDepth n i) p t0

/-! ## The query records' buffer -/

/-- The query records' buffer's words at level `i` of `2^n` words, the positions' arm entered at
`p`. -/
def levelBufW (cert : FnId → V → ℕ) (Q : KeccakState) (n i : ℕ) (loop : FnId) (alphas : List E)
    (openings : List LeanPcs.Opening) (p : ℕ) : List E :=
  levelQueriesW (levelPosW Q n i) (levelWinPtrs cert n i loop p) (levelMarksW openings)
    (levelFoldsW i alphas openings)

/-- The buffer's regions do not overlap and fit its words. -/
theorem levelBuf_consts : qWins + qWins ≤ qMark ∧ qMark + qWins ≤ qFold ∧
    qFold + qWins ≤ 4 * guest_const% LIG_POS_CAP := by decide

/-- **The buffer's lengths**, at level `i` of `2^n` words on a query's opening each: the
positions' and the windows' pointers' count, the marks' and the folds', the queries against the
squeezes' positions, and its length. -/
theorem levelBuf_nums {n i : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) (hi : i < levelCount n)
    (Q : KeccakState) (alphas : List E) {openings : List LeanPcs.Opening}
    (hq : openings.length = levelQueries n i) (loop : FnId) (p : ℕ) :
    (levelPosW Q n i).length = levelSqueezes n i * (192 / levelDepth n i) ∧
    (levelWinPtrs cert n i loop p).length = levelSqueezes n i * (192 / levelDepth n i) ∧
    (levelMarksW openings).length = levelQueries n i ∧
    (levelFoldsW i alphas openings).length = levelQueries n i ∧
    levelQueries n i ≤ levelSqueezes n i * (192 / levelDepth n i) ∧
    levelSqueezes n i * (192 / levelDepth n i) ≤ qWins ∧
    (levelBufW cert Q n i loop alphas openings p).length = qFold + levelQueries n i := by
  have lP : (levelPosW Q n i).length = levelSqueezes n i * (192 / levelDepth n i) := by
    simp [levelPosW]
  have lM : (levelMarksW openings).length = levelQueries n i := by simp [levelMarksW, hq]
  have lF : (levelFoldsW i alphas openings).length = levelQueries n i := by
    simp [levelFoldsW, hq]
  obtain ⟨hQ, -, -, -, lQW⟩ := levelBuf_fits (cert := cert) h16 h32 hi lP lM lF loop p
  exact ⟨lP, by simp [levelWinPtrs], lM, lF, hQ, levelPos_fit h16 h32 hi, lQW⟩

/-! ## The callees every level calls -/

/-- **The fold rounds' arm** at level `i` of `2^n` words, on words holding the sponge, the rounds'
words, the challenges and the tables, by trees of any predicate `T` that holds of the arm's placed
leaf. -/
theorem levelKid_fold (hR : B1.VerifySub.DeployedRuns cert) {n i : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32)
    (hi : i < levelCount n) {S S1 : KeccakState} {claim claim1 : E} {rounds : List (E × E × E)}
    {alphas : List E} (hlen : rounds.length = levelFold i)
    (hrun : foldRun (levelFoldGrind n i) rounds S claim = some (alphas, claim1, S1)) {v : ℕ}
    (hv : (armShp leanPcsFoldArms (levelFoldGrind n i) [(5, levelFold i)]).eval true wcertOf
      LeanVM.Guest.Deployed.fs = some v) {T : Reader → Tree → Prop}
    (hT : ∀ rd t, t.name = foldArms.getD (levelFoldGrind n i) 0 →
      PlacedT (armShp leanPcsFoldArms (levelFoldGrind n i) [(5, levelFold i)]) [] rd t → T rd t)
    {fsE curE ptE sqE : ℕ} {Lin : Layout}
    (hS : (fsE, cellsList S) ∈ Lin) (hcur : (curE, foldWords (levelFoldGrind n i) rounds) ∈ Lin)
    (hal : (ptE, alphas) ∈ Lin) (hsq : (sqE, expTabAllWords) ∈ Lin) :
    CompleteAtFBT LeanVM.Guest.Deployed.fs cert 16
      (foldArms.getD (levelFoldGrind n i) 0) (fun _ ↦ Lin)
      [ptr fsE, ptr curE, claim, ptr ptE, ptr sqE * gen ^ winTabAt, gen ^ levelFold i]
      (fun _ ↦ RunOut S1 [] [ptr (curE + roundLen (levelFoldGrind n i) * levelFold i), claim1])
      T v := by
  have hGlt := (levelTables h16 h32 hi).grind_lt
  have hpos : 0 < levelFold i := by
    unfold levelFold
    split_ifs <;> decide
  have hne : rounds ≠ [] := fun h ↦ by
    rw [h, List.length_nil] at hlen
    omega
  have h := lean_pcs_fold_rounds_placed hR (b := levelFoldGrind n i) hGlt hne
    (by rw [hlen]; exact lt_of_lt_of_le (levelFold_lt i) (by norm_num)) hrun hS hcur hal
    (fun _ ↦ hsq)
  rw [hlen] at h
  obtain ⟨v', hv', hc⟩ := h
  obtain rfl : v' = v := Option.some.inj (hv'.symm.trans hv)
  rw [← foldArms_eq]
  exact CompleteAtFBT.monoN (Lin := fun _ ↦ Lin) hc fun rd t _ hn _ hp ↦
    hT rd t (by rw [hn, foldArms_eq]) hp

/-- **The positions' arm** at level `i` of `2^n` words, with `loop` the helper's loop, on words
that hold, the arm entered at `p`, the run at `rE` of the state `Q` the positions are drawn from,
every squeeze's positions at `bufE`, from `qWins` the pointers to the arm's decoders' runs, and the
tables, by trees of any predicate `T` that holds of the arm's placed leaf. -/
theorem levelKid_pos (hR : B1.VerifySub.DeployedRuns cert) {n i : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32)
    (hi : i < levelCount n) (Q : KeccakState) {v : ℕ}
    (hv : (armShp leanPcsPositionsArms (levelPair n i) [(4, levelSqueezes n i)]).eval true wcertOf
      LeanVM.Guest.Deployed.fs = some v) {T : Reader → Tree → Prop}
    (hT : ∀ rd t, t.name = positionsArms.getD (levelPair n i) 0 →
      PlacedT (armShp leanPcsPositionsArms (levelPair n i) [(4, levelSqueezes n i)]) [] rd t →
      T rd t) :
    ∃ loop : FnId, ∀ (rE bufE sqE : ℕ) (L : ℕ → Layout),
      (∀ p, ∀ q ∈ levelPosL cert Q n i loop rE bufE sqE p, q ∈ L p) →
      CompleteAtFBT LeanVM.Guest.Deployed.fs cert 16
        (positionsArms.getD (levelPair n i) 0) L
        [challengeOf Q, ptr rE, ptr bufE, ptr sqE * gen ^ winTabAt, gen ^ levelSqueezes n i]
        (fun p rets Lout ↦ rets = [levelPosLast cert n i loop p (ptr rE)] ∧
          Lout = levelPosRuns cert Q n i loop p)
        T v := by
  obtain ⟨loop, h⟩ := lean_pcs_positions_at hR h16 h32 hi hv
  refine ⟨loop, fun rE bufE sqE L hL ↦ ?_⟩
  rw [← positionsArms_eq]
  exact CompleteAtFBT.monoN
    (h Q rE bufE sqE L (fun p ↦ hL p _ List.mem_cons_self) (fun p ↦ hL p _ mem_at1)
      (fun p ↦ hL p _ mem_at2) (fun p ↦ hL p _ mem_at3))
    fun rd t _ hn _ hp ↦ hT rd t (by rw [hn, positionsArms_eq]) hp

/-- **The tree** of level `i` of `2^n` words, the function `f`, on the words `LevelTreeKid`
names, by trees of any predicate `T` that holds of the tree's placed tree. -/
theorem levelKid_tree {n i : ℕ} {openings : List LeanPcs.Opening} {alphas : List E}
    {root : Digest320} {pos : ℕ → ℕ} (htree : LevelTreeKid cert n i openings alphas root pos)
    {v : ℕ} (hv : (treeShp n i).eval true wcertOf LeanVM.Guest.Deployed.fs = some v) {f : FnId}
    (hf : treeFn i = f) {T : Reader → Tree → Prop}
    (hT : ∀ rd t, t.name = f →
      PlacedT (treeShp n i) (Prover.leanPcsLevelHints openings) rd t → T rd t) {Lin : Layout}
    {sqE queriesE ptE : ℕ} {winsE : ℕ → ℕ} (hsq : (sqE, expTabAllWords) ∈ Lin)
    (hal : (ptE, alphas) ∈ Lin)
    (hwins : (queriesE + qWins, (List.range (levelQueries n i)).map fun s ↦ ptr (winsE s)) ∈ Lin)
    (hmarks : (queriesE + qMark, levelMarksW openings) ∈ Lin)
    (hfolds : (queriesE + qFold, levelFoldsW i alphas openings) ∈ Lin)
    (hw : ∀ s < levelQueries n i, (winsE s, levelWinsW n i (pos s)) ∈ Lin) :
    CompleteAtFBT LeanVM.Guest.Deployed.fs cert 16 f (fun _ ↦ Lin)
      ([ptr queriesE, ptr ptE, ptr sqE * gen ^ winTabAt] ++ treeShapeArgs n i)
      (fun _ ↦ Returns (digestOdd root)) T v := by
  subst hf
  obtain ⟨v', hv', hc⟩ := htree Lin sqE queriesE ptE winsE hsq hal hwins hmarks hfolds hw
  obtain rfl : v' = v := Option.some.inj (hv'.symm.trans hv)
  exact CompleteAtFBT.monoN (Lin := fun _ ↦ Lin) hc fun rd t _ hn _ hp ↦ hT rd t hn hp

/-! ## `lean_pcs_level`'s other callees -/

private theorem runHeld_of_readsAt {rd : Reader} {p : E} {S : KeccakState}
    (h : ReadsAt rd p (cellsList S)) : Whir.RunHeld rd p S := fun k hk ↦ by
  have := h k (by simp [cellsList]; omega)
  interval_cases k <;> exact this

/-- **The out-of-domain point's arm**, on words holding the run of the next root's permutation at
`rE` and the point at `oodE`, within a bound at least its frame. -/
theorem levelKid_ood (hR : B1.VerifySub.DeployedRuns cert) {n i : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32)
    (hi : i + 1 < levelCount n) {H : LevelHonest} {v : ℕ}
    (hB : LeanVM.Guest.Deployed.fs (spfName (levelVars n i)) ≤ v) {rE oodE : ℕ} {Lin : Layout}
    (hr : (rE, cellsList H.S2) ∈ Lin) (hood : (oodE, H.oodW (levelVars n i)) ∈ Lin) :
    CompleteAtFBT LeanVM.Guest.Deployed.fs cert 16
      (oodArms.getD (levelVars n i - leanPcsMuMin) 0) (fun _ ↦ Lin)
      [ptr rE, challengeOf H.S2, ptr oodE]
      (fun fp rets Lout ↦
        rets = [ptr (spfRunAt cert (levelVars n i) fp)] ∧
        Lout = [(spfRunAt cert (levelVars n i) fp, cellsList (H.S3 (levelVars n i)))])
      (LevelKidT H n i) v := by
  have hmu := (levelTables h16 h32 (show i < levelCount n by omega)).vars_bounds
  obtain ⟨hlo, hhi⟩ := hmu hi
  obtain ⟨ha, hc⟩ := lean_pcs_ood_placed hR hlo (by omega) hB H.S2 (ptr rE) (challengeOf H.S2) (ptr oodE)
    (fun _ ↦ Lin) fun _ rd _ hm ↦ ⟨runHeld_of_readsAt (hm _ hr), hm _ hood⟩
  rw [← oodArms_eq', ha]
  exact CompleteAtFBT.monoN hc fun rd t rets hn _ hT ↦
    ⟨1, by rw [hn, ← ha, oodArms_eq']; rfl, hT⟩

/-- **`is_zero`** of `λ`. -/
theorem levelKid_isZero {n i : ℕ} (H : LevelHonest) {v : ℕ}
    (hv : (Shp.leaf fn_idx% «is_zero» []).eval true wcertOf LeanVM.Guest.Deployed.fs = some v)
    (x : E) (Lin : Layout) :
    CompleteAtFBT LeanVM.Guest.Deployed.fs cert 16 fn_idx% «is_zero» (fun _ ↦ Lin) [x]
      (fun _ ↦ Returns [zeroOf x]) (LevelKidT H n i) v :=
  CompleteAtFBT.monoN (Lin := fun _ ↦ Lin) (is_zero_placed x Lin hv) fun _ _ _ hn _ hT ↦ ⟨3, hn, hT⟩

/-- **`lean_pcs_power`** of `λ` at the level's queries. -/
theorem levelKid_power {n i : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) (hi : i < levelCount n)
    (H : LevelHonest) {v : ℕ}
    (hv : (Shp.leaf fn_idx% «lean_pcs_power» []).eval true wcertOf LeanVM.Guest.Deployed.fs = some v)
    (x : E) (Lin : Layout) :
    CompleteAtFBT LeanVM.Guest.Deployed.fs cert 16 fn_idx% «lean_pcs_power» (fun _ ↦ Lin)
      [x, gen ^ levelQueries n i] (fun _ ↦ Returns [x ^ levelQueries n i]) (LevelKidT H n i) v := by
  have hQlt := (levelTables h16 h32 hi).queries_lt
  obtain ⟨v', hv', hc⟩ := lean_pcs_power_placed x hQlt Lin
  obtain rfl : v' = v := Option.some.inj (hv'.symm.trans hv)
  exact CompleteAtFBT.monoN (Lin := fun _ ↦ Lin) hc fun _ _ _ hn _ hT ↦ ⟨5, hn, hT⟩

end
end LeanVM.Guest.B1.LeanPcs
