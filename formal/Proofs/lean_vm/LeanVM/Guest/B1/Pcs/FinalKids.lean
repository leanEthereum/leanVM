/-
  LeanVM.Guest.B1.Pcs.FinalKids

  `pcs_final`'s six callees, each placed at its entry of the final level's shape, on the words
  it reads.
-/

module

public import LeanVM.Guest.B1.Pcs.FinalAt
public import LeanVM.Guest.B1.Pcs.FinalLeaves
public import LeanVM.Guest.B1.Pcs.LevelLeaves
public import LeanVM.Guest.B1.Pcs.LevelNode
public import LeanVM.Guest.B1.VerifySub.DeployedRuns

/-!
# `pcs_final`'s callees

`completeAt_flatGRBK` composes a flat function from callees complete at the frame pointer. Each
callee of `pcs_final` is so, at the accepted final level `H`, at its entry of `finalKidNames`,
`finalKidShps` and `finalKidPops`.

* `finalKid_fold`, `finalKid_message`, `finalKid_tree`, `finalKid_checks`, `finalKid_closing`: the
  fold rounds, the final polynomial's message, the tree (from `LevelTreeKid`), the queries' checks
  and the closing, each `PlacedAt` on the entries it reads.
* `finalKid_positions`: the positions' arm, complete at the frame pointer on words that hold its
  decoders' pointers.
* `finalKid_at`, `finalKid_runAt`: a placed callee as a callee of the node, within its entry's
  words; where it returns a pointer to a run it wrote, the run's address is a function of its
  frame pointer.
-/

namespace LeanVM.Guest.B1.Pcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Core.Value LeanVM.Core.Memory LeanVM.Guest.Memory LeanVM.Guest.Budget LeanVM.Guest.Count
open LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier hiding Layout
open LeanVM.Protocol.Compile (challengeOf)
open LeanVM.Guest.B1.Main (Layout MemL RegionL)
open LeanVM.Guest.B1.VerifySub (ptr)
open LeanPcs

@[expose] public section

variable {cert : FnId → V → ℕ}

/-- The final level folds `PCS_FOLD` variables. -/
theorem levelFold_last {n : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) :
    levelFold (levelCount n - 1) = pcsFold := by
  obtain ⟨hc2, -⟩ := levelCount_bounds h16 h32
  have hf := constTables.fold_eq
  rw [hf]
  simp [levelFold, show levelCount n - 1 ≠ 0 by omega]

/-- **The fold rounds' arm**, on words holding the sponge, the rounds' words, the challenges and
the tables. -/
theorem finalKid_fold (hR : B1.VerifySub.DeployedRuns cert) {n : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32)
    {H : FinalHonest} (hok : H.Ok n) {fsE curE ptE sqE : ℕ} {Lin : Layout}
    (hS : (fsE, cellsList H.S) ∈ Lin)
    (hcur : (curE, foldWords (levelFoldGrind n (levelCount n - 1)) H.rounds) ∈ Lin)
    (hal : (ptE, H.alphas) ∈ Lin) (hsq : (sqE, expTabAllWords) ∈ Lin) :
    PlacedAt cert ((finalKidNames n).getD 0 0) Lin
      [ptr fsE, ptr curE, H.claim, ptr ptE, ptr sqE * gen ^ winTabAt, gen ^ pcsFold]
      (RunOut H.S1 [] [ptr (curE + roundLen (levelFoldGrind n (levelCount n - 1)) * pcsFold),
        H.claim1])
      ((finalKidShps n).getD 0 (.skip 0)) ((finalKidPops n H.openings).getD 0 []) := by
  obtain ⟨hc2, -⟩ := levelCount_bounds h16 h32
  have hGlt := (levelTables h16 h32 (show levelCount n - 1 < levelCount n by omega)).grind_lt
  have hfold := levelFold_last h16 h32
  have hne : H.rounds ≠ [] := fun h ↦ by
    have := hok.rounds
    rw [h, List.length_nil] at this
    exact absurd this (by decide)
  have h := pcs_fold_rounds_placed hR (b := levelFoldGrind n (levelCount n - 1)) hGlt hne
    (by rw [hok.rounds, ← hfold]; exact lt_of_lt_of_le (levelFold_lt _) (by norm_num)) hok.run hS
    hcur hal (fun _ ↦ hsq)
  rw [hok.rounds] at h
  have e : foldArms.getD (levelFoldGrind n (levelCount n - 1)) 0 =
      pcsFoldArms.getD (levelFoldGrind n (levelCount n - 1)) 0 := by rw [foldArms_eq]
  show PlacedAt cert (foldArms.getD _ 0) Lin _ _
    (armShp pcsFoldArms _ [(5, levelFold (levelCount n - 1))]) []
  rw [e, hfold]
  exact h

/-- **The final polynomial's message**, on words holding the sponge after the fold rounds, the
polynomial and the query nonce in the stream, and the polynomial's buffer. -/
theorem finalKid_message (hR : B1.VerifySub.DeployedRuns cert) {n : ℕ} (h16 : 16 ≤ n)
    (h32 : n ≤ 32) {H : FinalHonest} (hok : H.Ok n) {t1E cur1E fmsgE : ℕ} {Lin : Layout}
    (ht1 : (t1E, cellsList H.S1) ∈ Lin) (hcur : (cur1E, H.fold ++ [H.nn]) ∈ Lin)
    (hmsg : (fmsgE, H.fold) ∈ Lin) :
    PlacedAt cert ((finalKidNames n).getD 1 0) Lin [ptr t1E, ptr cur1E, ptr fmsgE]
      (RunOut H.Q [challengeOf H.Q, powLane H.Q] [ptr (cur1E + (2 ^ residualVars n + 1))])
      ((finalKidShps n).getD 1 (.skip 0)) ((finalKidPops n H.openings).getD 1 []) :=
  opening_message_placed hR h16 h32 H hok ht1 hcur hmsg

/-- **The positions' arm**, with `loop` the helper's loop, on words that hold, the arm entered at
`p`, the run of the query nonce's permutation at `rE`, every squeeze's positions at `bufE`, from
`qWins` the pointers to the arm's decoders' runs, and the tables. -/
theorem finalKid_positions (hR : B1.VerifySub.DeployedRuns cert) {n : ℕ} (h16 : 16 ≤ n)
    (h32 : n ≤ 32) (H : FinalHonest) {v : ℕ}
    (hv : ((finalKidShps n).getD 2 (.skip 0)).eval true wcertOf LeanVM.Guest.Deployed.fs = some v) :
    ∃ loop : FnId, ∀ (rE bufE sqE : ℕ) (L : ℕ → Layout),
      (∀ p, (rE, cellsList H.Q) ∈ L p) → (∀ p, (bufE, finalPosW H n) ∈ L p) →
      (∀ p, (bufE + qWins, levelWinPtrs cert n (levelCount n - 1) loop p) ∈ L p) →
      (∀ p, (sqE, expTabAllWords) ∈ L p) →
      CompleteAtFBT LeanVM.Guest.Deployed.fs cert 16 ((finalKidNames n).getD 2 0) L
        [challengeOf H.Q, ptr rE, ptr bufE, ptr sqE * gen ^ winTabAt,
          gen ^ levelSqueezes n (levelCount n - 1)]
        (fun p rets Lout ↦
          rets = [lpLast LeanVM.Guest.Deployed.fs cert
            (pcsPositionsArms.getD (levelPair n (levelCount n - 1)) 0) loop
            (levelSqueezes n (levelCount n - 1)) (levelDepth n (levelCount n - 1))
            (levelCapDepth n (levelCount n - 1)) p (ptr rE)] ∧
          Lout = lpRuns LeanVM.Guest.Deployed.fs cert
            (pcsPositionsArms.getD (levelPair n (levelCount n - 1)) 0) loop
            (levelSqueezes n (levelCount n - 1)) (levelDepth n (levelCount n - 1))
            (levelCapDepth n (levelCount n - 1)) H.Q H.word p)
        (FinalKidT H.openings n) v := by
  obtain ⟨hc2, -⟩ := levelCount_bounds h16 h32
  obtain ⟨loop, h⟩ := pcs_positions_at hR h16 h32
    (show levelCount n - 1 < levelCount n by omega) hv
  refine ⟨loop, fun rE bufE sqE L hrun hpos hwins hsq ↦ ?_⟩
  have hc := h H.Q rE bufE sqE L hrun hpos hwins hsq
  have e : (finalKidNames n).getD 2 0 =
      pcsPositionsArms.getD (levelPair n (levelCount n - 1)) 0 := by
    show positionsArms.getD _ 0 = _
    rw [positionsArms_eq]
  rw [e]
  exact CompleteAtFBT.monoN hc fun rd t rets hn _ hT ↦ ⟨2, by rw [hn, e], hT⟩

/-- **The tree**, on the words `LevelTreeKid` names. -/
theorem finalKid_tree {n : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) {H : FinalHonest}
    (htree : LevelTreeKid cert n (levelCount n - 1) H.openings H.alphas H.root
      (H.pos (levelDepth n (levelCount n - 1)))) {Lin : Layout} {sqE queriesE ptE : ℕ}
    {winsE : ℕ → ℕ} (hsq : (sqE, expTabAllWords) ∈ Lin) (hal : (ptE, H.alphas) ∈ Lin)
    (hwins : (queriesE + qWins,
      (List.range (levelQueries n (levelCount n - 1))).map fun s ↦ ptr (winsE s)) ∈ Lin)
    (hmarks : (queriesE + qMark, H.marks) ∈ Lin)
    (hfolds : (queriesE + qFold, H.folds (levelCount n - 1)) ∈ Lin)
    (hw : ∀ s < levelQueries n (levelCount n - 1),
      (winsE s, levelWinsW n (levelCount n - 1)
        (H.pos (levelDepth n (levelCount n - 1)) s)) ∈ Lin) :
    PlacedAt cert ((finalKidNames n).getD 3 0) Lin
      ([ptr queriesE, ptr ptE, ptr sqE * gen ^ winTabAt] ++ treeShapeArgs n (levelCount n - 1))
      (Returns (digestOdd H.root)) ((finalKidShps n).getD 3 (.skip 0))
      ((finalKidPops n H.openings).getD 3 []) := by
  have h := htree Lin sqE queriesE ptE winsE hsq hal hwins hmarks hfolds hw
  have h2 := (levelCount_bounds h16 h32).1
  rw [treeFn, ite_eq_right (show ¬levelCount n - 1 = 0 by omega)] at h
  exact h

/-- **The queries' checks**, on words holding the queries' positions, their folds and the
polynomial. -/
theorem finalKid_checks {n : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) {H : FinalHonest} (hok : H.Ok n)
    {queriesE fmsgE : ℕ} {Lin : Layout}
    (hq : (queriesE, (finalPosW H n).take (levelQueries n (levelCount n - 1))) ∈ Lin)
    (hf : (queriesE + qFold, H.folds (levelCount n - 1)) ∈ Lin)
    (hmsg : (fmsgE, H.fold) ∈ Lin) :
    PlacedAt cert ((finalKidNames n).getD 4 0) Lin
      [ptr queriesE, ptr fmsgE, gen ^ levelQueries n (levelCount n - 1)] (Returns [0])
      ((finalKidShps n).getD 4 (.skip 0)) ((finalKidPops n H.openings).getD 4 []) :=
  pcs_final_folds_placed h16 h32 H hok hq hf hmsg

/-- **The closing**, on words holding the sponge the positions left, the rounds' words, their
challenges and the polynomial. -/
theorem finalKid_closing (hR : B1.VerifySub.DeployedRuns cert) {n : ℕ} (h16 : 16 ≤ n)
    (h32 : n ≤ 32) {H : FinalHonest} (hok : H.Ok n) {sE curE tlE fmsgE : ℕ} {Lin : Layout}
    (hS : (sE, cellsList (H.S5 (levelSqueezes n (levelCount n - 1)))) ∈ Lin)
    (hcur : (curE, foldWords 0 H.crounds) ∈ Lin) (htl : (tlE, H.tail) ∈ Lin)
    (hmsg : (fmsgE, H.fold) ∈ Lin) :
    PlacedAt cert ((finalKidNames n).getD 5 0) Lin
      [ptr sE, ptr curE, H.claim1, ptr tlE, ptr fmsgE]
      (Returns [H.claimF, multilinearEval H.fold H.tail]) ((finalKidShps n).getD 5 (.skip 0))
      ((finalKidPops n H.openings).getD 5 []) := by
  obtain ⟨-, hY1, hY5⟩ := levelVars_last h16 h32
  have h := pcs_closing_placed hR (i := residualVars n - 1) (by omega)
    (by rw [hok.crounds]; omega) hok.close (by rw [hok.fold, Nat.sub_add_cancel hY1]) hS hcur
    htl hmsg
  have e : (closingTable.map (·.2)).getD (residualVars n - 1) 0 =
      pcsClosingArms.getD (residualVars n - 1) 0 := by rw [closingArms_eq]
  show PlacedAt cert ((closingTable.map (·.2)).getD _ 0) Lin _ _ (armShp pcsClosingArms _ []) []
  rw [e]
  exact h

/-- **A placed callee is callee `j` of `pcs_final`**: complete at the frame pointer by trees of
`FinalKidT`, within callee `j`'s words `v`. -/
theorem finalKid_at {openings : List LeanPcs.Opening} {n j : ℕ} {Lin : Layout}
    {args : List E} {Out : List E → Layout → Prop} {v : ℕ}
    (hv : ((finalKidShps n).getD j (.skip 0)).eval true wcertOf LeanVM.Guest.Deployed.fs = some v)
    (h : PlacedAt cert ((finalKidNames n).getD j 0) Lin args Out ((finalKidShps n).getD j (.skip 0))
      ((finalKidPops n openings).getD j [])) :
    CompleteAtFBT LeanVM.Guest.Deployed.fs cert 16 ((finalKidNames n).getD j 0)
      (fun _ ↦ Lin) args (fun _ ↦ Out) (FinalKidT openings n) v := by
  obtain ⟨v', hv', hc⟩ := h
  obtain rfl : v' = v := Option.some.inj (hv'.symm.trans hv)
  exact CompleteAtFBT.monoN (fun fp ↦ hc fp) fun _ _ _ hn _ hp ↦ ⟨j, hn, hp⟩

/-- **A placed callee that returns a pointer to a run it wrote is callee `j` of `pcs_final`**,
within callee `j`'s words `v`: the run's address is a function of its frame pointer. -/
theorem finalKid_runAt {openings : List LeanPcs.Opening} {n j : ℕ} {Lin : Layout}
    {args : List E} {S : KeccakState} {pre post : List E} {v : ℕ}
    (hv : ((finalKidShps n).getD j (.skip 0)).eval true wcertOf LeanVM.Guest.Deployed.fs = some v)
    (h : PlacedAt cert ((finalKidNames n).getD j 0) Lin args (RunOut S pre post)
      ((finalKidShps n).getD j (.skip 0)) ((finalKidPops n openings).getD j [])) :
    ∃ q : ℕ → ℕ, CompleteAtFBT LeanVM.Guest.Deployed.fs cert 16
      ((finalKidNames n).getD j 0) (fun _ ↦ Lin) args
      (fun fp rets L ↦ rets = pre ++ ofK (addressOfIndex (q fp)) :: post ∧
        L = [(q fp, cellsList S)]) (FinalKidT openings n) v := by
  obtain ⟨v', hv', hc⟩ := h
  obtain rfl : v' = v := Option.some.inj (hv'.symm.trans hv)
  obtain ⟨q, hq⟩ := CompleteAtDTBR.chooseRun hc
  exact ⟨q, CompleteAtFBT.monoN hq fun _ _ _ hn _ hp ↦ ⟨j, hn, hp⟩⟩

end
end LeanVM.Guest.B1.Pcs
