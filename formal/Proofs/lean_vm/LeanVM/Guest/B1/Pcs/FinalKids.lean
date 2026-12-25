/-
  LeanVM.Guest.B1.Pcs.FinalKids

  `pcs_final`'s eight callees, each placed at its entry of the final level's shape, on the words
  it reads.
-/

module

public import LeanVM.Guest.B1.Pcs.FinalGlue
public import LeanVM.Guest.B1.Pcs.FinalLeaves
public import LeanVM.Guest.B1.Pcs.LevelLeaves
public import LeanVM.Guest.B1.Pcs.LevelNode
public import LeanVM.Guest.B1.VerifySub.DeployedRuns

/-!
# `pcs_final`'s callees

`completeAt_flatGRBK` composes a flat function from callees complete at the frame pointer. Each
callee of `pcs_final` is so, at the accepted final level `H`, at its entry of `finalKidNames`,
`finalKidShps` and `finalKidPops`.

* `finalKid0`, `finalKid1`, `finalKid3` to `finalKid7`: the fold rounds, the final polynomial's
  message, the scaled copy, the tree (from `FinalTreeKid`), the queries' checks, the closing rounds
  and the polynomial's evaluation, each `PlacedAt` on the entries it reads.
* `finalWinPtrs`, `finalKid2`: the positions' arm, complete at the frame pointer on words that
  hold its decoders' pointers.
* `finalKid_run`: a callee that returns a pointer to a run it wrote, as a callee of the node: the
  run's address a function of its frame pointer.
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
  obtain ⟨-, -, -, -, -, hf, -⟩ := constTables
  rw [hf]
  simp [levelFold, show levelCount n - 1 ≠ 0 by omega]

/-- **The fold rounds' arm**, on words holding the sponge, the rounds' words, the challenges and
the tables. -/
theorem finalKid0 (hR : B1.VerifySub.DeployedRuns cert) {n : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) {H : FinalHonest}
    (hok : H.Ok n)
    {fsE curE ptE sqE : ℕ} {Lin : Layout} (hS : (fsE, cellsList H.S) ∈ Lin)
    (hcur : (curE, foldWords (levelFoldGrind n (levelCount n - 1)) H.rounds) ∈ Lin)
    (hal : (ptE, H.alphas) ∈ Lin) (hsq : (sqE, expTabAllWords) ∈ Lin) :
    PlacedAt cert ((finalKidNames n).getD 0 0) Lin
      [ptr fsE, ptr curE, H.claim, ptr ptE, ptr sqE * gen ^ winTabAt, gen ^ pcsFold]
      (RunOut H.S1 [] [ptr (curE + roundLen (levelFoldGrind n (levelCount n - 1)) * pcsFold),
        H.claim1])
      ((finalKidShps n).getD 0 (.skip 0)) ((finalKidPops n H.openings).getD 0 []) := by
  obtain ⟨hc2, -⟩ := levelCount_bounds h16 h32
  obtain ⟨-, -, -, hGlt, -⟩ := levelTables h16 h32 (show levelCount n - 1 < levelCount n by omega)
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
theorem finalKid1 (hR : B1.VerifySub.DeployedRuns cert) {n : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) {H : FinalHonest}
    (hok : H.Ok n)
    {t1E cur1E fmsgE : ℕ} {Lin : Layout} (ht1 : (t1E, cellsList H.S1) ∈ Lin)
    (hcur : (cur1E, H.fold ++ [H.nn]) ∈ Lin) (hmsg : (fmsgE, H.fold) ∈ Lin) :
    PlacedAt cert ((finalKidNames n).getD 1 0) Lin [ptr t1E, ptr cur1E, ptr fmsgE]
      (RunOut H.Q [challengeOf H.Q, powLane H.Q] [ptr (cur1E + (2 ^ residualVars n + 1))])
      ((finalKidShps n).getD 1 (.skip 0)) ((finalKidPops n H.openings).getD 1 []) :=
  opening_message_placed hR h16 h32 H hok ht1 hcur hmsg

/-- **The windows' pointers the positions' arm leaves in the query records**, the arm entered at
`p` with the helper's loop `loop`: position `k`'s is into the run of squeeze `k / (192 / d)`'s
decoder. -/
noncomputable def finalWinPtrs (cert : FnId → V → ℕ) (n : ℕ) (loop : FnId) (p : ℕ) : List E :=
  (List.range (levelSqueezes n (levelCount n - 1) *
    (192 / levelDepth n (levelCount n - 1)))).map fun k ↦
      qwPtrAt cert
        (Whir.dqwName (levelDepth n (levelCount n - 1)) (levelCapDepth n (levelCount n - 1)))
        (lpDecPos LeanVM.Guest.Deployed.fs
          (pcsPositionsArms.getD (levelPair n (levelCount n - 1)) 0) loop
          (levelSqueezes n (levelCount n - 1)) (levelDepth n (levelCount n - 1))
          (levelCapDepth n (levelCount n - 1)) p
          (k / (192 / levelDepth n (levelCount n - 1))))
        (levelDepth n (levelCount n - 1)) (levelCapDepth n (levelCount n - 1))
        (k % (192 / levelDepth n (levelCount n - 1)))

/-- **The positions' arm**, with `loop` the helper's loop, on words that hold, the arm entered at
`p`, the run of the query nonce's permutation at `rE`, every squeeze's positions at `bufE`, from
`qWins` the pointers to the arm's decoders' runs, and the tables. -/
theorem finalKid2 (hR : B1.VerifySub.DeployedRuns cert) {n : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) (H : FinalHonest) {v : ℕ}
    (hv : ((finalKidShps n).getD 2 (.skip 0)).eval true wcertOf LeanVM.Guest.Deployed.fs = some v) :
    ∃ loop : FnId, ∀ (rE bufE sqE : ℕ) (L : ℕ → Layout),
      (∀ p, (rE, cellsList H.Q) ∈ L p) → (∀ p, (bufE, finalPosW H n) ∈ L p) →
      (∀ p, (bufE + qWins, finalWinPtrs cert n loop p) ∈ L p) →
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
  exact CompleteAtFBT.monoN hc fun rd t rets hn _ hT ↦ ⟨2, by omega, by rw [hn, e], hT⟩

/-- **The scaled copy**, on words holding the polynomial and its scaled copy. -/
theorem finalKid3 {n : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) {H : FinalHonest} (hok : H.Ok n)
    {fmsgE hsE : ℕ} {Lin : Layout} (hmsg : (fmsgE, H.fold) ∈ Lin)
    (hhs : (hsE, finalHsW H n) ∈ Lin) :
    PlacedAt cert ((finalKidNames n).getD 3 0) Lin [ptr fmsgE, ptr hsE] (Returns [0])
      ((finalKidShps n).getD 3 (.skip 0)) ((finalKidPops n H.openings).getD 3 []) :=
  pcs_final_scaled_placed h16 h32 H hok hmsg hhs

/-- **The tree**, on the words `FinalTreeKid` names. -/
theorem finalKid4 {n : ℕ} {H : FinalHonest} (htree : FinalTreeKid cert H n) {Lin : Layout}
    {sqE queriesE ptE : ℕ} {winsE : ℕ → ℕ} (hsq : (sqE, expTabAllWords) ∈ Lin)
    (hal : (ptE, H.alphas) ∈ Lin)
    (hpos : (queriesE, (finalPosW H n).take (levelQueries n (levelCount n - 1))) ∈ Lin)
    (hwins : (queriesE + qWins,
      (List.range (levelQueries n (levelCount n - 1))).map fun s ↦ ptr (winsE s)) ∈ Lin)
    (hmarks : (queriesE + qMark, H.marks) ∈ Lin)
    (hfolds : (queriesE + qFold, H.folds (levelCount n - 1)) ∈ Lin)
    (hw : ∀ s < levelQueries n (levelCount n - 1),
      (winsE s, levelWinsW n (levelCount n - 1)
        (H.pos (levelDepth n (levelCount n - 1)) s)) ∈ Lin) :
    PlacedAt cert ((finalKidNames n).getD 4 0) Lin
      ([ptr queriesE, ptr ptE, ptr sqE * gen ^ winTabAt] ++ treeShapeArgs n (levelCount n - 1))
      (Returns (digestOdd H.root)) ((finalKidShps n).getD 4 (.skip 0))
      ((finalKidPops n H.openings).getD 4 []) :=
  htree Lin sqE queriesE ptE winsE hsq hal hpos hwins hmarks hfolds hw

/-- **The queries' checks**, on words holding the queries' positions, their folds and the scaled
copy. -/
theorem finalKid5 {n : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) {H : FinalHonest} (hok : H.Ok n)
    {queriesE hsE : ℕ} {Lin : Layout}
    (hq : (queriesE, (finalPosW H n).take (levelQueries n (levelCount n - 1))) ∈ Lin)
    (hf : (queriesE + qFold, H.folds (levelCount n - 1)) ∈ Lin)
    (hhs : (hsE, finalHsW H n) ∈ Lin) :
    PlacedAt cert ((finalKidNames n).getD 5 0) Lin
      [ptr queriesE, ptr hsE, gen ^ levelQueries n (levelCount n - 1)] (Returns [0])
      ((finalKidShps n).getD 5 (.skip 0)) ((finalKidPops n H.openings).getD 5 []) :=
  pcs_final_folds_placed h16 h32 H hok hq hf hhs

/-- **The closing rounds**, on words holding the sponge the positions left, the rounds' words and
their challenges. -/
theorem finalKid6 (hR : B1.VerifySub.DeployedRuns cert) {n : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) {H : FinalHonest}
    (hok : H.Ok n)
    {sE curE tlE : ℕ} {Lin : Layout}
    (hS : (sE, cellsList (H.S5 (levelSqueezes n (levelCount n - 1)))) ∈ Lin)
    (hcur : (curE, foldWords 0 H.crounds) ∈ Lin) (htl : (tlE, H.tail) ∈ Lin) :
    PlacedAt cert ((finalKidNames n).getD 6 0) Lin [ptr sE, ptr curE, H.claim1, ptr tlE]
      (RunOut H.S2 [] [H.claimF]) ((finalKidShps n).getD 6 (.skip 0))
      ((finalKidPops n H.openings).getD 6 []) := by
  obtain ⟨-, hY1, hY5⟩ := levelVars_last h16 h32
  have h := pcs_closing_placed hR (i := residualVars n - 1) (by omega)
    (by rw [hok.crounds]; omega) hok.close hS hcur htl
  have e : (closingTable.map (·.2)).getD (residualVars n - 1) 0 =
      pcsClosingArms.getD (residualVars n - 1) 0 := by rw [closingArms_eq]
  show PlacedAt cert ((closingTable.map (·.2)).getD _ 0) Lin _ _ (armShp pcsClosingArms _ []) []
  rw [e]
  exact h

/-- **The polynomial at the closing challenges**, on words holding the polynomial and the
challenges. -/
theorem finalKid7 {n : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) {H : FinalHonest} (hok : H.Ok n)
    {fmsgE tlE : ℕ} {Lin : Layout} (hmsg : (fmsgE, H.fold) ∈ Lin) (htl : (tlE, H.tail) ∈ Lin) :
    PlacedAt cert ((finalKidNames n).getD 7 0) Lin [ptr fmsgE, ptr tlE]
      (Returns [multilinearEval H.fold H.tail]) ((finalKidShps n).getD 7 (.skip 0))
      ((finalKidPops n H.openings).getD 7 []) :=
  fold_final_msg_placed h16 h32 H hok hmsg htl

/-- **A placed callee that returns a pointer to a run it wrote is callee `j` of `pcs_final`**:
complete at the frame pointer by trees of `FinalKidT`, the run's address a function of the frame
pointer. -/
theorem finalKid_run {openings : List LeanPcs.Opening} {n j : ℕ} (hj : j < 8) {Lin : Layout}
    {args : List E} {S : KeccakState} {pre post : List E}
    (h : PlacedAt cert ((finalKidNames n).getD j 0) Lin args (RunOut S pre post)
      ((finalKidShps n).getD j (.skip 0)) ((finalKidPops n openings).getD j [])) :
    ∃ (v : ℕ) (q : ℕ → ℕ),
      ((finalKidShps n).getD j (.skip 0)).eval true wcertOf LeanVM.Guest.Deployed.fs = some v ∧
      CompleteAtFBT LeanVM.Guest.Deployed.fs cert 16 ((finalKidNames n).getD j 0)
        (fun _ ↦ Lin) args
        (fun fp rets L ↦ rets = pre ++ ofK (addressOfIndex (q fp)) :: post ∧
          L = [(q fp, cellsList S)]) (FinalKidT openings n) v := by
  obtain ⟨v, hv, hc⟩ := h
  obtain ⟨q, hq⟩ := CompleteAtDTBR.chooseRun hc
  exact ⟨v, q, hv, CompleteAtFBT.monoN hq fun rd t _ hn _ hp ↦ ⟨j, hj, hn, hp⟩⟩

end
end LeanVM.Guest.B1.Pcs
