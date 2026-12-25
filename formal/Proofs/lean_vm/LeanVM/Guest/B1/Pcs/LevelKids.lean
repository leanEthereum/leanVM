/-
  LeanVM.Guest.B1.Pcs.LevelKids

  `pcs_level`'s callees at the accepted level's words, each complete by a tree of the one predicate
  `LevelKidT`.
-/

module

public import LeanVM.Guest.B1.Pcs.LevelNode
public import LeanVM.Guest.B1.Pcs.LevelLeaves
public import LeanVM.Guest.B1.VerifySub.DeployedRuns
import Mathlib.Tactic.IntervalCases

/-!
# `pcs_level`'s callees

`completeAt_flatGRBK` takes the callees complete by trees of one predicate. Here each callee of
`pcs_level` is so, at the accepted level `H`, by trees of `LevelKidT`: the fold rounds
(`levelKid_fold`), the out-of-domain point (`levelKid_ood`), the positions (`levelKid_pos`, their
windows' pointers `levelWinPtrs`), `is_zero` (`levelKid_isZero`), the tree (`levelKid_tree`) and
`pcs_power` (`levelKid_power`), each within the bound of its entry of the level's shape.
-/

namespace LeanVM.Guest.B1.Pcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.B1 LeanVM.Guest.Memory
open LeanVM.Core.Value LeanVM.Core.Memory LeanVM.Guest.Budget LeanVM.Guest.Count
open LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier hiding Layout
open LeanVM.Protocol.Compile (challengeOf)
open LeanVM.Guest.B1.Main (Layout MemL RegionL)
open LeanVM.Guest.B1.VerifySub (ptr)
open LeanVM.Guest.B1.Whir (zeroOf)
open LeanPcs

@[expose] public section

variable {cert : FnId → V → ℕ}

private theorem runHeld_of_readsAt {rd : Reader} {p : E} {S : KeccakState}
    (h : ReadsAt rd p (cellsList S)) : Whir.RunHeld rd p S := fun k hk ↦ by
  have := h k (by simp [cellsList]; omega)
  interval_cases k <;> exact this

/-- **The fold rounds' arm**, on words holding the sponge, the rounds' words, the challenges and
the tables. -/
theorem levelKid_fold (hR : B1.VerifySub.DeployedRuns cert) {n i : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) (hi : i + 1 <
    levelCount n)
    {H : LevelHonest} (hok : H.Ok n i) {v : ℕ}
    (hv : (armShp pcsFoldArms (levelFoldGrind n i) [(5, levelFold i)]).eval true wcertOf
      LeanVM.Guest.Deployed.fs = some v)
    {fsE curE ptE sqE : ℕ} {Lin : Layout} (hS : (fsE, cellsList H.S) ∈ Lin)
    (hcur : (curE, foldWords (levelFoldGrind n i) H.rounds) ∈ Lin) (hal : (ptE, H.alphas) ∈ Lin)
    (hsq : (sqE, expTabAllWords) ∈ Lin) :
    CompleteAtFBT LeanVM.Guest.Deployed.fs cert 16
      (foldArms.getD (levelFoldGrind n i) 0) (fun _ ↦ Lin)
      [ptr fsE, ptr curE, H.claim, ptr ptE, ptr sqE * gen ^ winTabAt, gen ^ levelFold i]
      (fun _ ↦ RunOut H.S1 [] [ptr (curE + roundLen (levelFoldGrind n i) * levelFold i),
        H.claim1])
      (LevelKidT H n i) v := by
  obtain ⟨-, -, -, hGlt, -⟩ := levelTables h16 h32 (show i < levelCount n by omega)
  have hpos : 0 < levelFold i := by
    unfold levelFold
    split_ifs <;> decide
  have hne : H.rounds ≠ [] := fun h ↦ by
    have := hok.rounds
    rw [h] at this
    simp at this
    omega
  have h := pcs_fold_rounds_placed hR (b := levelFoldGrind n i) hGlt hne
    (by rw [hok.rounds]; exact lt_of_lt_of_le (levelFold_lt i) (by norm_num)) hok.run hS hcur hal
    (fun _ ↦ hsq)
  rw [hok.rounds] at h
  obtain ⟨v', hv', hc⟩ := h
  obtain rfl : v' = v := Option.some.inj (hv'.symm.trans hv)
  rw [← foldArms_eq]
  exact CompleteAtFBT.monoN (Lin := fun _ ↦ Lin) hc fun rd t rets hn _ hT ↦
    ⟨0, by omega, by rw [hn, foldArms_eq]; rfl, hT⟩

/-- **The out-of-domain point's arm**, on words holding the run of the next root's permutation at
`rE` and the point at `oodE`, within a bound at least its frame. -/
theorem levelKid_ood (hR : B1.VerifySub.DeployedRuns cert) {n i : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) (hi : i + 1 <
    levelCount n)
    {H : LevelHonest} {v : ℕ}
    (hB : LeanVM.Guest.Deployed.fs (spfName (levelVars n i)) ≤ v) {rE oodE : ℕ} {Lin : Layout}
    (hr : (rE, cellsList H.S2) ∈ Lin) (hood : (oodE, H.oodW (levelVars n i)) ∈ Lin) :
    CompleteAtFBT LeanVM.Guest.Deployed.fs cert 16
      (oodArms.getD (levelVars n i - pcsMuMin) 0) (fun _ ↦ Lin)
      [ptr rE, challengeOf H.S2, ptr oodE]
      (fun fp rets Lout ↦
        rets = [ptr (fp + cert (spfName (levelVars n i))
          (.n (16 * (levelVars n i - 2) + 13)))] ∧
        Lout = [(fp + cert (spfName (levelVars n i))
          (.n (16 * (levelVars n i - 2) + 13)), cellsList (H.S3 (levelVars n i)))])
      (LevelKidT H n i) v := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hmu⟩ :=
    levelTables h16 h32 (show i < levelCount n by omega)
  obtain ⟨hlo, hhi⟩ := hmu hi
  obtain ⟨ha, hc⟩ := pcs_ood_placed hR hlo (by omega) hB H.S2 (ptr rE) (challengeOf H.S2) (ptr oodE)
    (fun _ ↦ Lin) fun _ rd _ hm ↦ ⟨runHeld_of_readsAt (hm _ hr), hm _ hood⟩
  rw [← oodArms_eq', ha]
  exact CompleteAtFBT.monoN hc fun rd t rets hn _ hT ↦
    ⟨1, by omega, by rw [hn, ← ha, oodArms_eq']; rfl, hT⟩

/-- **The windows' pointers the positions' arm leaves in the query records**, the arm entered at
`p` with the helper's loop `loop`: position `k`'s is into the run of squeeze `k / (192 / d)`'s
decoder. -/
noncomputable def levelWinPtrs (cert : FnId → V → ℕ) (n i : ℕ) (loop : FnId) (p : ℕ) : List E :=
  (List.range (levelSqueezes n i * (192 / levelDepth n i))).map fun k ↦
    qwPtrAt cert (Whir.dqwName (levelDepth n i) (levelCapDepth n i))
      (lpDecPos LeanVM.Guest.Deployed.fs (pcsPositionsArms.getD (levelPair n i) 0) loop
        (levelSqueezes n i) (levelDepth n i) (levelCapDepth n i) p
        (k / (192 / levelDepth n i)))
      (levelDepth n i) (levelCapDepth n i) (k % (192 / levelDepth n i))

/-- **The positions' arm**, with `loop` the helper's loop, on words that hold, the arm entered at
`p`, the run of the query grind's permutation at `rE`, every squeeze's positions at `bufE`, from
`qWins` the pointers to the arm's decoders' runs, and the tables. -/
theorem levelKid_pos (hR : B1.VerifySub.DeployedRuns cert) {n i : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) (hi : i <
    levelCount n)
    (H : LevelHonest) {v : ℕ}
    (hv : (armShp pcsPositionsArms (levelPair n i) [(4, levelSqueezes n i)]).eval true wcertOf
      LeanVM.Guest.Deployed.fs = some v) :
    ∃ loop : FnId, ∀ (rE bufE sqE : ℕ) (L : ℕ → Layout),
      (∀ p, (rE, cellsList (H.Q (levelVars n i))) ∈ L p) →
      (∀ p, (bufE, levelPosW H n i) ∈ L p) →
      (∀ p, (bufE + qWins, levelWinPtrs cert n i loop p) ∈ L p) →
      (∀ p, (sqE, expTabAllWords) ∈ L p) →
      CompleteAtFBT LeanVM.Guest.Deployed.fs cert 16
        (positionsArms.getD (levelPair n i) 0) L
        [challengeOf (H.Q (levelVars n i)), ptr rE, ptr bufE, ptr sqE * gen ^ winTabAt,
          gen ^ levelSqueezes n i]
        (fun p rets Lout ↦
          rets = [lpLast LeanVM.Guest.Deployed.fs cert
            (pcsPositionsArms.getD (levelPair n i) 0) loop (levelSqueezes n i) (levelDepth n i)
            (levelCapDepth n i) p (ptr rE)] ∧
          Lout = lpRuns LeanVM.Guest.Deployed.fs cert
            (pcsPositionsArms.getD (levelPair n i) 0) loop (levelSqueezes n i) (levelDepth n i)
            (levelCapDepth n i) (H.Q (levelVars n i)) (H.word (levelVars n i)) p)
        (LevelKidT H n i) v := by
  obtain ⟨loop, h⟩ := pcs_positions_at hR h16 h32 hi hv
  refine ⟨loop, fun rE bufE sqE L hrun hpos hwins hsq ↦ ?_⟩
  have hc := h (H.Q (levelVars n i)) rE bufE sqE L hrun hpos hwins hsq
  rw [← positionsArms_eq]
  exact CompleteAtFBT.monoN hc fun rd t rets hn _ hT ↦
    ⟨2, by omega, by rw [hn, positionsArms_eq]; rfl, hT⟩

/-- **`is_zero`** of `λ`. -/
theorem levelKid_isZero {n i : ℕ} (H : LevelHonest) {v : ℕ}
    (hv : (Shp.leaf fn_idx% «is_zero» []).eval true wcertOf LeanVM.Guest.Deployed.fs = some v) (x : E)
    (Lin : Layout) :
    CompleteAtFBT LeanVM.Guest.Deployed.fs cert 16 fn_idx% «is_zero» (fun _ ↦ Lin) [x]
      (fun _ ↦ Returns [zeroOf x]) (LevelKidT H n i) v :=
  CompleteAtFBT.monoN (Lin := fun _ ↦ Lin) (is_zero_placed x Lin hv) fun rd t rets hn _ hT ↦
    ⟨3, by omega, hn, hT⟩

/-- **The tree**, on the words `LevelTreeKid` names. -/
theorem levelKid_tree {n i : ℕ} {H : LevelHonest} (htree : LevelTreeKid cert H n i) {v : ℕ}
    (hv : (treeShp n i).eval true wcertOf LeanVM.Guest.Deployed.fs = some v)
    {Lin : Layout} {sqE queriesE ptE : ℕ} {winsE : ℕ → ℕ}
    (hsq : (sqE, expTabAllWords) ∈ Lin) (hal : (ptE, H.alphas) ∈ Lin)
    (hpos : (queriesE, (levelPosW H n i).take (levelQueries n i)) ∈ Lin)
    (hwins : (queriesE + qWins, (List.range (levelQueries n i)).map fun s ↦ ptr (winsE s)) ∈
      Lin)
    (hmarks : (queriesE + qMark, H.marks) ∈ Lin) (hfolds : (queriesE + qFold, H.folds i) ∈ Lin)
    (hw : ∀ s < levelQueries n i,
      (winsE s, levelWinsW n i (H.pos (levelVars n i) (levelDepth n i) s)) ∈ Lin) :
    CompleteAtFBT LeanVM.Guest.Deployed.fs cert 16 (treeFn i) (fun _ ↦ Lin)
      ([ptr queriesE, ptr ptE, ptr sqE * gen ^ winTabAt] ++ treeShapeArgs n i)
      (fun _ ↦ Returns (digestOdd H.root)) (LevelKidT H n i) v := by
  obtain ⟨v', hv', hc⟩ := htree Lin sqE queriesE ptE winsE hsq hal hpos hwins hmarks hfolds hw
  obtain rfl : v' = v := Option.some.inj (hv'.symm.trans hv)
  exact CompleteAtFBT.monoN (Lin := fun _ ↦ Lin) hc fun rd t rets hn _ hT ↦
    ⟨4, by omega, hn, hT⟩

/-- **`pcs_power`** of `λ` at the level's queries. -/
theorem levelKid_power {n i : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) (hi : i < levelCount n)
    (H : LevelHonest) {v : ℕ}
    (hv : (Shp.leaf fn_idx% «pcs_power» []).eval true wcertOf LeanVM.Guest.Deployed.fs = some v)
    (x : E) (Lin : Layout) :
    CompleteAtFBT LeanVM.Guest.Deployed.fs cert 16 fn_idx% «pcs_power» (fun _ ↦ Lin)
      [x, gen ^ levelQueries n i] (fun _ ↦ Returns [x ^ levelQueries n i]) (LevelKidT H n i) v := by
  obtain ⟨-, hQlt, -⟩ := levelTables h16 h32 hi
  obtain ⟨v', hv', hc⟩ := pcs_power_placed x hQlt Lin
  obtain rfl : v' = v := Option.some.inj (hv'.symm.trans hv)
  exact CompleteAtFBT.monoN (Lin := fun _ ↦ Lin) hc fun rd t rets hn _ hT ↦
    ⟨5, by omega, hn, hT⟩

end
end LeanVM.Guest.B1.Pcs
