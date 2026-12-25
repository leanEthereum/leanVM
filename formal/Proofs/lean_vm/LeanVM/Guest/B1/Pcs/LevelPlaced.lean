/-
  LeanVM.Guest.B1.Pcs.LevelPlaced

  `pcs_level` is complete, placed: the composition of its six callees at its honest valuation.
-/

module

public import LeanVM.Guest.B1.Pcs.LevelVal
public import LeanVM.Guest.B1.Pcs.LevelCount
public import LeanVM.Guest.B1.Pcs.LevelAt
public import LeanVM.Guest.B1.Place.ArmLay
public import LeanVM.Guest.B1.VerifySub.DeployedRuns
import LeanVM.Guest.B1.Place.ArmKidsMem
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«pcs_level__L»
import LeanVM.Core.Value.Bits
import Mathlib.Tactic.Set

/-!
# `pcs_level`, placed

`pcs_level` is a flat body of six calls with two `HeapBuf`s and three permutations' runs in its
frame. `completeAt_flatGRBK` composes its callees at the honest valuation.

* `levelFoldL`, `levelOodL`, `levelPosL`, `levelTreeL`: the words each callee reads; `levelKidsG`:
  the six callees.
* `levelBuf_nums`, `levelBuf_reads`: the query records' buffer's lengths and the runs inside it.
* **`pcs_level_placed_of_tree`**: `PcsLevelPlaced H n i`, from the accepted level, its tree's
  placed statement (`LevelTreeKid`) and its shape's words.
-/

namespace LeanVM.Guest.B1.Pcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.B1 LeanVM.Guest.Memory
open LeanVM.Core.Value LeanVM.Core.Memory LeanVM.Guest.Budget LeanVM.Guest.Count
open LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier hiding Layout
open LeanVM.Protocol.Compile (dsObserve dsPowNonce challengeOf)
open LeanVM.Guest.B1.Main (Layout MemL RegionL)
open LeanVM.Guest.B1.VerifySub (ptr cellsList_length)
open LeanVM.Guest.B1.Whir (osParams zeroOf queryGrind FnIs dqwName)
open LeanPcs

@[expose] public noncomputable section

variable {cert : FnId → V → ℕ}

/-! ## The callees' words -/

/-- The fold rounds' words: the sponge, the rounds' words, the challenges, the tables. -/
def levelFoldL (H : LevelHonest) (n i ptE sqE fsE curE : ℕ) : Layout :=
  [(fsE, cellsList H.S), (curE, foldWords (levelFoldGrind n i) H.rounds), (ptE, H.alphas),
    (sqE, expTabAllWords)]

/-- The out-of-domain point's words: the next root's permutation's run and the point. -/
def levelOodL (cert : FnId → V → ℕ) (H : LevelHonest) (n i fp : ℕ) : Layout :=
  [(levelRootRunAt cert i fp, cellsList H.S2), (levelOodAt i fp, H.oodW (levelVars n i))]

/-- The positions' words, the arm entered at `p`: the query grind's permutation's run, the
positions, the pointers to the arm's decoders' runs, the tables. -/
def levelPosL (cert : FnId → V → ℕ) (H : LevelHonest) (n i : ℕ) (loop : FnId) (sqE fp p : ℕ) :
    Layout :=
  [(levelQueryRunAt cert i fp, cellsList (H.Q (levelVars n i))),
    (levelQueriesAt i fp, levelPosW H n i),
    (levelQueriesAt i fp + qWins, levelWinPtrs cert n i loop p), (sqE, expTabAllWords)]

/-- The tree's words, the positions' arm entered at `p`: the tables, the challenges, the queries'
windows' pointers, marks and folds, and each query's windows. -/
def levelTreeL (cert : FnId → V → ℕ) (H : LevelHonest) (n i : ℕ) (loop : FnId)
    (ptE sqE fp p : ℕ) : Layout :=
  [(sqE, expTabAllWords), (ptE, H.alphas),
    (levelQueriesAt i fp + qWins,
      (List.range (levelQueries n i)).map fun s ↦ ptr (levelWinsE cert n i loop p s)),
    (levelQueriesAt i fp + qMark, H.marks), (levelQueriesAt i fp + qFold, H.folds i)] ++
  (List.range (levelQueries n i)).map fun s ↦
    (levelWinsE cert n i loop p s, levelWinsW n i (H.pos (levelVars n i) (levelDepth n i) s))

/-- **`pcs_level`'s six callees**, entered at `fp`, with `loop` the positions' helper's loop: the
fold rounds, the out-of-domain point, the positions, `is_zero`, the tree and `pcs_power`. -/
def levelKidsG (cert : FnId → V → ℕ) (H : LevelHonest) (n i : ℕ) (loop : FnId)
    (ptE sqE fsE curE fp : ℕ) : List KidG :=
  [⟨foldArms.getD (levelFoldGrind n i) 0, true,
      fun _ ↦ [ptr fsE, ptr curE, H.claim, ptr ptE, ptr sqE * gen ^ winTabAt, gen ^ levelFold i],
      fun _ ↦ levelFoldL H n i ptE sqE fsE curE,
      fun _ ↦ RunOut H.S1 [] [ptr (curE + roundLen (levelFoldGrind n i) * levelFold i),
        H.claim1]⟩,
    ⟨oodArms.getD (levelVars n i - pcsMuMin) 0, true,
      fun _ ↦ [ptr (levelRootRunAt cert i fp), challengeOf H.S2, ptr (levelOodAt i fp)],
      fun _ ↦ levelOodL cert H n i fp,
      fun ps rets Lout ↦
        rets = [ptr (spfRunAt cert (levelVars n i) (ps.getLastD 0))] ∧
        Lout = [(spfRunAt cert (levelVars n i) (ps.getLastD 0), cellsList (H.S3 (levelVars n i)))]⟩,
    ⟨positionsArms.getD (levelPair n i) 0, true,
      fun _ ↦ [challengeOf (H.Q (levelVars n i)), ptr (levelQueryRunAt cert i fp),
        ptr (levelQueriesAt i fp), ptr sqE * gen ^ winTabAt, gen ^ levelSqueezes n i],
      fun ps ↦ levelPosL cert H n i loop sqE fp (ps.getLastD 0),
      fun ps rets Lout ↦
        rets = [lpLast LeanVM.Guest.Deployed.fs cert
          (pcsPositionsArms.getD (levelPair n i) 0) loop (levelSqueezes n i) (levelDepth n i)
          (levelCapDepth n i) (ps.getLastD 0) (ptr (levelQueryRunAt cert i fp))] ∧
        Lout = lpRuns LeanVM.Guest.Deployed.fs cert
          (pcsPositionsArms.getD (levelPair n i) 0) loop (levelSqueezes n i) (levelDepth n i)
          (levelCapDepth n i) (H.Q (levelVars n i)) (H.word (levelVars n i)) (ps.getLastD 0)⟩,
    ⟨fn_idx% «is_zero», true,
      fun _ ↦ [H.lam (levelVars n i) (levelSqueezes n i)], fun _ ↦ [],
      fun _ ↦ Returns [zeroOf (H.lam (levelVars n i) (levelSqueezes n i))]⟩,
    ⟨treeFn i, true,
      fun _ ↦ [ptr (levelQueriesAt i fp), ptr ptE, ptr sqE * gen ^ winTabAt] ++
        treeShapeArgs n i,
      fun ps ↦ levelTreeL cert H n i loop ptE sqE fp (ps.getD 2 0),
      fun _ ↦ Returns (digestOdd H.root)⟩,
    ⟨fn_idx% «pcs_power», true,
      fun _ ↦ [H.lam (levelVars n i) (levelSqueezes n i), gen ^ levelQueries n i], fun _ ↦ [],
      fun _ ↦ Returns [H.lam (levelVars n i) (levelSqueezes n i) ^ levelQueries n i]⟩]

/-! ## The query records' buffer -/

/-- The buffer's regions do not overlap and fit its words. -/
theorem levelBuf_consts : qWins + qWins ≤ qMark ∧ qMark + qWins ≤ qFold ∧
    qFold + qWins ≤ 4 * guest_const% LIG_POS_CAP := by decide

/-- **The buffer's lengths**, at an accepted level: the positions' and the windows' pointers'
count, the marks' and the folds', the queries against the squeezes' positions, and its length. -/
theorem levelBuf_nums {n i : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) (hi : i < levelCount n)
    {H : LevelHonest} (hok : H.Ok n i) (loop : FnId) (p : ℕ) :
    (levelPosW H n i).length = levelSqueezes n i * (192 / levelDepth n i) ∧
    (levelWinPtrs cert n i loop p).length = levelSqueezes n i * (192 / levelDepth n i) ∧
    H.marks.length = levelQueries n i ∧ (H.folds i).length = levelQueries n i ∧
    levelQueries n i ≤ levelSqueezes n i * (192 / levelDepth n i) ∧
    levelSqueezes n i * (192 / levelDepth n i) ≤ qWins ∧
    (levelQueriesW (levelPosW H n i) (levelWinPtrs cert n i loop p) H.marks (H.folds i)).length =
      qFold + levelQueries n i := by
  have lP : (levelPosW H n i).length = levelSqueezes n i * (192 / levelDepth n i) := by
    simp [levelPosW]
  have lM : H.marks.length = levelQueries n i := by
    simp [LevelHonest.marks, hok.queries]
  have lF : (H.folds i).length = levelQueries n i := by
    simp [LevelHonest.folds, hok.queries]
  obtain ⟨hQ, -, -, -, lQW⟩ := levelBuf_fits (cert := cert) h16 h32 hi lP lM lF loop p
  exact ⟨lP, by simp [levelWinPtrs], lM, lF, hQ, levelPos_fit h16 h32 hi, lQW⟩

/-- **The runs inside the buffer**: a memory that holds the query records' buffer at `bufE` holds
the positions, the pointers to the windows, and, for the tree, the queries' windows' pointers, the
marks and the folds. -/
theorem levelBuf_reads {n i : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) (hi : i < levelCount n)
    {H : LevelHonest} (hok : H.Ok n i) {loop : FnId} {p bufE : ℕ} {rd : Reader}
    (hb : ReadsAt rd (ptr bufE)
      (levelQueriesW (levelPosW H n i) (levelWinPtrs cert n i loop p) H.marks (H.folds i))) :
    ReadsAt rd (ptr bufE) (levelPosW H n i) ∧
    ReadsAt rd (ptr (bufE + qWins)) (levelWinPtrs cert n i loop p) ∧
    ReadsAt rd (ptr (bufE + qWins))
      ((List.range (levelQueries n i)).map fun s ↦ ptr (levelWinsE cert n i loop p s)) ∧
    ReadsAt rd (ptr (bufE + qMark)) H.marks ∧ ReadsAt rd (ptr (bufE + qFold)) (H.folds i) := by
  obtain ⟨lP, lW, lM, -, hQ, hfit, -⟩ := levelBuf_nums (cert := cert) h16 h32 hi hok loop p
  obtain ⟨sP, sW, sM, sF⟩ := levelQueriesW_subs (pos := levelPosW H n i)
    (wins := levelWinPtrs cert n i loop p) (marks := H.marks) (folds := H.folds i) (by omega)
    (by omega) (by omega)
  exact ⟨readsAt_run (k := 0) hb sP, readsAt_run hb sW,
    readsAt_run hb (sW.trans (levelWinPtrs_queries loop p hQ)), readsAt_run hb sM,
    readsAt_run hb sF⟩

/-! ## The body's static facts -/

/-- The body's three dispatches. -/
theorem levelPre_dispS (folds : ℕ) (tree : FnId) :
    (levelPre folds tree).filterMap dispS =
      [(.n (valf% «pcs_level» "grind_g"), foldArms), (.n (valf% «pcs_level» "musel"), oodArms),
        (.n (valf% «pcs_level» "pair"), positionsArms)] := rfl

/-- **The six frames the body sets up.** -/
theorem levelPre_callsFull (folds : ℕ) (tree : FnId) (σ : Val) :
    flatCalls (levelPre folds tree) σ =
      [⟨foldArms.getD (logG (σ (.n (valf% «pcs_level» "grind_g")))) 0,
          [.n (valf% «pcs_level» "fs0@1"), .n (valf% «pcs_level» "cursor@1"),
            .n (valf% «pcs_level» "claim@1"), .n (valf% «pcs_level» "pt"),
            .n (valf% «pcs_level» "tabs"), .n (valf% «pcs_level» "folds_g")],
          [.n (valf% «pcs_level» "fs0@2"), .n (valf% «pcs_level» "cursor@2"),
            .n (valf% «pcs_level» "claim@2")], true⟩,
        ⟨oodArms.getD (logG (σ (.n (valf% «pcs_level» "musel")))) 0,
          [.n (valf% «pcs_level» "sz.ptr"), .n (valf% «pcs_level» "z_first"),
            .n (valf% «pcs_level» "ood")], [.n (valf% «pcs_level» "zp")], true⟩,
        ⟨positionsArms.getD (logG (σ (.n (valf% «pcs_level» "pair")))) 0,
          [.n (valf% «pcs_level» "word0"), .n (valf% «pcs_level» "sq.ptr"),
            .n (valf% «pcs_level» "queries"), .n (valf% «pcs_level» "tabs"),
            .n (valf% «pcs_level» "fs0@3~3")], [.n (valf% «pcs_level» "fs0@3")], true⟩,
        ⟨fn_idx% «is_zero», [.n (valf% «pcs_level» "lam")],
          [.n (valf% «pcs_level» "lam_zero")], true⟩,
        ⟨tree,
          [.n (valf% «pcs_level» "queries"), .n (valf% «pcs_level» "pt"),
            .n (valf% «pcs_level» "tabs"), .n (valf% «pcs_level» "n_g"),
            .n (valf% «pcs_level» "r0~3"), .n (valf% «pcs_level» "wsel")],
          [.n (valf% «pcs_level» "r0"), .n (valf% «pcs_level» "r1"),
            .n (valf% «pcs_level» "r2")], true⟩,
        ⟨fn_idx% «pcs_power», [.n (valf% «pcs_level» "lam"), .n (valf% «pcs_level» "n_g")],
          [.n (valf% «pcs_level» "lam_pow")], true⟩] := rfl

theorem levelFn_notLoop (i : ℕ) : coreProgram.loop (levelFn i) = false := by
  unfold levelFn
  split_ifs <;> decide +kernel

/-! ## The level -/

/-- **`pcs_level` is complete, placed**, at level `i` of `2^n` words, a level before the final
one, on the accepted level `H`: from its tree's placed statement and the words of its shape. -/
theorem pcs_level_placed_of_tree (hR : B1.VerifySub.DeployedRuns cert) {n i : ℕ} (h16 : 16 ≤ n)
    (h32 : n ≤ 32) (hi : i + 1 < levelCount n) {H : LevelHonest} (hok : H.Ok n i)
    (htree : LevelTreeKid cert n i H.openings H.alphas H.root
      (H.pos (levelVars n i) (levelDepth n i))) {v : ℕ}
    (hv : (levelShp n i).eval true wcertOf LeanVM.Guest.Deployed.fs = some v) :
    PcsLevelPlaced cert H n i := by
  intro lvE lsE ptE sqE fsE curE Lin hsq hlv hglue hnext hlsq hls hlsm hfs hcur hpt
  refine ⟨v, hv, ?_⟩
  have hin : i < levelCount n := by omega
  obtain ⟨vs, hvl, hvk, rfl⟩ := levelShp_eval hv
  obtain ⟨v0, v1, v2, v3, v4, v5, rfl⟩ := list_six hvl
  have e0 := hvk 0 (by omega)
  have e1 := hvk 1 (by omega)
  have e2 := hvk 2 (by omega)
  have e3 := hvk 3 (by omega)
  have e4 := hvk 4 (by omega)
  have e5 := hvk 5 (by omega)
  obtain ⟨loop, hposK⟩ := levelKid_pos hR h16 h32 hin H (v := v2) e2
  obtain ⟨fn, hfind, hps, hbody⟩ := levelFn_is i
  -- the level's numbers
  have hrow := levelTables h16 h32 hin
  have hGlt := hrow.grind_lt
  have hPlt := hrow.pair_lt
  have hmu := hrow.vars_bounds
  obtain ⟨hmuMin, hmuMax⟩ := hmu hi
  have hmm : levelVars n i - pcsMuMin < pcsMus := by omega
  have hSq2 := levelSqueezes_two h16 h32 hin
  have hnums := fun p ↦ levelBuf_nums (cert := cert) h16 h32 hin hok loop p
  obtain ⟨c1, c2, c3⟩ := levelBuf_consts
  have hfw : (foldWords (levelFoldGrind n i) H.rounds).length =
      roundLen (levelFoldGrind n i) * levelFold i := by
    rw [length_foldWords, hok.rounds]
  have h6 : pcsMuMin = 6 := rfl
  have hoodl : (H.oodW (levelVars n i)).length = levelVars n i := by
    simp only [LevelHonest.oodW, List.length_cons, Whir.squeezeN_length]
    omega
  have hown1 : (H.oodW (levelVars n i)).length ≤ pcsMuMin + pcsMus := by omega
  have hown2 : ∀ p, (levelQueriesW (levelPosW H n i) (levelWinPtrs cert n i loop p) H.marks
      (H.folds i)).length ≤ 4 * guest_const% LIG_POS_CAP := fun p ↦ by
    obtain ⟨-, -, -, -, hQ', hfit', lQW'⟩ := hnums p
    rw [lQW']
    omega
  have hG64 : levelFoldGrind n i < 2 ^ 64 - 1 := lt_of_lt_of_le hGlt (by decide)
  have hM64 : levelVars n i - pcsMuMin < 2 ^ 64 - 1 := lt_of_lt_of_le hmm (by decide)
  have hP64 : levelPair n i < 2 ^ 64 - 1 := lt_of_lt_of_le hPlt (by decide)
  have hnd : (levelKidNames n i).Nodup :=
    levelKidNames_nodup (by rw [length_foldArms]; exact hGlt)
      (by simp only [oodArms, List.length_map, List.length_range]; exact hmm)
      (by rw [length_positionsArms]; exact hPlt)
  have key := completeAt_flatGRBK (fs := LeanVM.Guest.Deployed.fs) (cert := cert)
    hfind (levelFn_notLoop i) 16 Lin [ptr lvE, ptr lsE, ptr ptE, ptr sqE * gen ^ winTabAt]
    (hbody.trans (levelBody_pre _ _)) (levelPre_flat _ _) (levelPre_noLoadIte _ _)
    [pcsMuMin + pcsMus, 4 * guest_const% LIG_POS_CAP]
    (fun _ fps ↦ [H.oodW (levelVars n i),
      levelQueriesW (levelPosW H n i) (levelWinPtrs cert n i loop (fps.getD 2 0)) H.marks
        (H.folds i)])
    (fun _ fps ↦ List.Forall₂.cons hown1 (List.Forall₂.cons (hown2 (fps.getD 2 0))
      List.Forall₂.nil))
    (fun fp _ ↦ [(levelFsAt cert i fp, cellsList (H.S6 (levelVars n i) (levelSqueezes n i)))])
    (fun fp _ ↦ [(levelRootRunAt cert i fp, cellsList H.S2),
      (levelQueryRunAt cert i fp, cellsList (H.Q (levelVars n i)))])
    (fun fp _ ↦ levelRuns_within hR i fp rfl rfl rfl)
    (fun fp _ ↦ levelRuns_disj hR i fp rfl rfl rfl)
    (fun _ _ ↦ []) (LevelOut cert H n i)
    (fun fp fps ↦ ⟨rfl, levelWinPtrs cert n i loop (fps.getD 2 0), (hnums _).2.1, rfl⟩)
    (fun fp ↦ levelKidsG cert H n i loop ptE sqE fsE curE fp) [v0, v1, v2, v3, v4, v5]
    (v0 + (v1 + (v2 + (v3 + (v4 + (v5 + 0))))))
    (LevelKidT H n i)
    (fun _ _ σ ↦ logG (σ (.n (valf% «pcs_level» "grind_g"))) = levelFoldGrind n i ∧
      logG (σ (.n (valf% «pcs_level» "musel"))) = levelVars n i - pcsMuMin ∧
      logG (σ (.n (valf% «pcs_level» "pair"))) = levelPair n i)
    (fun fp ↦ ⟨fun _ _ ↦ levelKid_fold hR h16 h32 hi hok e0
        (Lin := levelFoldL H n i ptE sqE fsE curE) List.mem_cons_self mem_at1
        mem_at2 mem_at3,
      fun _ ps ↦ by
        have h := levelKid_ood hR h16 h32 hi (H := H) (levelOod_fs_le h16 h32 hi e1)
          (Lin := levelOodL cert H n i fp) List.mem_cons_self mem_at1
        intro p
        have := h p
        simp only [List.getLastD_concat]
        exact this,
      fun _ ps ↦ by
        have h := hposK (levelQueryRunAt cert i fp) (levelQueriesAt i fp) sqE
          (fun p ↦ levelPosL cert H n i loop sqE fp p) (fun _ ↦ List.mem_cons_self)
          (fun _ ↦ mem_at1) (fun _ ↦ mem_at2)
          (fun _ ↦ mem_at3)
        intro p
        have := h p
        simp only [List.getLastD_concat]
        exact this,
      fun _ _ ↦ levelKid_isZero (n := n) (i := i) H e3 _ [],
      fun _ ps p ↦ levelKid_tree htree e4
        (Lin := levelTreeL cert H n i loop ptE sqE fp ((ps ++ [p]).getD 2 0))
        (winsE := levelWinsE cert n i loop ((ps ++ [p]).getD 2 0))
        (List.mem_append_left _ List.mem_cons_self) (List.mem_append_left _ mem_at1)
        (List.mem_append_left _ mem_at2)
        (List.mem_append_left _ mem_at3)
        (List.mem_append_left _ mem_at4)
        (fun s hs ↦ List.mem_append_right _
          (List.mem_map.mpr ⟨s, List.mem_range.mpr hs, rfl⟩)) p,
      fun _ _ ↦ levelKid_power h16 h32 hin H e5 _ [], trivial⟩)
    (fun _ ↦ le_refl _) ?_
  · -- the node at its shape
    refine (CompleteAtFBT.monoN key fun rd t _ _ hvd hT ↦ ?_).mono_bound ?_
    · obtain ⟨σ, ks, fp, rfl, hdo, hex, ⟨hGrind, hMu, hPair⟩, hK⟩ := hT
      exact levelNode_placedT H hnd hvd hdo hex hGrind hMu hPair hK
    · rw [levelSizes_sum]
      simp only [List.sum_cons, List.sum_nil]
      omega
  -- the honest valuation
  intro fp fps outs hlf _ ho rd hlow hRF hB hLin hto
  obtain ⟨f0, f1, f2, f3, f4, f5, rfl⟩ := list_six hlf
  obtain ⟨o0, o1, o2, o3, o4, o5, rfl⟩ := list_six ho.length
  obtain ⟨ho0, ho1, ho2, ho3, ho4, ho5, -⟩ := ho
  obtain ⟨q0, hr0, hl0⟩ := ho0 rfl
  obtain ⟨hr1, hl1⟩ := ho1 rfl
  obtain ⟨hr2, hl2⟩ := ho2 rfl
  obtain ⟨hr3, -⟩ := ho3 rfl
  obtain ⟨hr4, -⟩ := ho4 rfl
  obtain ⟨hr5, -⟩ := ho5 rfl
  have hr1 : o1.1 = [ptr (spfRunAt cert (levelVars n i) f1)] := hr1
  have hl1 : o1.2 = [(spfRunAt cert (levelVars n i) f1, cellsList (H.S3 (levelVars n i)))] := hl1
  have hr2 : o2.1 = [lpLast LeanVM.Guest.Deployed.fs cert
      (pcsPositionsArms.getD (levelPair n i) 0) loop (levelSqueezes n i) (levelDepth n i)
      (levelCapDepth n i) f2 (ptr (levelQueryRunAt cert i fp))] := hr2
  have hl2 : o2.2 = lpRuns LeanVM.Guest.Deployed.fs cert
      (pcsPositionsArms.getD (levelPair n i) 0) loop (levelSqueezes n i) (levelDepth n i)
      (levelCapDepth n i) (H.Q (levelVars n i)) (H.word (levelVars n i)) f2 := hl2
  obtain ⟨lP, lW, lM, lF, hQ, hfit, lQW⟩ := hnums f2
  -- what the callees return
  have hto' : MemL rd (o0.2 ++ (o1.2 ++ (o2.2 ++ (o3.2 ++ (o4.2 ++ (o5.2 ++ [])))))) := hto
  obtain ⟨m0, hto'⟩ := Main.memL_append.mp hto'
  obtain ⟨m1, hto'⟩ := Main.memL_append.mp hto'
  obtain ⟨m2, -⟩ := Main.memL_append.mp hto'
  rw [hl0] at m0
  rw [hl1] at m1
  rw [hl2] at m2
  obtain ⟨a3, ea3, hm3⟩ := Arm.lpLast_run (fs := LeanVM.Guest.Deployed.fs)
    (cert := cert) (name := pcsPositionsArms.getD (levelPair n i) 0)
    (loop := loop) (d := levelDepth n i) (cd := levelCapDepth n i)
    (S0 := H.Q (levelVars n i)) (w := H.word (levelVars n i)) (p := f2)
    (t0 := ptr (levelQueryRunAt cert i fp)) hSq2
  rw [Arm.sqStateD_eq] at hm3
  -- the function's own runs and buffers
  have hB' : MemL rd [(levelOodAt i fp, H.oodW (levelVars n i)),
      (levelQueriesAt i fp,
        levelQueriesW (levelPosW H n i) (levelWinPtrs cert n i loop f2) H.marks (H.folds i))] := hB
  obtain ⟨bPos, bWins, bPtrs, bMarks, bFolds⟩ :=
    levelBuf_reads h16 h32 hin hok (hB' _ mem_at1)
  have rS6 := hRF _ (List.mem_append_left _ List.mem_cons_self)
  have rS2 := hRF _ (List.mem_append_right _ List.mem_cons_self)
  have rQ := hRF _ (List.mem_append_right _ mem_at1)
  -- the valuation
  have hb := level_body_holds h16 h32 hi H hok hlow hLin (hsq fp) (hlv fp) (hglue fp) (hnext fp)
    (hlsq fp) (hls fp) (hlsm fp) (hcur fp) (ptE := ptE) (p1 := ptr q0)
    (p2 := ptr (spfRunAt cert (levelVars n i) f1)) (p3 := ptr a3)
    (ptrAt_of_reads (m0 _ List.mem_cons_self)) (stateAt_of_readsAt rS2)
    (ptrAt_of_reads (m1 _ List.mem_cons_self))
    (stateAt_of_readsAt rQ) (ptrAt_of_reads (m2 _ hm3)) (stateAt_of_readsAt rS6)
  set W := levelW cert H n i lvE lsE ptE sqE fsE curE fp (ptr q0)
    (ptr (spfRunAt cert (levelVars n i) f1)) (ptr a3)
  have hval := levelVal_at rd W
  set σ := levelVal rd W
  have sFold : σ (.n (valf% «pcs_level» "folds_g")) = gen ^ levelFold i :=
    hval.foldG.trans (word_two_pow (levelFold_lt i))
  have sSqz : σ (.n (valf% «pcs_level» "fs0@3~3")) = gen ^ levelSqueezes n i := by
    rw [hval.squeezes]
    show gen ^ (levelSqueezes n i - 2 + 2) = _
    rw [Nat.sub_add_cancel hSq2]
  have hGrind : logG (σ (.n (valf% «pcs_level» "grind_g"))) = levelFoldGrind n i := by
    rw [hval.grind]
    exact logG_gen_pow hG64
  have hMu : logG (σ (.n (valf% «pcs_level» "musel"))) = levelVars n i - pcsMuMin := by
    rw [hval.musel]
    exact logG_gen_pow hM64
  have hPair : logG (σ (.n (valf% «pcs_level» "pair"))) = levelPair n i := by
    rw [hval.pair]
    exact logG_gen_pow hP64
  have G : ∀ j, 2 ≤ j → j < gcLen queryGrind →
      σ (.n (valf% «pcs_level» "grind[0]" + j - 2)) =
        gcVals rd queryGrind (powLane W.Q) (ptr sqE * gen ^ winTabAt) j := levelVal_gcVals
  have hdo : ∀ s ∈ levelPre (levelFold i) (treeFn i), DispOk σ s := by
    refine dispOk_of_dispS fun q hq ↦ ?_
    rw [levelPre_dispS] at hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨_, by show _ < foldArms.length; rw [length_foldArms]; exact hGlt, hG64,
        hval.grind.trans (gen_pow_eq_ofK _)⟩
    · exact ⟨_, by
        show _ < oodArms.length
        simp only [oodArms, List.length_map, List.length_range]
        exact hmm, hM64, hval.musel.trans (gen_pow_eq_ofK _)⟩
    · exact ⟨_, by show _ < positionsArms.length; rw [length_positionsArms]; exact hPlt, hP64,
        hval.pair.trans (gen_pow_eq_ofK _)⟩
  refine ⟨?_, ?_, σ, by rw [hps]; exact hb.1, hdo, by rw [hbody]; exact hb.2, ?_, ?_, ?_, ?_, ?_,
    ?_, level_exact i hdo hb.2 fun k h2 hk ↦ by
      rw [hval.pow0, hval.tabs]
      exact levelVal_gcVals k h2 hk, hGrind, hMu, hPair⟩
  · -- the callees' words are in memory
    show MemL rd (levelFoldL H n i ptE sqE fsE curE ++ (levelOodL cert H n i fp ++
      (levelPosL cert H n i loop sqE fp f2 ++ ([] ++ (levelTreeL cert H n i loop ptE sqE fp f2 ++
        ([] ++ []))))))
    refine Main.memL_append.mpr ⟨?_, Main.memL_append.mpr ⟨?_, Main.memL_append.mpr ⟨?_,
      Main.memL_append.mpr ⟨fun _ h ↦ absurd h List.not_mem_nil, Main.memL_append.mpr ⟨?_,
        fun _ h ↦ absurd h List.not_mem_nil⟩⟩⟩⟩⟩
    · intro q hq
      simp only [levelFoldL, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · exact hLin _ (hfs fp)
      · exact (readsAt_append.mp (hLin _ (hcur fp))).1
      · exact hLin _ (hpt fp)
      · exact hLin _ (hsq fp)
    · intro q hq
      simp only [levelOodL, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact rS2
      · exact hB' _ List.mem_cons_self
    · intro q hq
      simp only [levelPosL, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · exact rQ
      · exact bPos
      · exact bWins
      · exact hLin _ (hsq fp)
    · intro q hq
      simp only [levelTreeL, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_map, List.mem_range] at hq
      rcases hq with (rfl | rfl | rfl | rfl | rfl) | ⟨s, hs, rfl⟩
      · exact hLin _ (hsq fp)
      · exact hLin _ (hpt fp)
      · exact bPtrs
      · exact bMarks
      · exact bFolds
      · exact (levelWins_inRun loop f2 (H.Q (levelVars n i)) (H.word (levelVars n i))
          (show s < levelSqueezes n i * (192 / levelDepth n i) by omega)).reads m2
  · -- the callees read the caller's words, the function's and what earlier callees return
    refine ⟨fun _ j hj ↦ Or.inl ?_, fun _ j hj ↦ Or.inl ?_, fun _ j hj ↦ Or.inl ?_,
      fun _ j hj ↦ ?_, fun _ j hj ↦ ?_, fun _ j hj ↦ ?_, trivial⟩
    · obtain ⟨q, hq, h1, h2⟩ := hj
      have hq' : q ∈ levelFoldL H n i ptE sqE fsE curE := hq
      simp only [levelFoldL, List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl
      · exact Or.inl ⟨_, hfs fp, h1, h2⟩
      · exact Or.inl (regionL_within (hcur fp) le_rfl
          (by rw [List.length_append]; exact Nat.add_le_add_left (Nat.le_add_right _ _) _) h1 h2)
      · exact Or.inl ⟨_, hpt fp, h1, h2⟩
      · exact Or.inl ⟨_, hsq fp, h1, h2⟩
    · obtain ⟨q, hq, h1, h2⟩ := hj
      have hq' : q ∈ levelOodL cert H n i fp := hq
      have hB0 : (levelOodAt i fp, H.oodW (levelVars n i)) ∈
          [(levelOodAt i fp, H.oodW (levelVars n i)), (levelQueriesAt i fp,
            levelQueriesW (levelPosW H n i) (levelWinPtrs cert n i loop f2) H.marks (H.folds i))] :=
        List.mem_cons_self
      simp only [levelOodL, List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl
      · exact Or.inr (Or.inl ⟨_, List.mem_append_right _ List.mem_cons_self, h1, h2⟩)
      · exact Or.inr (Or.inr ⟨_, hB0, h1, h2⟩)
    · obtain ⟨q, hq, h1, h2⟩ := hj
      have hq' : q ∈ levelPosL cert H n i loop sqE fp f2 := hq
      have hmemB : (levelQueriesAt i fp, levelQueriesW (levelPosW H n i)
          (levelWinPtrs cert n i loop f2) H.marks (H.folds i)) ∈
          [(levelOodAt i fp, H.oodW (levelVars n i)), (levelQueriesAt i fp,
            levelQueriesW (levelPosW H n i) (levelWinPtrs cert n i loop f2) H.marks (H.folds i))] :=
        mem_at1
      simp only [levelPosL, List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl
      · exact Or.inr (Or.inl ⟨_, List.mem_append_right _ mem_at1, h1, h2⟩)
      · exact Or.inr (Or.inr (regionL_within hmemB le_rfl (by dsimp only; rw [lQW, lP]; omega) h1
          h2))
      · exact Or.inr (Or.inr (regionL_within hmemB (Nat.le_add_right _ _)
          (by dsimp only; rw [lQW, lW]; omega) h1 h2))
      · exact Or.inl ⟨_, hsq fp, h1, h2⟩
    · obtain ⟨q, hq, -⟩ := hj
      exact absurd hq List.not_mem_nil
    · obtain ⟨q, hq, h1, h2⟩ := hj
      have hq' : q ∈ levelTreeL cert H n i loop ptE sqE fp f2 := hq
      have hmemB : (levelQueriesAt i fp, levelQueriesW (levelPosW H n i)
          (levelWinPtrs cert n i loop f2) H.marks (H.folds i)) ∈
          [(levelOodAt i fp, H.oodW (levelVars n i)), (levelQueriesAt i fp,
            levelQueriesW (levelPosW H n i) (levelWinPtrs cert n i loop f2) H.marks (H.folds i))] :=
        mem_at1
      simp only [levelTreeL, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_map, List.mem_range] at hq'
      rcases hq' with (rfl | rfl | rfl | rfl | rfl) | ⟨s, hs, rfl⟩
      · exact Or.inl (Or.inl ⟨_, hsq fp, h1, h2⟩)
      · exact Or.inl (Or.inl ⟨_, hpt fp, h1, h2⟩)
      · exact Or.inl (Or.inr (Or.inr (regionL_within hmemB (Nat.le_add_right _ _)
          (by dsimp only; rw [lQW, List.length_map, List.length_range]; omega) h1 h2)))
      · exact Or.inl (Or.inr (Or.inr (regionL_within hmemB (Nat.le_add_right _ _)
          (by dsimp only; rw [lQW, lM]; omega) h1 h2)))
      · exact Or.inl (Or.inr (Or.inr (regionL_within hmemB (Nat.le_add_right _ _)
          (by dsimp only; rw [lQW, lF]; omega) h1 h2)))
      · refine Or.inr (Or.inl (Or.inr ⟨rfl, ?_⟩))
        rw [hl2]
        exact (levelWins_inRun loop f2 (H.Q (levelVars n i)) (H.word (levelVars n i))
          (show s < levelSqueezes n i * (192 / levelDepth n i) by omega)).region h1 h2
    · obtain ⟨q, hq, -⟩ := hj
      exact absurd hq List.not_mem_nil
  · rw [levelPre_allocs]
    rfl
  · rw [levelPre_allocs]
    show [σ (.n (valf% «pcs_level» "ood")), σ (.n (valf% «pcs_level» "queries"))] = _
    rw [hval.ood, hval.queries]
    rfl
  · rw [levelPre_addrs]
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact hval.q1
    · exact hval.q2
    · exact hval.q3
  · rw [levelPre_runs]
    rintro j ⟨q, hq, h1, h2⟩
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false]
      at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨(.n (valf% «pcs_level» "sl[0]"), 13), by simp, h1, h2⟩
    · exact ⟨(.n (valf% «pcs_level» "sz[0]"), 13), by simp, h1, h2⟩
    · exact ⟨(.n (valf% «pcs_level» "sq[0]"), 13), by simp, h1, h2⟩
  · -- the frames match the callees
    rw [levelPre_callsFull, hGrind, hMu, hPair]
    have a0 : [σ (.n (valf% «pcs_level» "fs0@1")), σ (.n (valf% «pcs_level» "cursor@1")),
        σ (.n (valf% «pcs_level» "claim@1")), σ (.n (valf% «pcs_level» "pt")),
        σ (.n (valf% «pcs_level» "tabs")), σ (.n (valf% «pcs_level» "folds_g"))] =
        [ptr fsE, ptr curE, H.claim, ptr ptE, ptr sqE * gen ^ winTabAt, gen ^ levelFold i] := by
      rw [hval.fs0, hval.cur, hval.claim, hval.pt, hval.tabs, sFold]
      rfl
    have r0 : [σ (.n (valf% «pcs_level» "fs0@2")), σ (.n (valf% «pcs_level» "cursor@2")),
        σ (.n (valf% «pcs_level» "claim@2"))] = o0.1 := by
      rw [hr0, hval.p1, hval.cur1, hval.claim1]
      rfl
    have a1 : [σ (.n (valf% «pcs_level» "sz.ptr")), σ (.n (valf% «pcs_level» "z_first")),
        σ (.n (valf% «pcs_level» "ood"))] =
        [ptr (levelRootRunAt cert i fp), challengeOf H.S2, ptr (levelOodAt i fp)] := by
      rw [hval.q1, hval.zFirst, hval.ood]
      rfl
    have r1 : [σ (.n (valf% «pcs_level» "zp"))] = o1.1 := by
      rw [hr1, hval.p2]
      rfl
    have a2 : [σ (.n (valf% «pcs_level» "word0")), σ (.n (valf% «pcs_level» "sq.ptr")),
        σ (.n (valf% «pcs_level» "queries")), σ (.n (valf% «pcs_level» "tabs")),
        σ (.n (valf% «pcs_level» "fs0@3~3"))] =
        [challengeOf (H.Q (levelVars n i)), ptr (levelQueryRunAt cert i fp),
          ptr (levelQueriesAt i fp), ptr sqE * gen ^ winTabAt, gen ^ levelSqueezes n i] := by
      rw [hval.word0, hval.q2, hval.queries, hval.tabs, sSqz]
      rfl
    have r2 : [σ (.n (valf% «pcs_level» "fs0@3"))] = o2.1 := by
      rw [hr2, hval.p3]
      exact congrArg (fun x ↦ [x]) ea3.symm
    have a3' : [σ (.n (valf% «pcs_level» "lam"))] =
        [H.lam (levelVars n i) (levelSqueezes n i)] := by rw [hval.lam]; rfl
    have r3 : [σ (.n (valf% «pcs_level» "lam_zero"))] = o3.1 := by rw [hr3, hval.lamZero]; rfl
    have a4 : [σ (.n (valf% «pcs_level» "queries")), σ (.n (valf% «pcs_level» "pt")),
        σ (.n (valf% «pcs_level» "tabs")), σ (.n (valf% «pcs_level» "n_g")),
        σ (.n (valf% «pcs_level» "r0~3")), σ (.n (valf% «pcs_level» "wsel"))] =
        [ptr (levelQueriesAt i fp), ptr ptE, ptr sqE * gen ^ winTabAt] ++ treeShapeArgs n i := by
      rw [hval.queries, hval.pt, hval.tabs, hval.nq, hval.capsel, hval.wsel]
      rfl
    have r4 : [σ (.n (valf% «pcs_level» "r0")), σ (.n (valf% «pcs_level» "r1")),
        σ (.n (valf% «pcs_level» "r2"))] = o4.1 := by
      rw [hr4, hval.r0, hval.r1, hval.r2]
      rfl
    have a5 : [σ (.n (valf% «pcs_level» "lam")), σ (.n (valf% «pcs_level» "n_g"))] =
        [H.lam (levelVars n i) (levelSqueezes n i), gen ^ levelQueries n i] := by
      rw [hval.lam, hval.nq]
      rfl
    have r5 : [σ (.n (valf% «pcs_level» "lam_pow"))] = o5.1 := by rw [hr5, hval.lamPow]; rfl
    exact ⟨rfl, rfl, fun _ ↦ ⟨a0, r0⟩, rfl, rfl, fun _ ↦ ⟨a1, r1⟩, rfl, rfl,
      fun _ ↦ ⟨a2, r2⟩, rfl, rfl, fun _ ↦ ⟨a3', r3⟩, rfl, rfl, fun _ ↦ ⟨a4, r4⟩,
      rfl, rfl, fun _ ↦ ⟨a5, r5⟩, trivial⟩
  · -- the loads
    intro q hq
    have hc := List.all_eq_true.mp (levelPre_loads _ _) q hq
    obtain ⟨j, e, h⟩ := level_loadsAt (L := Lin fp) (L3 := o2.2) (c1 := cellsList H.S1)
      (c2 := cellsList (H.S3 (levelVars n i))) (hlv fp) rfl (hglue fp) rfl (hnext fp) rfl
      (hlsq fp) rfl (hls fp) rfl (hlsm fp) rfl (hcur fp) hfw rfl (hsq fp) rfl rfl
      (by rw [hl2]; exact hm3) rfl hval.lv hval.ls hval.cur1 hval.p1 hval.p2 hval.p3 G hc
    refine ⟨j, e, ?_⟩
    rcases h with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by rw [hl0]; exact h⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by rw [hl1]; exact h⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h⟩)))))

end
end LeanVM.Guest.B1.Pcs
