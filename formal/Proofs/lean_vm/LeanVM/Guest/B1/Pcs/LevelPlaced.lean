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
import LeanVM.Guest.B1.Whir.QRecs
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
open LeanVM.Guest.B1.Whir (osParams zeroOf queryGrind FnIs dqwName sqCount le_sqCount_mul)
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
        rets = [ptr (ps.getLastD 0 + cert (spfName (levelVars n i))
          (.n (16 * (levelVars n i - 2) + 13)))] ∧
        Lout = [(ps.getLastD 0 + cert (spfName (levelVars n i))
          (.n (16 * (levelVars n i - 2) + 13)), cellsList (H.S3 (levelVars n i)))]⟩,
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
  have hrow := levelTables h16 h32 hi
  have hPlt := hrow.pair_lt
  have hPD := hrow.pairDepth_eq
  have hper : 1 ≤ 192 / levelDepth n i := hPD ▸ pairDepth_pos hPlt
  have hSqe : levelSqueezes n i = sqCount (192 / levelDepth n i) (levelQueries n i) := rfl
  have hfit := levelPos_fit h16 h32 hi
  obtain ⟨c1, c2, -⟩ := levelBuf_consts
  have lP : (levelPosW H n i).length = levelSqueezes n i * (192 / levelDepth n i) := by
    simp [levelPosW]
  have lW : (levelWinPtrs cert n i loop p).length = levelSqueezes n i * (192 / levelDepth n i) := by
    simp [levelWinPtrs]
  have lM : H.marks.length = levelQueries n i := by
    simp [LevelHonest.marks, hok.queries]
  have lF : (H.folds i).length = levelQueries n i := by
    simp [LevelHonest.folds, hok.queries]
  have hQ : levelQueries n i ≤ levelSqueezes n i * (192 / levelDepth n i) := by
    rw [hSqe]
    exact le_sqCount_mul hper _
  refine ⟨lP, lW, lM, lF, hQ, hfit, ?_⟩
  simp only [levelQueriesW, List.length_append, List.length_replicate, lP, lW, lM, lF]
  omega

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
  obtain ⟨c1, c2, -⟩ := levelBuf_consts
  have hp : (levelPosW H n i).length ≤ qWins := by omega
  have hw : (levelWinPtrs cert n i loop p).length ≤ qMark - qWins := by omega
  have hm : H.marks.length ≤ qFold - qMark := by omega
  have hqm : qWins ≤ qMark := by omega
  have hmf : qMark ≤ qFold := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine readsAt_run (k := 0) hb fun j hj ↦ ?_
    rw [Nat.zero_add, levelQueriesW_pos _ _ _ _ hj]
    exact List.getElem?_eq_getElem hj
  · refine readsAt_run hb fun j hj ↦ ?_
    rw [levelQueriesW_wins _ _ _ _ hp hj]
    exact List.getElem?_eq_getElem hj
  · refine readsAt_run hb fun j hj ↦ ?_
    have hj' : j < levelQueries n i := by simpa using hj
    rw [levelQueriesW_wins _ _ _ _ hp (by omega), levelWinPtrs_get (by omega)]
    simp
  · refine readsAt_run hb fun j hj ↦ ?_
    rw [levelQueriesW_marks _ _ _ _ hp hw hqm hj]
    exact List.getElem?_eq_getElem hj
  · refine readsAt_run hb fun j hj ↦ ?_
    rw [levelQueriesW_folds _ _ _ _ hp hw hm hqm hmf]
    exact List.getElem?_eq_getElem hj

/-! ## The body's static facts -/

/-- The body's three dispatches. -/
theorem levelPre_dispS (folds : ℕ) (tree : FnId) :
    (levelPre folds tree).filterMap dispS =
      [(.n 7, foldArms), (.n 9, oodArms), (.n 10, positionsArms)] := rfl

/-- **The six frames the body sets up.** -/
theorem levelPre_callsFull (folds : ℕ) (tree : FnId) (σ : Val) :
    flatCalls (levelPre folds tree) σ =
      [⟨foldArms.getD (logG (σ (.n 7))) 0, [.n 4, .n 5, .n 6, .n 2, .n 3, .n 35],
          [.n 36, .n 37, .n 38], true⟩,
        ⟨oodArms.getD (logG (σ (.n 9))) 0, [.n 77, .n 76, .n 13], [.n 78], true⟩,
        ⟨positionsArms.getD (logG (σ (.n 10))) 0, [.n 121, .n 171, .n 14, .n 3, .n 173],
          [.n 174], true⟩,
        ⟨fn_idx% «is_zero», [.n 195], [.n 197], true⟩,
        ⟨tree, [.n 14, .n 2, .n 3, .n 11, .n 200, .n 12], [.n 201, .n 202, .n 203], true⟩,
        ⟨fn_idx% «pcs_power», [.n 195, .n 11], [.n 212], true⟩] := rfl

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
    (fun _ _ σ ↦ logG (σ (.n 7)) = levelFoldGrind n i ∧
      logG (σ (.n 9)) = levelVars n i - pcsMuMin ∧ logG (σ (.n 10)) = levelPair n i)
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
    · obtain ⟨σ, ks, fp, rfl, hdo, hex, ⟨h7, h9, h10⟩, hK⟩ := hT
      exact levelNode_placedT H hnd hvd hdo hex h7 h9 h10 hK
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
  have hr1 : o1.1 = [ptr (f1 + cert (spfName (levelVars n i))
      (.n (16 * (levelVars n i - 2) + 13)))] := hr1
  have hl1 : o1.2 = [(f1 + cert (spfName (levelVars n i))
      (.n (16 * (levelVars n i - 2) + 13)), cellsList (H.S3 (levelVars n i)))] := hl1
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
    (p2 := ptr (f1 + cert (spfName (levelVars n i))
      (.n (16 * (levelVars n i - 2) + 13)))) (p3 := ptr a3)
    (ptrAt_of_reads (m0 _ List.mem_cons_self)) (stateAt_of_readsAt rS2)
    (ptrAt_of_reads (m1 _ List.mem_cons_self))
    (stateAt_of_readsAt rQ) (ptrAt_of_reads (m2 _ hm3)) (stateAt_of_readsAt rS6)
  set W := levelW cert H n i lvE lsE ptE sqE fsE curE fp (ptr q0)
    (ptr (f1 + cert (spfName (levelVars n i))
      (.n (16 * (levelVars n i - 2) + 13)))) (ptr a3)
  have hval := levelVal_at rd W
  set σ := levelVal rd W
  have s35 : σ (.n 35) = gen ^ levelFold i := hval.n35.trans (word_two_pow (levelFold_lt i))
  have s173 : σ (.n 173) = gen ^ levelSqueezes n i := by
    rw [hval.n173]
    show gen ^ (levelSqueezes n i - 2 + 2) = _
    rw [Nat.sub_add_cancel hSq2]
  have h7 : logG (σ (.n 7)) = levelFoldGrind n i := by
    rw [hval.n7]
    exact logG_gen_pow hG64
  have h9 : logG (σ (.n 9)) = levelVars n i - pcsMuMin := by
    rw [hval.n9]
    exact logG_gen_pow hM64
  have h10 : logG (σ (.n 10)) = levelPair n i := by
    rw [hval.n10]
    exact logG_gen_pow hP64
  have G : ∀ j, 2 ≤ j → j < gcLen queryGrind → σ (.n (122 + j - 2)) =
      gcVals rd queryGrind (powLane W.Q) (ptr sqE * gen ^ winTabAt) j := levelVal_gcVals
  have hdo : ∀ s ∈ levelPre (levelFold i) (treeFn i), DispOk σ s := by
    refine dispOk_of_dispS fun q hq ↦ ?_
    rw [levelPre_dispS] at hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨_, by show _ < foldArms.length; rw [length_foldArms]; exact hGlt, hG64,
        hval.n7.trans (gen_pow_eq_ofK _)⟩
    · exact ⟨_, by
        show _ < oodArms.length
        simp only [oodArms, List.length_map, List.length_range]
        exact hmm, hM64, hval.n9.trans (gen_pow_eq_ofK _)⟩
    · exact ⟨_, by show _ < positionsArms.length; rw [length_positionsArms]; exact hPlt, hP64,
        hval.n10.trans (gen_pow_eq_ofK _)⟩
  refine ⟨?_, ?_, σ, by rw [hps]; exact hb.1, hdo, by rw [hbody]; exact hb.2, ?_, ?_, ?_, ?_, ?_,
    ?_, level_exact i hdo hb.2 fun k h2 hk ↦ by
      rw [hval.n118, hval.n3]
      exact levelVal_gcVals k h2 hk, h7, h9, h10⟩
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
    show [σ (.n 13), σ (.n 14)] = _
    rw [hval.n13, hval.n14]
    rfl
  · rw [levelPre_addrs]
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact hval.n77
    · exact hval.n171
    · exact hval.n214
  · rw [levelPre_runs]
    rintro j ⟨q, hq, h1, h2⟩
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false]
      at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨(.n 180, 13), by simp, h1, h2⟩
    · exact ⟨(.n 61, 13), by simp, h1, h2⟩
    · exact ⟨(.n 102, 13), by simp, h1, h2⟩
  · -- the frames match the callees
    rw [levelPre_callsFull, h7, h9, h10]
    have a0 : [σ (.n 4), σ (.n 5), σ (.n 6), σ (.n 2), σ (.n 3), σ (.n 35)] =
        [ptr fsE, ptr curE, H.claim, ptr ptE, ptr sqE * gen ^ winTabAt, gen ^ levelFold i] := by
      rw [hval.n4, hval.n5, hval.n6, hval.n2, hval.n3, s35]
      rfl
    have r0 : [σ (.n 36), σ (.n 37), σ (.n 38)] = o0.1 := by
      rw [hr0, hval.n36, hval.n37, hval.n38]
      rfl
    have a1 : [σ (.n 77), σ (.n 76), σ (.n 13)] =
        [ptr (levelRootRunAt cert i fp), challengeOf H.S2, ptr (levelOodAt i fp)] := by
      rw [hval.n77, hval.n76, hval.n13]
      rfl
    have r1 : [σ (.n 78)] = o1.1 := by
      rw [hr1, hval.n78]
      rfl
    have a2 : [σ (.n 121), σ (.n 171), σ (.n 14), σ (.n 3), σ (.n 173)] =
        [challengeOf (H.Q (levelVars n i)), ptr (levelQueryRunAt cert i fp),
          ptr (levelQueriesAt i fp), ptr sqE * gen ^ winTabAt, gen ^ levelSqueezes n i] := by
      rw [hval.n121, hval.n171, hval.n14, hval.n3, s173]
      rfl
    have r2 : [σ (.n 174)] = o2.1 := by
      rw [hr2, hval.n174]
      exact congrArg (fun x ↦ [x]) ea3.symm
    have a3' : [σ (.n 195)] = [H.lam (levelVars n i) (levelSqueezes n i)] := by rw [hval.n195]; rfl
    have r3 : [σ (.n 197)] = o3.1 := by rw [hr3, hval.n197]; rfl
    have a4 : [σ (.n 14), σ (.n 2), σ (.n 3), σ (.n 11), σ (.n 200), σ (.n 12)] =
        [ptr (levelQueriesAt i fp), ptr ptE, ptr sqE * gen ^ winTabAt] ++ treeShapeArgs n i := by
      rw [hval.n14, hval.n2, hval.n3, hval.n11, hval.n200, hval.n12]
      rfl
    have r4 : [σ (.n 201), σ (.n 202), σ (.n 203)] = o4.1 := by
      rw [hr4, hval.n201, hval.n202, hval.n203]
      rfl
    have a5 : [σ (.n 195), σ (.n 11)] =
        [H.lam (levelVars n i) (levelSqueezes n i), gen ^ levelQueries n i] := by
      rw [hval.n195, hval.n11]
      rfl
    have r5 : [σ (.n 212)] = o5.1 := by rw [hr5, hval.n212]; rfl
    exact ⟨rfl, rfl, fun _ ↦ ⟨a0, r0⟩, rfl, rfl, fun _ ↦ ⟨a1, r1⟩, rfl, rfl,
      fun _ ↦ ⟨a2, r2⟩, rfl, rfl, fun _ ↦ ⟨a3', r3⟩, rfl, rfl, fun _ ↦ ⟨a4, r4⟩,
      rfl, rfl, fun _ ↦ ⟨a5, r5⟩, trivial⟩
  · -- the loads
    intro q hq
    have hc := List.all_eq_true.mp (levelPre_loads _ _) q hq
    obtain ⟨j, e, h⟩ := level_loadsAt (L := Lin fp) (L3 := o2.2) (c1 := cellsList H.S1)
      (c2 := cellsList (H.S3 (levelVars n i))) (hlv fp) rfl (hglue fp) rfl (hnext fp) rfl
      (hlsq fp) rfl (hls fp) rfl (hlsm fp) rfl (hcur fp) hfw rfl (hsq fp) rfl rfl
      (by rw [hl2]; exact hm3) rfl hval.n0 hval.n1 hval.n37 hval.n36 hval.n78 hval.n174 G hc
    refine ⟨j, e, ?_⟩
    rcases h with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by rw [hl0]; exact h⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by rw [hl1]; exact h⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h⟩)))))

end
end LeanVM.Guest.B1.Pcs
