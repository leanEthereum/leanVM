/-
  LeanVM.Guest.B1.LeanPcs.QueriesPlacedAll

  `lean_pcs_path` placed at every tie, and `lean_pcs_queries`' placed lemma at the honest walk.
-/

module

public import LeanVM.Guest.B1.LeanPcs.PathPlacedReach
public import LeanVM.Guest.B1.LeanPcs.PathPlacedMerge
public import LeanVM.Guest.B1.LeanPcs.SameDigestPlaced
public import LeanVM.Guest.B1.LeanPcs.QueriesPlacedW
public import LeanVM.Guest.B1.VerifySub.DeployedRuns
import LeanVM.Guest.Memory.GuestWf

/-!
# `lean_pcs_path` at every tie, and `lean_pcs_queries` at the honest walk

`lean_pcs_path`'s placed lemma (`PathPlacedHyp`) is its three shapes': a path that reaches the cap
(`ppReach_placed`), a path at the position of the path before (`ppSame_placed_of_ok`) and a path
that parts below the cap (`ppMerge_placed`). At the honest walk of a level's phase the guest's
checks hold of every path, so `lean_pcs_queries`' placed lemma takes no hypothesis on `lean_pcs_path`.

* `walkWords_le`, `reachWords_le`, `mergeWords_le`, `mergeTieW_le`: each tie's words are within
  the tie's entry `pathTieW`;
* **`leanPcsPath_placed`**: `PathPlacedHyp` for a walk that passes the guest's checks, where a path at
  the position of the path before has its fold;
* `lvlOf_fold_same`: at the honest walk two paths at one position have one fold;
* **`queriesPlacedAll`**: `lean_pcs_queries`' placed lemma, in the form `lean_pcs_tree` takes it.
-/

namespace LeanVM.Guest.B1.LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.B1
open LeanVM.Core.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Main (MemL RegionL)
open LeanVM.Guest.B1.VerifySub (ptr)
open _root_.LeanPcs

@[expose] public noncomputable section

variable {cert : FnId → V → ℕ}

/-! ## The words -/

theorem sum_map_le_mul (f : ℕ → ℕ) (M : ℕ) : ∀ l : List ℕ, (∀ v ∈ l, f v ≤ M) →
    (l.map f).sum ≤ l.length * M
  | [], _ => by simp
  | v :: l, h => by
    have h1 := h v (List.Mem.head _)
    have h2 := sum_map_le_mul f M l fun u hu ↦ h u (List.Mem.tail _ hu)
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

theorem shakeWindow_mem {k : ℕ} (hk : k < 64) : shakeWindowNames.getD k 0 ∈ shakeWindowNames := by
  have hl : k < shakeWindowNames.length := hk
  rw [List.getD_eq_getElem _ _ hl]
  exact List.getElem_mem hl

theorem shakePart_mem {a : ℕ} (ha : a < 62) : shakePartNames.getD a 0 ∈ shakePartNames := by
  have hl : a < shakePartNames.length := ha
  rw [List.getD_eq_getElem _ _ hl]
  exact List.getElem_mem hl

/-- The part's arm is one of `shake_part`'s, at a bit of the window. -/
theorem partArmOf_lt {b nh : ℕ} (hb : b < 6) : partArmOf b nh < 62 := by
  have h1 := Nat.mod_lt nh (Nat.two_pow_pos (b + 1))
  have h2 : 2 ^ (b + 1) ≤ 2 ^ 6 := Nat.pow_le_pow_right (by decide) (by omega)
  unfold partArmOf
  omega

/-- The windows' frames are within the largest `shake_window` frame a window. -/
theorem walkWords_le (q n : ℕ) :
    walkWords q n ≤ n * maxOver LeanVM.Guest.Deployed.fs shakeWindowNames := by
  have h := sum_map_le_mul
    (fun v ↦ LeanVM.Guest.Deployed.fs (shakeWindowNames.getD (pathWindow q v) 0))
    (maxOver LeanVM.Guest.Deployed.fs shakeWindowNames) (List.range n)
    fun v _ ↦ le_maxOver _ (shakeWindow_mem (pathWindow_lt q v))
  rw [List.length_range] at h
  exact h

/-- A path that reaches the cap is within its tie's words. -/
theorem reachWords_le {c : ℕ} (hc : c < 2) (q w : ℕ) :
    LeanVM.Guest.Deployed.fs (leanPcsPathName c w) + walkWords q w ≤
      pathTieW LeanVM.Guest.Deployed.fs c w := by
  interval_cases c <;> exact Nat.add_le_add_left (walkWords_le q w) _

/-- The merge's callees' frames: the whole windows', the part's and `lean_pcs_same_digest`'s. -/
theorem mergeWords_le {q n nr a b : ℕ} (hnr : nr = if b = 0 then n else n + 1)
    (ha : b ≠ 0 → a < 62) :
    mergeWords q n nr a ≤ n * maxOver LeanVM.Guest.Deployed.fs shakeWindowNames +
      (bif Nat.beq b 0 then 0 else maxOver LeanVM.Guest.Deployed.fs shakePartNames) +
      LeanVM.Guest.Deployed.fs fn_idx% «lean_pcs_same_digest» := by
  have hwin : ((List.range n).map (mergeB q n nr a)).sum ≤
      n * maxOver LeanVM.Guest.Deployed.fs shakeWindowNames := by
    have h := sum_map_le_mul (mergeB q n nr a) (maxOver LeanVM.Guest.Deployed.fs shakeWindowNames)
      (List.range n) fun v hv ↦ by
        rw [mergeB, ite_eq_left (List.mem_range.mp hv)]
        exact le_maxOver _ (shakeWindow_mem (pathWindow_lt q v))
    rw [List.length_range] at h
    exact h
  unfold mergeWords
  by_cases hb : b = 0
  · rw [ite_eq_left hb] at hnr
    rw [hnr] at hwin ⊢
    have e : Nat.beq b 0 = true := by
      rw [hb]
      rfl
    have e2 : mergeB q n n a n = LeanVM.Guest.Deployed.fs fn_idx% «lean_pcs_same_digest» := by
      rw [mergeB, ite_eq_right (lt_irrefl _), ite_eq_right (lt_irrefl _)]
    rw [e, List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, e2, Bool.cond_true]
    omega
  · rw [ite_eq_right hb] at hnr
    rw [hnr] at hwin ⊢
    have e : Nat.beq b 0 = false := Bool.eq_false_iff.mpr fun h ↦ hb (Nat.eq_of_beq_eq_true h)
    have e2 : mergeB q n (n + 1) a n = LeanVM.Guest.Deployed.fs (shakePartNames.getD a 0) := by
      rw [mergeB, ite_eq_right (lt_irrefl _), ite_eq_left (Nat.lt_succ_self _)]
    have e3 : mergeB q n (n + 1) a (n + 1) = LeanVM.Guest.Deployed.fs fn_idx% «lean_pcs_same_digest» :=
        by
      rw [mergeB, ite_eq_right (show ¬ n + 1 < n by omega), ite_eq_right (lt_irrefl _)]
    have hpart := le_maxOver LeanVM.Guest.Deployed.fs (shakePart_mem (ha hb))
    rw [e, List.range_succ, List.range_succ, List.map_append, List.map_append, List.sum_append,
      List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, e2, e3, Bool.cond_false]
    omega

/-- A path that parts below the cap is within its tie's words. -/
theorem mergeTieW_le {q w d nr a : ℕ} (hnr : nr = if ppB d = 0 then ppI w d else ppI w d + 1)
    (ha : ppB d ≠ 0 → a < 62) :
    LeanVM.Guest.Deployed.fs (leanPcsPathName (3 + d) w) + mergeWords q (ppI w d) nr a ≤
      pathTieW LeanVM.Guest.Deployed.fs (3 + d) w := by
  have h1 : Nat.blt (3 + d) 2 = false := Bool.eq_false_iff.mpr fun h ↦ by
    rw [Nat.blt_eq] at h
    omega
  have h2 : Nat.beq (3 + d) 2 = false := Bool.eq_false_iff.mpr fun h ↦ by
    have := Nat.eq_of_beq_eq_true h
    omega
  rw [pathTieW, h1, h2, Nat.add_sub_cancel_left]
  simp only [Bool.cond_false]
  exact Nat.add_le_add_left (mergeWords_le hnr ha) _

/-! ## Every tie -/

/-- **`lean_pcs_path`'s placed lemma, at every tie**: for a walk that passes the guest's checks, of at
most `2^16` paths, where a path at the position of the path before has its fold. On a layout that
holds what path `j` reads, the call at the path's tie returns `0` and its shake calls' runs,
demands the record's run pointers, pops the path's entries and is exact, within its tie's
words. -/
theorem leanPcsPath_placed (hR : B1.VerifySub.DeployedRuns cert) {X : Lvl} (hw1 : 1 ≤ X.w)
    (hw4 : X.w ≤ 4) (hcd : X.cd ≤ 8)
    {capf : ℕ → ℕ → Digest320} {flag : ℕ → ℕ → Prop}
    (hwalk : WalkOk treeHash capf flag (qw * X.w) (qw * X.w + X.cd) X.ws)
    (hlen : X.ws.length ≤ 2 ^ 16)
    (hfold : ∀ k, k + 1 < X.ws.length → (X.path (k + 1)).tie = .same →
      X.folds.getD (k + 1) 0 = X.folds.getD k 0) :
    PathPlacedHyp cert X (fun j ↦ pathTieW LeanVM.Guest.Deployed.fs (X.path j).tie.code X.w) := by
  intro j A P L hj hL
  have hj16 : j ≤ 2 ^ 16 := by omega
  have key : ∀ t : Tie, (X.path j).tie = t →
      CompleteAtDem LeanVM.Guest.Deployed.fs cert 16 (leanPcsPathName t.code X.w)
        (fun _ ↦ L) (pathArgs A P j) (PathOut X A j) (PopsExact (pathPops (X.path j)))
        (pathTieW LeanVM.Guest.Deployed.fs t.code X.w) := by
    intro t ht
    cases t with
    | first =>
      exact CompleteAtDem.monoN (ppReach_placed hR hw1 hw4 hcd hwalk hj (c := 0) (by decide) ht hL)
        (reachWords_le (by decide) _ _) fun _ _ _ _ _ h ↦ h
    | cap =>
      exact CompleteAtDem.monoN (ppReach_placed hR hw1 hw4 hcd hwalk hj (c := 1) (by decide) ht hL)
        (reachWords_le (by decide) _ _) fun _ _ _ _ _ h ↦ h
    | same =>
      exact CompleteAtDem.monoN
        (ppSame_placed_of_ok hw1 hw4 (hwalk j _ (X.path_get hj)) ht
          (fun k hk ↦ by
            subst hk
            exact hfold k hj ht) hL)
        (Nat.le_add_right _ _) fun _ _ _ _ _ h ↦ h
    | level d =>
      obtain ⟨hd, -, -, -, -, -, -⟩ := mergeTie hwalk hj ht
      obtain ⟨hlev, -, hbq, -⟩ := tieLevel' hd
      have hbq6 : ppB d < 6 := hbq
      have hh : X.hashed j = qw * ppI X.w d + ppB d := by
        rw [Lvl.hashed, ht]
        exact hlev.symm
      have hruns : X.runs j = if ppB d = 0 then ppI X.w d else ppI X.w d + 1 := by
        rw [Lvl.runs, hh]
        exact runsOfHashed_merge hbq
      have h := ppMerge_placed hR sameDigest_placed hw1 hw4 hwalk hj hj16 ht hL
      show CompleteAtDem _ _ 16 (leanPcsPathName (d + 3) X.w) _ _ _ _
        (pathTieW LeanVM.Guest.Deployed.fs (d + 3) X.w)
      rw [Nat.add_comm d 3]
      exact CompleteAtDem.monoN h (mergeTieW_le hruns fun _ ↦ partArmOf_lt hbq6)
        fun _ _ _ _ _ h' ↦ h'
  exact key _ rfl

/-! ## The honest walk -/

variable {i w cd : ℕ} {openings : List Opening} {alphas : List E}

theorem lvlOf_leafIndex' {k : ℕ} (hk : k < openings.length) :
    ((lvlOf i w cd openings alphas).path k).leafIndex =
      ((Prover.leanPcsOpenedQueries openings).getD k default).1.leafIndex := by
  rw [lvlOf_path hk]
  rfl

/-- **At the honest walk, a path at the position of the path before has its fold**: the two
openings are at one position, so they open one row. -/
theorem lvlOf_fold_same {root : Digest320}
    (hwalk : Walk treeHash root (qw * w + cd) ((Prover.leanPcsOpenedQueries openings).map (·.1)))
    {k : ℕ} (hk : k + 1 < openings.length)
    (htie : ((lvlOf i w cd openings alphas).path (k + 1)).tie = .same) :
    (lvlOf i w cd openings alphas).folds.getD (k + 1) 0 =
      (lvlOf i w cd openings alphas).folds.getD k 0 := by
  have hk0 : k < openings.length := by omega
  have hT := (lvlOf_ok (i := i) (alphas := alphas) hwalk hk).tie
  rw [htie] at hT
  obtain ⟨p', hbef, hpos, -⟩ := hT
  have hbef' : (lvlOf i w cd openings alphas).ws[k]? = some p' := hbef
  have e : (lvlOf i w cd openings alphas).path k = p' := by
    show (lvlOf i w cd openings alphas).ws.getD k default = p'
    rw [List.getD_eq_getElem?_getD, hbef']
    rfl
  rw [← e, lvlOf_leafIndex' hk0, lvlOf_leafIndex' hk] at hpos
  have hmem : ∀ m < openings.length, ((Prover.leanPcsOpenedQueries openings).getD m default).1 ∈
      (Prover.leanPcsOpenedQueries openings).map (·.1) := fun m hm ↦ by
    have hm' : m < (Prover.leanPcsOpenedQueries openings).length := by
      rw [opened_length]
      exact hm
    rw [List.getD_eq_getElem _ _ hm']
    exact List.mem_map_of_mem (List.getElem_mem hm')
  have hleaf := (hwalk.agree _ (hmem k hk0) _ (hmem (k + 1) hk)).1 hpos
  rw [lvlOf_fold hk, lvlOf_fold hk0, hleaf]

/-- **`lean_pcs_queries`' placed lemma at the honest walk, in the form `lean_pcs_tree` takes it**
(`QueriesPlacedW`): at level `i` of `2^n` words, on a phase of the level's count of openings whose
rows have the level's width and whose openings, sorted by position, are in the order of the walk,
on what the rows fold by at the level's challenges, with the level's words `queriesLq`. -/
theorem queriesPlacedAll (hR : B1.VerifySub.DeployedRuns cert) {n i : ℕ} (h16 : 16 ≤ n)
    (h32 : n ≤ 32) (hi : i < levelCount n)
    {openings : List Opening} {alphas : List E} {root : Digest320}
    (hlen : openings.length = levelQueries n i) (hal : alphas.length = levelFold i)
    (hrows : ∀ o ∈ openings, o.leaf.length = rowLen (levelBase i) (levelFolds i))
    (hwalk : Walk treeHash root (levelDepth n i) ((Prover.leanPcsOpenedQueries openings).map (·.1)))
    (sqE queriesE : ℕ) (winsE : ℕ → ℕ) :
    QueriesPlacedW cert n i openings alphas (ptr queriesE) (ptr sqE * gen ^ winTabAt)
      (queriesLq i (levelWindows n i) (levelCapDepth n i) openings alphas sqE queriesE winsE) := by
  have hrow := levelTables h16 h32 hi
  have hq9 := hrow.queries_lt
  have hcmax := hrow.capDepth_lt
  have hw1 := hrow.windows_pos
  have hw4 := hrow.windows_le
  have hdep := hrow.depth_eq
  have hdep' : qw * levelWindows n i + levelCapDepth n i = levelDepth n i := by omega
  have hcd8 : levelCapDepth n i ≤ 8 := Nat.le_of_lt (lt_of_lt_of_le hcmax (by decide))
  have hwalk' := hwalk
  rw [← hdep'] at hwalk'
  have hXl : (lvlOf i (levelWindows n i) (levelCapDepth n i) openings alphas).ws.length =
      levelQueries n i := lvlOf_length.trans hlen
  have hq16 : levelQueries n i ≤ 2 ^ 16 := le_trans (le_of_lt hq9) (by decide)
  refine queriesPlacedW hR h16 h32 hi hlen hal hrows hwalk
    (Bp := fun k ↦ pathTieW LeanVM.Guest.Deployed.fs
      ((lvlOf i (levelWindows n i) (levelCapDepth n i) openings alphas).path k).tie.code
      (levelWindows n i))
    (leanPcsPath_placed hR (X := lvlOf i (levelWindows n i) (levelCapDepth n i) openings alphas) hw1 hw4
      hcd8 (Walk.walkOk (h := hwalk') (hd := Nat.le_add_right _ _)) (by rw [hXl]; exact hq16)
      fun k hk htie ↦ lvlOf_fold_same hwalk' (lt_of_lt_of_eq hk lvlOf_length) htie)
    (fun k ↦ pathTieW_le _ ?_) sqE queriesE winsE
  by_cases hk : k < openings.length
  · exact (lvlOf_ok (i := i) (alphas := alphas) hwalk' hk).code_lt
  · have hle : (lvlOf i (levelWindows n i) (levelCapDepth n i) openings alphas).ws.length ≤ k := by
      rw [lvlOf_length]
      omega
    have e : (lvlOf i (levelWindows n i) (levelCapDepth n i) openings alphas).path k = default := by
      simp [Lvl.path, List.getD_eq_getElem?_getD, List.getElem?_eq_none hle]
    rw [e]
    exact Nat.lt_add_right _ (by decide)

end
end LeanVM.Guest.B1.LeanPcs
