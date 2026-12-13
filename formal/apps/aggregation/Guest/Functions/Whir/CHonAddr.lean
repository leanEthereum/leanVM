/-
  Guest.Functions.Whir.CHonAddr

  Where open_stacked's body materializes the sponge's pointer: its frame addresses, level by level,
  each a pointer the level passes `opening_message` or `level_positions`.
-/

module

public import Guest.Functions.Whir.CHonStep
public import Guest.Functions.Place.OsProtoSpec
public import Guest.Functions.Whir.CHonNames
import Mathlib.Data.List.GetD

/-!
# The body's frame addresses

`osMsgPtrV c l`: the value level `l` passes `opening_message` as the sponge's pointer, materialized
after its rounds (`osPtr`), the first argument of its `opening_message` frame (`osPreA_om`). The
body's frame addresses (`Stmt.addrS`), in order, are each non-final level's `osMsgPtrV` and
`level_positions`' pointer argument, then the final level's `osMsgPtrV` (`osBodyA_addrs`), when every
level's rounds leave the sponge a run (`osRndSt_run`): only `osPtr` writes a frame address, and only
on a run (`addrs_osPtr`); the final level's positions find the sponge a pointer. `osAddrA_of`:
`OsAddrA` from the named calls' values (`OsNamedA`) and the helpers' dispatches' (`OsHelperVals`).
-/

namespace LeanVM.Guest.Functions.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.Functions
open LeanVM.Guest.Value LeanVM.Guest.Memory
open Common.Parameters

@[expose] public section

/-! ## Blocks without a frame address -/

theorem addrS_rename_none (r : V → V) {s : Stmt} (h : Stmt.addrS s = none) :
    Stmt.addrS (s.rename r) = none := by
  cases s with
  | atom a =>
    cases a with
    | frameAddr p run => cases run <;> simp_all [Stmt.addrS, Stmt.rename, Atom.rename]
    | _ => rfl
  | _ => rfl

theorem addrs_renameList (r : V → V) : ∀ {l : List Stmt}, l.filterMap Stmt.addrS = [] →
    (Stmt.renameList r l).filterMap Stmt.addrS = []
  | [], _ => rfl
  | s :: l, h => by
    rw [List.filterMap_cons] at h
    split at h
    · rw [Stmt.renameList, List.filterMap_cons, addrS_rename_none r ‹_›]
      exact addrs_renameList r h
    · exact absurd h (by simp)

theorem addrs_gcPre (b : ℕ) : (gcPre b).filterMap Stmt.addrS = [] := by
  rw [gcPre, List.filterMap_append, List.filterMap_append, List.filterMap_flatten, List.map_map,
    List.flatten_eq_nil_iff.mpr fun l hl ↦ by obtain ⟨i, -, rfl⟩ := List.mem_map.mp hl; rfl]
  rfl

theorem addrs_gcInlineT (b o : ℕ) (w tabs : V) : (gcInlineT b o w tabs).filterMap Stmt.addrS = [] :=
  addrs_renameList _ (addrs_gcPre b)

theorem addrs_osMat (b o k : ℕ) : (osMat b o k).1.filterMap Stmt.addrS = [] := by
  unfold osMat; split <;> rfl

theorem addrs_osMatP (plan : List (ℕ × ℕ × ℕ)) (mats : List OsMat) (base off k : ℕ) :
    (osMatP plan mats base off k).1.filterMap Stmt.addrS = [] := by
  unfold osMatP; split <;> rfl

theorem addrs_osHsCoefs (src dst : ℕ) (sc : ℕ → ℕ) (si di : ℕ) : ∀ n i k,
    (osHsCoefs src dst sc si di n i k).1.filterMap Stmt.addrS = []
  | 0, _, _ => rfl
  | n + 1, i, k => by
    simp only [osHsCoefs, List.filterMap_append, addrs_osHsCoefs src dst sc si di n, List.append_nil]
    unfold osHsCoef; split <;> rfl

theorem addrs_osStIn (run : Bool) (sp b : ℕ) : (osStIn run sp b).filterMap Stmt.addrS = [] := by
  unfold osStIn; split <;> rfl

theorem addrs_osPad (pad : Option ℕ) (k : ℕ) : (osPad pad k).1.filterMap Stmt.addrS = [] := by
  unfold osPad; split <;> rfl

/-- **`osPtr`'s frame address** on a run: at its pointer. -/
theorem addrs_osPtr_run {s : OsSt} (h : s.run = true) :
    ((osPtr s).1.filterMap Stmt.addrS).map Prod.fst = [.n (osPtr s).2.sp] := by
  simp only [osPtr, h, ↓reduceIte]
  rfl

/-- `osPtr` on a pointer writes no frame address. -/
theorem addrs_osPtr_ptr {s : OsSt} (h : s.run = false) : (osPtr s).1.filterMap Stmt.addrS = [] := by
  simp only [osPtr, h, Bool.false_eq_true, ↓reduceIte]
  rfl

theorem addrs_round (c : OsCfg) (i : ℕ) (s : OsSt) : (osRound c i s).1.filterMap Stmt.addrS = [] := by
  simp only [osRound, osRoundCore, List.filterMap_append, List.filterMap_cons, addrs_osStIn, addrs_osPad,
    addrs_gcInlineT]
  rfl

theorem addrs_rounds (c : OsCfg) : ∀ i n s, (osRounds c i n s).1.filterMap Stmt.addrS = []
  | _, 0, _ => rfl
  | i, n + 1, s => by
    simp only [osRounds, List.filterMap_append, addrs_round, addrs_rounds c (i + 1) n, List.append_nil]

theorem addrs_rates (c : OsCfg) (lvl : ℕ) (s : OsSt) : (osRates c lvl s).1.filterMap Stmt.addrS = [] := by
  simp only [osRates, List.filterMap_append, addrs_osPad]
  rfl

theorem addrs_finalMsg (c : OsCfg) (lv : OsLv) (s : OsSt) :
    (osFinalMsg c lv s).1.filterMap Stmt.addrS = (osPtr s).1.filterMap Stmt.addrS := by
  simp only [osFinalMsg, osCurS, List.filterMap_append, addrs_osMat, List.nil_append]
  exact List.append_nil _

theorem addrs_commit (c : OsCfg) (lvl : ℕ) (lv : OsLv) (s : OsSt) :
    (osCommit c lvl lv s).1.filterMap Stmt.addrS = (osPtr { s with k := s.k + 2 }).1.filterMap Stmt.addrS := by
  simp only [osCommit, osCurS, osMatS, List.filterMap_append, addrs_osMat, addrs_osMatP, addrs_gcInlineT,
    addrs_osPad, List.nil_append]
  rw [show (osHeap (2 + lv.folds) s.k).filterMap Stmt.addrS = [] from rfl, List.nil_append]
  refine (congrArg (fun t ↦ _ ++ t) ?_).trans (List.append_nil _)
  rfl

theorem addrs_qgrind (s : OsSt) : (osQGrind s).1.filterMap Stmt.addrS = [] := addrs_gcInlineT ..

theorem addrs_positions (c : OsCfg) (lvl : ℕ) (s : OsSt) :
    (osPositions c lvl s).1.filterMap Stmt.addrS = (osPtr s).1.filterMap Stmt.addrS := by
  simp only [osPositions, List.filterMap_append]
  exact List.append_nil _

theorem addrs_lam (s : OsSt) : (osLam s).1.filterMap Stmt.addrS = [] := by
  simp only [osLam, List.filterMap_append, addrs_osStIn, addrs_osPad]
  rfl

theorem addrs_hsMid (c : OsCfg) (lvl : ℕ) (lv : OsLv) (s : OsSt) :
    (osHsMid c lvl lv s).1.filterMap Stmt.addrS = [] :=
  addrs_osHsCoefs ..

theorem addrs_hsFinal (c : OsCfg) (lv : OsLv) (s : OsSt) :
    (osHsFinal c lv s).1.filterMap Stmt.addrS = [] := by
  simp only [osHsFinal, List.filterMap_append, addrs_osHsCoefs, List.append_nil]
  rfl

theorem addrs_queries (c : OsCfg) (lvl : ℕ) (lv : OsLv) (s : OsSt) :
    (osQueries c lvl lv s).1.filterMap Stmt.addrS = [] := by
  by_cases h : lvl = c.yrLevel <;>
    simp only [osQueries, h, ↓reduceIte, osMatS, List.filterMap_append, addrs_osMatP] <;> rfl

theorem addrs_glue (c : OsCfg) (lvl : ℕ) (s : OsSt) : (osGlue c lvl s).1.filterMap Stmt.addrS = [] := rfl

theorem addrs_head (c : OsCfg) : (osHead c).1.filterMap Stmt.addrS = [] := by
  simp only [osHead, List.filterMap_append, List.filterMap_flatten, List.map_map]
  rw [List.flatten_eq_nil_iff.mpr fun l hl ↦ by obtain ⟨i, -, rfl⟩ := List.mem_map.mp hl; rfl]
  have hl : (osLanes c).filterMap Stmt.addrS = [] := by
    refine List.filterMap_eq_nil_iff.mpr fun a ha ↦ ?_
    simp only [osLanes, List.mem_append, List.mem_cons, List.mem_map, List.mem_range,
      List.not_mem_nil, or_false] at ha
    rcases ha with ((rfl | rfl | rfl) | ⟨i, -, rfl⟩) | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  rw [hl]
  rfl

/-! ## A level's frame addresses -/

/-- The value level `l` at the state `s` passes `opening_message` as the sponge's pointer: the state
after its rounds, materialized (`osPtr`; a non-final level two values on, past `sent`). -/
def osMsgPtrAt (c : OsCfg) (l : ℕ) (lv : OsLv) (s : OsSt) : V :=
  let s1 := osRndSt c l lv s
  if l = c.yrLevel then .n (osPtr s1).2.sp else .n (osPtr { s1 with k := s1.k + 2 }).2.sp

/-- Level `l`'s pointer passed to `opening_message`, in the body. -/
abbrev osMsgPtrV (c : OsCfg) (l : ℕ) : V := osMsgPtrAt c l (osLvA c l) (osStAt c l)

/-- A level's frame addresses, block by block: the message's and the positions' `osPtr`s. -/
theorem osLevel_addrS (c : OsCfg) (l : ℕ) (lv : OsLv) (s : OsSt) :
    (osLevel c l lv s).1.filterMap Stmt.addrS =
      if l = c.yrLevel then (osPtr (osRndSt c l lv s)).1.filterMap Stmt.addrS ++
        (osPtr (osQGrind (osFinalMsg c lv (osRndSt c l lv s)).2).2).1.filterMap Stmt.addrS
      else (osPtr { osRndSt c l lv s with k := (osRndSt c l lv s).k + 2 }).1.filterMap Stmt.addrS ++
        (osPtr (osQGrind (osCommit c l lv (osRndSt c l lv s)).2).2).1.filterMap Stmt.addrS := by
  unfold osLevel
  by_cases h : l = c.yrLevel
  · simp only [h, ↓reduceIte, List.filterMap_append, addrs_rates, addrs_rounds, addrs_finalMsg, addrs_qgrind,
      addrs_positions, addrs_hsFinal, addrs_queries, List.nil_append, List.append_nil]
    rfl
  · simp only [h, ↓reduceIte, List.filterMap_append, addrs_rates, addrs_rounds, addrs_commit, addrs_qgrind,
      addrs_positions, addrs_lam, addrs_hsMid, addrs_queries, addrs_glue, List.nil_append, List.append_nil]
    rfl

/-- **The final level's frame address**, the rounds leaving the sponge a run: its message's. -/
theorem osLevel_addrs_fin (c : OsCfg) (lv : OsLv) (s : OsSt) (hr : (osRndSt c c.yrLevel lv s).run = true) :
    ((osLevel c c.yrLevel lv s).1.filterMap Stmt.addrS).map Prod.fst = [osMsgPtrAt c c.yrLevel lv s] := by
  rw [osLevel_addrS]
  simp only [↓reduceIte, List.map_append]
  rw [addrs_osPtr_run hr, addrs_osPtr_ptr (s := (osQGrind (osFinalMsg c lv (osRndSt c c.yrLevel lv s)).2).2) rfl]
  simp only [osMsgPtrAt, ↓reduceIte, List.map_nil, List.append_nil]

/-- **A non-final level's frame addresses**, the rounds leaving the sponge a run: its message's and
its positions'. -/
theorem osLevel_addrs_mid (c : OsCfg) {l : ℕ} (hl : l ≠ c.yrLevel) (lv : OsLv) (s : OsSt)
    (hr : (osRndSt c l lv s).run = true) :
    ((osLevel c l lv s).1.filterMap Stmt.addrS).map Prod.fst =
      [osMsgPtrAt c l lv s, (osPosCall (osQGrind (osCommit c l lv (osRndSt c l lv s)).2).2).1.getD 1 default] := by
  rw [osLevel_addrS]
  simp only [hl, ↓reduceIte, List.map_append]
  rw [addrs_osPtr_run (s := { osRndSt c l lv s with k := (osRndSt c l lv s).k + 2 }) hr,
    addrs_osPtr_run (s := (osQGrind (osCommit c l lv (osRndSt c l lv s)).2).2) rfl]
  simp only [osMsgPtrAt, hl, ↓reduceIte]
  rfl

/-! ## The sponge a run after the rounds -/

theorem osRounds_run_of (c : OsCfg) : ∀ (i n : ℕ) (s : OsSt), s.run = true ∨ 1 ≤ n →
    (osRounds c i n s).2.run = true
  | _, 0, _, h => h.resolve_right (by omega)
  | i, n + 1, s, _ => osRounds_run_of c (i + 1) n (osRound c i s).2 (Or.inl rfl)

/-- The rounds leave the sponge a run: past a round, or from a run. -/
theorem osRndSt_run {c : OsCfg} {l : ℕ} {lv : OsLv} {s : OsSt} (h : s.run = true ∨ 1 ≤ lv.folds) :
    (osRndSt c l lv s).run = true :=
  osRounds_run_of c _ _ _ h

/-- A non-final level leaves the sponge a run, `λ`'s. -/
theorem osLevel_run {c : OsCfg} {l : ℕ} {lv : OsLv} {s : OsSt} (h : l ≠ c.yrLevel) :
    (osLevel c l lv s).2.run = true := by
  unfold osLevel osGlue osQueries
  simp only [h, ↓reduceIte]
  rfl

/-- **Every level's rounds leave the sponge a run**, each non-final level folding. -/
theorem osRndSt_runAll {c : OsCfg} (hy : c.yrLevel + 1 = c.levels.length) (hy0 : c.yrLevel ≠ 0)
    (hf : ∀ l < c.yrLevel, 1 ≤ (osLvA c l).folds) :
    ∀ l < c.levels.length, (osRndSt c l (osLvA c l) (osStAt c l)).run = true := by
  intro l hl
  by_cases h : l = c.yrLevel
  · refine osRndSt_run (Or.inl ?_)
    obtain ⟨k, hk⟩ : ∃ k, l = k + 1 := ⟨l - 1, by omega⟩
    subst hk
    rw [osStAt, osStFrom_get c 0 c.levels _ k (by omega), Nat.zero_add]
    exact osLevel_run (by omega)
  · exact osRndSt_run (Or.inr (hf l (by omega)))

/-- A non-final level's dispatch into `level_positions`, after its commitment. -/
theorem osLpCallOf_mid {c : OsCfg} {l : ℕ} (hl : l ≠ c.yrLevel) :
    osLpCallOf c l = osPosCall (osQGrind (osCommit c l (osLvA c l) (osRndSt c l (osLvA c l) (osStAt c l))).2).2 := by
  unfold osLpCallOf osPosSt
  simp only [hl, ↓reduceIte]
  rfl

/-- Entry `2l + j` of a flattened list and more, the lists before the `l`-th pairs. -/
theorem flatten_append_getD {α : Type} (d : α) (R : List α) : ∀ (Fs : List (List α)) (l j : ℕ),
    (∀ i < l, (Fs.getD i []).length = 2) → j < (Fs.getD l []).length →
    (Fs.flatten ++ R).getD (2 * l + j) d = (Fs.getD l []).getD j d
  | [], _, _, _, hj => by simp at hj
  | F :: Fs, 0, j, _, hj => by
    simp only [List.getD_cons_zero] at hj ⊢
    rw [List.flatten_cons, List.append_assoc, Nat.mul_zero, Nat.zero_add, List.getD_append _ _ _ _ hj]
  | F :: Fs, l + 1, j, h2, hj => by
    have hF : F.length = 2 := h2 0 (by omega)
    rw [List.flatten_cons, List.append_assoc, show 2 * (l + 1) + j = F.length + (2 * l + j) by omega,
      List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left]
    exact flatten_append_getD d R Fs l j (fun i hi ↦ h2 (i + 1) (by omega)) hj

/-- **The body's frame addresses**, every level's rounds leaving the sponge a run: each non-final
level's `opening_message` pointer and `level_positions`' pointer argument, then the final level's
`opening_message` pointer. -/
theorem osBodyA_addrs (c : OsCfg) (hy : c.yrLevel + 1 = c.levels.length)
    (hrun : ∀ l < c.levels.length, (osRndSt c l (osLvA c l) (osStAt c l)).run = true) :
    (∀ l < c.yrLevel, (((osBodyA c).filterMap Stmt.addrS).getD (2 * l) default).1 = osMsgPtrV c l ∧
      (((osBodyA c).filterMap Stmt.addrS).getD (2 * l + 1) default).1 = (osLpCallOf c l).1.getD 1 default) ∧
    (((osBodyA c).filterMap Stmt.addrS).getD (2 * c.yrLevel) default).1 = osMsgPtrV c c.yrLevel := by
  set F : ℕ → List V := fun i ↦
    ((osLevel c i (c.levels.getD i default) (osStAt c i)).1.filterMap Stmt.addrS).map Prod.fst with hF
  set G := (List.range c.levels.length).map F with hG
  set tl := osTail c (osLevels c 0 c.levels (osHead c).2).2
  set R := ((tl.1 ++ (osFinishA c tl.2.1 tl.2.2).1).filterMap Stmt.addrS).map Prod.fst
  have hA : ∀ j, (((osBodyA c).filterMap Stmt.addrS).getD j default).1 = (G.flatten ++ R).getD j default := by
    intro j
    have hlv : ((osLevels c 0 c.levels (osHead c).2).1.filterMap Stmt.addrS).map Prod.fst = G.flatten := by
      rw [osLevels_split, List.filterMap_flatten, List.map_map, List.map_flatten, List.map_map]
      simp only [Nat.zero_add]
      rfl
    have e : ((osBodyA c).filterMap Stmt.addrS).map Prod.fst = G.flatten ++ R := by
      simp only [osBodyA, List.filterMap_append, addrs_head, List.nil_append, List.map_append, hlv, R, tl]
    rw [← e, show (default : V) = (default : V × V).1 from rfl, List.getD_map]
  have hFm : ∀ l < c.yrLevel, F l = [osMsgPtrV c l, (osLpCallOf c l).1.getD 1 default] := fun l hl ↦ by
    rw [osLpCallOf_mid (show l ≠ c.yrLevel by omega)]
    exact osLevel_addrs_mid c (by omega) _ _ (hrun l (by omega))
  have hFf : F c.yrLevel = [osMsgPtrV c c.yrLevel] := osLevel_addrs_fin c _ _ (hrun _ (by omega))
  have hget : ∀ i < c.levels.length, G.getD i [] = F i := fun i hi ↦ by
    rw [hG, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range]
  have h2 : ∀ l ≤ c.yrLevel, ∀ i < l, (G.getD i []).length = 2 := fun l hl i hi ↦ by
    rw [hget i (by omega), hFm i (by omega)]
    rfl
  refine ⟨fun l hl ↦ ⟨?_, ?_⟩, ?_⟩
  · have e := flatten_append_getD (default : V) R G l 0 (h2 l hl.le)
      (by rw [hget l (by omega), hFm l hl]; simp)
    rw [Nat.add_zero, hget l (by omega), hFm l hl] at e
    rw [hA, e]
    rfl
  · have e := flatten_append_getD (default : V) R G l 1 (h2 l hl.le)
      (by rw [hget l (by omega), hFm l hl]; simp)
    rw [hget l (by omega), hFm l hl] at e
    rw [hA, e]
    rfl
  · have e := flatten_append_getD (default : V) R G c.yrLevel 0 (h2 _ le_rfl)
      (by rw [hget _ (by omega), hFf]; simp)
    rw [Nat.add_zero, hget _ (by omega), hFf] at e
    rw [hA, e]
    rfl

/-! ## The frames passing them -/

/-- **Level `l`'s `opening_message` frame passes its pointer `osMsgPtrV c l` first.** -/
theorem osPreA_om (c : OsCfg) (l : ℕ) :
    ∃ x ∈ (osPreA c l).filterMap Stmt.callS,
      x.2.1 = (if l = c.yrLevel then omName (c.yrLen + (osLvA c l).folds, 1)
        else omName (2 + (osLvA c l).folds, 1)) ∧
      x.2.2.1.head? = some (osMsgPtrV c l) := by
  by_cases h : l = c.yrLevel
  · subst h
    set s1 := osRndSt c c.yrLevel (osLvA c c.yrLevel) (osStAt c c.yrLevel)
    refine ⟨(none, omName (c.yrLen + (osLvA c c.yrLevel).folds, 1),
        [.n (osPtr s1).2.sp, .n (osCurS (osPtr s1).2).2.1, .n (osFmsg c)], osRun (osCurS (osPtr s1).2).2.2.k 4),
      List.mem_filterMap.mpr ⟨.call (omName (c.yrLen + (osLvA c c.yrLevel).folds, 1))
        [.n (osPtr s1).2.sp, .n (osCurS (osPtr s1).2).2.1, .n (osFmsg c)] (osRun (osCurS (osPtr s1).2).2.2.k 4), ?_,
        rfl⟩, by simp only [↓reduceIte], ?_⟩
    · unfold osPreA
      simp only [↓reduceIte]
      exact List.mem_append_left _ (List.mem_append_right _ (by
        unfold osFinalMsg
        exact List.mem_append_right _ (List.mem_append_right _ (List.mem_singleton.mpr rfl))))
    · simp only [osMsgPtrAt, ↓reduceIte]
      rfl
  · set s1 := osRndSt c l (osLvA c l) (osStAt c l)
    set m := osPtr { s1 with k := s1.k + 2 }
    refine ⟨(none, omName (2 + (osLvA c l).folds, 1), [.n m.2.sp, .n (osCurS m.2).2.1, .n (s1.k + 1)],
        osRun (osCurS m.2).2.2.k 4),
      List.mem_filterMap.mpr ⟨.call (omName (2 + (osLvA c l).folds, 1))
        [.n m.2.sp, .n (osCurS m.2).2.1, .n (s1.k + 1)] (osRun (osCurS m.2).2.2.k 4), ?_, rfl⟩,
      by simp only [h, ↓reduceIte], ?_⟩
    · unfold osPreA
      simp only [h, ↓reduceIte]
      exact List.mem_append_left _ (List.mem_append_right _ (by
        unfold osCommit
        exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
          (List.mem_append_left _ (List.mem_singleton.mpr rfl))))))
    · simp only [osMsgPtrAt, h, ↓reduceIte]
      rfl

/-! ## The frame addresses at the sponge's pointers -/

theorem map_getD_of_eq {L : List V} {σ : Val} {ys : List E} (h : L.map σ = ys) {i : ℕ} (hi : i < ys.length) :
    σ (L.getD i default) = ys.getD i 0 := by
  subst h
  rw [List.length_map] at hi
  rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map]

/-- **The body's frame addresses at the sponge's pointers**, from its named calls' and its helpers'
dispatches' values, every level's rounds leaving the sponge a run. -/
theorem osAddrA_of {c : OsCfg} {Sp : OsSpD} {b : ℕ} {own : List (List E)} {cur tabs : E} {xs : List E}
    {z : ℕ} {σ : Val} (hy : c.yrLevel + 1 = c.levels.length)
    (hrun : ∀ l < c.levels.length, (osRndSt c l (osLvA c l) (osStAt c l)).run = true)
    (hnm : HonNames c) (hN : OsNamedA c b own cur xs Sp σ)
    (hH : OsHelperVals c b tabs own (osLvDA c Sp) z σ) : OsAddrA c Sp σ := by
  obtain ⟨hA, hAf⟩ := osBodyA_addrs c hy hrun
  have hom : ∀ l < c.levels.length, ∀ n, osKindOf (if l = c.yrLevel then omName (c.yrLen + (osLvA c l).folds, 1)
      else omName (2 + (osLvA c l).folds, 1)) = some (.msg n 1) → σ (osMsgPtrV c l) = osMsgPtrA c Sp l := by
    intro l hl n hk
    obtain ⟨x, hx, hf, hh⟩ := osPreA_om c l
    rw [← hf] at hk
    obtain ⟨-, cu, out, ha, -⟩ := (hN.1 l hl x hx).1 n 1 hk
    match e : x.2.2.1, hh, ha with
    | a :: as, hh, ha =>
      rw [List.head?_cons, Option.some.injEq] at hh
      rw [List.map_cons, List.cons.injEq] at ha
      rw [← hh]
      exact ha.1
  simp only [OsAddrA]
  refine ⟨fun l hl ↦ ⟨?_, ?_⟩, ?_⟩
  · rw [(hA l hl).1, hom l (by omega) _
      (by simp only [show l ≠ c.yrLevel by omega, ↓reduceIte]; exact (hnm.2.2.2.1 l hl).1)]
    simp only [osMsgPtrA, show l ≠ c.yrLevel by omega, ↓reduceIte]
  · rw [(hA l hl).2, map_getD_of_eq (hH l (by omega)).1 (by simp)]
    simp only [osLvDA, show l ≠ c.yrLevel by omega, ↓reduceIte, List.getD_cons_succ, List.getD_cons_zero]
  · rw [hAf, hom _ (by omega) _ (by simp only [↓reduceIte]; exact hnm.2.2.1)]
    simp only [osMsgPtrA, ↓reduceIte]

end
end LeanVM.Guest.Functions.Whir
