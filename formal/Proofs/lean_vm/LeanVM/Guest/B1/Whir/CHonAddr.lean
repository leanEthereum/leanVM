/-
  LeanVM.Guest.B1.Whir.CHonAddr

  Where open_stacked's body materializes the sponge's pointer: its frame addresses, level by level,
  each a pointer the level passes `plain_round`, `squeeze_point_from` or `level_positions`.
-/

module

public import LeanVM.Guest.B1.Whir.CHonStep
public import LeanVM.Guest.B1.Place.OsProtoSpec
public import LeanVM.Guest.B1.Whir.CHonNames
import Mathlib.Data.List.GetD

/-!
# The body's frame addresses

The body's frame addresses (`Stmt.addrS`), in order (`osBodyA_addrs`), every level folding: level
`0`'s root halves' output run (`osT1At`, the first argument of its `squeeze_point_from` frame,
`osPreA_spf`) and `level_positions`' pointer argument, then each later level's first round's pointer
(`osRndPtrAt`, the first argument of its first `plain_round` frame, `osRndCalls_head`), and at a
non-final level those two again. Only `osPtr` on a run and the commitment write a frame address;
a level after a non-final one enters on `λ`'s run (`osStAt_run`), and after its rounds the sponge is
a pointer (`osRounds_ptr`). `osAddrA_of`: `OsAddrA` from the named calls' values (`OsNamedA`) and the
helpers' dispatches' (`OsHelperVals`).
-/

namespace LeanVM.Guest.B1.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Core.Value LeanVM.Core.Memory LeanVM.Guest.Memory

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

theorem addrs_osHsCoefs (src dst : ℕ) (sc : ℕ → ℕ) : ∀ n i k,
    (osHsCoefs src dst sc n i k).1.filterMap Stmt.addrS = []
  | 0, _, _ => rfl
  | n + 1, i, k => by
    simp only [osHsCoefs, List.filterMap_append, addrs_osHsCoefs src dst sc n, List.append_nil]
    unfold osHsCoef; split <;> rfl

theorem addrs_osStIn (run : Bool) (sp b : ℕ) : (osStIn run sp b).filterMap Stmt.addrS = [] := by
  unfold osStIn; split <;> rfl

theorem addrs_osPad (pad : Option ℕ) (k : ℕ) : (osPad pad k).1.filterMap Stmt.addrS = [] := by
  unfold osPad; split <;> rfl

/-- **`osPtr`'s frame address**: on a run at its pointer, none on a pointer. -/
theorem addrs_osPtr (s : OsSt) :
    ((osPtr s).1.filterMap Stmt.addrS).map Prod.fst = if s.run then [.n (osPtr s).2.sp] else [] := by
  cases h : s.run <;> simp only [osPtr, h, Bool.false_eq_true, ↓reduceIte] <;> rfl

/-- `osPtr` on a pointer writes no frame address. -/
theorem addrs_osPtr_ptr {s : OsSt} (h : s.run = false) : (osPtr s).1.filterMap Stmt.addrS = [] := by
  simp only [osPtr, h, Bool.false_eq_true, ↓reduceIte]
  rfl

theorem addrs_osMatS (plan : List (ℕ × ℕ × ℕ)) (base off : ℕ) (s : OsSt) :
    (osMatS plan base off s).1.filterMap Stmt.addrS = [] :=
  addrs_osMatP ..

theorem addrs_osCurS (s : OsSt) : (osCurS s).1.filterMap Stmt.addrS = [] := addrs_osMat ..

/-- A round's frame address is its `osPtr`'s. -/
theorem addrs_round (c : OsCfg) (i : ℕ) (s : OsSt) :
    (osRound c i s).1.filterMap Stmt.addrS = (osPtr s).1.filterMap Stmt.addrS := by
  simp only [osRound, List.filterMap_append, addrs_osCurS, List.nil_append]
  exact List.append_nil _

/-- Rounds from a pointer write no frame address. -/
theorem addrs_rounds_ptr (c : OsCfg) : ∀ i n (s : OsSt), s.run = false →
    (osRounds c i n s).1.filterMap Stmt.addrS = []
  | _, 0, _, _ => rfl
  | i, n + 1, s, h => by
    simp only [osRounds, List.filterMap_append, addrs_round, addrs_osPtr_ptr h,
      addrs_rounds_ptr c (i + 1) n (osRound c i s).2 rfl, List.append_nil]

/-- At least one round: the first round's `osPtr` writes the rounds' only frame address. -/
theorem addrs_rounds (c : OsCfg) (i n : ℕ) (s : OsSt) (hn : 1 ≤ n) :
    (osRounds c i n s).1.filterMap Stmt.addrS = (osPtr s).1.filterMap Stmt.addrS := by
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [osRounds, List.filterMap_append, addrs_round, addrs_rounds_ptr c (i + 1) n (osRound c i s).2 rfl,
    List.append_nil]

/-- After at least one round the sponge is a pointer. -/
theorem osRounds_ptr (c : OsCfg) : ∀ i n (s : OsSt), 1 ≤ n → (osRounds c i n s).2.run = false
  | _, 0, _, h => absurd h (by omega)
  | _, 1, _, _ => rfl
  | i, n + 2, s, _ => osRounds_ptr c (i + 1) (n + 1) _ (by omega)

theorem addrs_rates (c : OsCfg) (lvl : ℕ) (s : OsSt) : (osRates c lvl s).1.filterMap Stmt.addrS = [] := by
  simp only [osRates, List.filterMap_append, addrs_osPad]
  rfl

theorem addrs_finalMsg (c : OsCfg) (s : OsSt) :
    (osFinalMsg c s).1.filterMap Stmt.addrS = (osPtr s).1.filterMap Stmt.addrS := by
  simp only [osFinalMsg, List.filterMap_append, addrs_osCurS, List.nil_append]
  exact List.append_nil _

/-- The commitment's frame address: the root halves' output run. -/
theorem addrs_commit (c : OsCfg) (lvl : ℕ) (lv : OsLv) (s : OsSt) :
    ((osCommit c lvl lv s).1.filterMap Stmt.addrS).map Prod.fst =
      [.n ((osPad s.pad (s.k + 11)).2.2 + 16)] := by
  simp only [osCommit, List.filterMap_append, addrs_osMatS, addrs_osStIn, addrs_osPad, List.nil_append]
  rfl

theorem addrs_qgrind (s : OsSt) : (osQGrind s).1.filterMap Stmt.addrS = [] := addrs_gcInlineT ..

theorem addrs_positions (c : OsCfg) (lvl : ℕ) (s : OsSt) :
    (osPositions c lvl s).1.filterMap Stmt.addrS = (osPtr s).1.filterMap Stmt.addrS := by
  simp only [osPositions, List.filterMap_append]
  exact List.append_nil _

theorem addrs_lam (s : OsSt) : (osLam s).1.filterMap Stmt.addrS = [] := by
  simp only [osLam, List.filterMap_append, addrs_osStIn, addrs_osPad]
  rfl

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

/-- The first round's sponge pointer at level `l` entering at `s`, materialized from a run. -/
def osRndPtrAt (c : OsCfg) (l : ℕ) (s : OsSt) : V := .n (osPtr (osRates c l s).2).2.sp

/-- The root halves' output run's pointer at level `l` entering at `s`. -/
def osT1At (c : OsCfg) (l : ℕ) (lv : OsLv) (s : OsSt) : V :=
  .n ((osPad (osRndSt c l lv s).pad ((osRndSt c l lv s).k + 11)).2.2 + 16)

/-- **A level's frame addresses**, at least one round: the first round's pointer when the level
enters on a run, then at a non-final level the root halves' output run and the positions' pointer. -/
theorem osLevel_addrs (c : OsCfg) (l : ℕ) (lv : OsLv) (s : OsSt) (hf : 1 ≤ lv.folds) :
    ((osLevel c l lv s).1.filterMap Stmt.addrS).map Prod.fst =
      (if s.run then [osRndPtrAt c l s] else []) ++
        if l = c.yrLevel then []
        else [osT1At c l lv s, (osPosCall (osQGrind (osCommit c l lv (osRndSt c l lv s)).2).2).1.getD 1 default] := by
  have hr := osRounds_ptr c lv.foldsOff lv.folds (osRates c l s).2 hf
  have e0 : ((osPtr (osRates c l s).2).1.filterMap Stmt.addrS).map Prod.fst =
      if s.run then [osRndPtrAt c l s] else [] := by
    rw [addrs_osPtr]; rfl
  unfold osLevel
  by_cases h : l = c.yrLevel
  · subst h
    have hp : (osPtr (osQGrind (osFinalMsg c
        (osRounds c lv.foldsOff lv.folds (osRates c c.yrLevel s).2).2).2).2).1.filterMap Stmt.addrS = [] :=
      addrs_osPtr_ptr rfl
    simp only [↓reduceIte, List.filterMap_append, addrs_rates, addrs_rounds _ _ _ _ hf, addrs_finalMsg,
      addrs_osPtr_ptr hr, addrs_qgrind, addrs_positions, addrs_hsFinal, addrs_queries, hp, List.nil_append,
      List.append_nil]
    exact e0
  · simp only [h, ↓reduceIte, List.filterMap_append, addrs_rates, addrs_rounds _ _ _ _ hf, addrs_qgrind,
      addrs_positions, addrs_lam, addrs_queries, addrs_glue, List.nil_append, List.append_nil,
      List.map_append, e0, addrs_commit, addrs_osPtr]
    rfl

/-- A non-final level leaves the sponge a run, `λ`'s. -/
theorem osLevel_run {c : OsCfg} {l : ℕ} {lv : OsLv} {s : OsSt} (h : l ≠ c.yrLevel) :
    (osLevel c l lv s).2.run = true := by
  unfold osLevel osGlue osQueries
  simp only [h, ↓reduceIte]
  rfl

/-- Level `0` enters on the parameter pointer. -/
theorem osStAt_zero_run (c : OsCfg) : (osStAt c 0).run = false := rfl

/-- **A later level enters on a run**, the level before it non-final. -/
theorem osStAt_run {c : OsCfg} (hy : c.yrLevel + 1 = c.levels.length) {l : ℕ} (hl0 : 0 < l)
    (hl : l ≤ c.yrLevel) : (osStAt c l).run = true := by
  obtain ⟨k, rfl⟩ : ∃ k, l = k + 1 := ⟨l - 1, by omega⟩
  rw [osStAt, osStFrom_get c 0 c.levels _ k (by omega), Nat.zero_add]
  exact osLevel_run (by omega)

/-- A non-final level's dispatch into `level_positions`, after its commitment. -/
theorem osLpCallOf_mid {c : OsCfg} {l : ℕ} (hl : l ≠ c.yrLevel) :
    osLpCallOf c l = osPosCall (osQGrind (osCommit c l (osLvA c l) (osRndSt c l (osLvA c l) (osStAt c l))).2).2 := by
  unfold osLpCallOf osPosSt osPosStL
  simp only [hl, ↓reduceIte]
  rfl

/-- Entry `n + j` of a flattened list and more, `n` the lengths of the lists before the `l`-th. -/
theorem flatten_append_getD {α : Type} (d : α) (R : List α) : ∀ (Fs : List (List α)) (l j : ℕ),
    j < (Fs.getD l []).length →
    (Fs.flatten ++ R).getD (((Fs.take l).map List.length).sum + j) d = (Fs.getD l []).getD j d
  | [], _, _, hj => by simp at hj
  | F :: Fs, 0, j, hj => by
    simp only [List.getD_cons_zero, List.take_zero, List.map_nil, List.sum_nil, Nat.zero_add] at hj ⊢
    rw [List.flatten_cons, List.append_assoc, List.getD_append _ _ _ _ hj]
  | F :: Fs, l + 1, j, hj => by
    rw [List.take_succ_cons, List.map_cons, List.sum_cons, List.flatten_cons, List.append_assoc, Nat.add_assoc,
      List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left]
    exact flatten_append_getD d R Fs l j hj

/-- The levels' frame addresses. -/
def osLvAddrs (c : OsCfg) (i : ℕ) : List V :=
  ((osLevel c i (c.levels.getD i default) (osStAt c i)).1.filterMap Stmt.addrS).map Prod.fst

theorem osLvAddrs_eq (c : OsCfg) (hy : c.yrLevel + 1 = c.levels.length) (hy0 : c.yrLevel ≠ 0)
    (hf : ∀ l < c.levels.length, 1 ≤ (osLvA c l).folds) {l : ℕ} (hl : l < c.levels.length) :
    osLvAddrs c l = (if 0 < l then [osRndPtrAt c l (osStAt c l)] else []) ++
      if l = c.yrLevel then [] else [osT1At c l (osLvA c l) (osStAt c l), (osLpCallOf c l).1.getD 1 default] := by
  unfold osLvAddrs
  rw [osLevel_addrs c l _ _ (hf l hl)]
  by_cases h0 : l = 0
  · subst h0
    have hy' : (0 : ℕ) ≠ c.yrLevel := fun h ↦ hy0 h.symm
    simp only [osStAt_zero_run, Bool.false_eq_true, ↓reduceIte, lt_self_iff_false, hy', List.nil_append,
      osLpCallOf_mid hy']
  · have hl0 : 0 < l := Nat.pos_of_ne_zero h0
    simp only [osStAt_run hy hl0 (show l ≤ c.yrLevel by omega), ↓reduceIte, hl0]
    by_cases hyl : l = c.yrLevel
    · simp only [hyl, ↓reduceIte]
    · simp only [hyl, ↓reduceIte, osLpCallOf_mid hyl]

/-- The frame addresses before level `l ≥ 1`: two at level `0`, three at each later level. -/
theorem osLvAddrs_before (c : OsCfg) (hy : c.yrLevel + 1 = c.levels.length) (hy0 : c.yrLevel ≠ 0)
    (hf : ∀ l < c.levels.length, 1 ≤ (osLvA c l).folds) :
    ∀ l, 1 ≤ l → l ≤ c.yrLevel → (((List.range l).map (osLvAddrs c)).map List.length).sum + 1 = 3 * l
  | 0, h, _ => absurd h (by omega)
  | 1, _, _ => by
    simp only [List.range_one, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      osLvAddrs_eq c hy hy0 hf (show 0 < c.levels.length by omega), lt_self_iff_false,
      show (0 : ℕ) ≠ c.yrLevel from fun h ↦ hy0 h.symm, ↓reduceIte, List.nil_append]
    rfl
  | l + 2, _, hl => by
    have ih := osLvAddrs_before c hy hy0 hf (l + 1) (by omega) (by omega)
    rw [List.range_succ, List.map_append, List.map_append, List.sum_append, List.map_singleton,
      List.map_singleton, List.sum_singleton, osLvAddrs_eq c hy hy0 hf (show l + 1 < c.levels.length by omega)]
    simp only [show 0 < l + 1 by omega, show l + 1 ≠ c.yrLevel by omega, ↓reduceIte, List.length_append,
      List.length_cons, List.length_nil]
    omega

/-- **The body's frame addresses**: level `0`'s root halves' output run and positions' pointer, then
each later level's first round's pointer, and at a non-final level its root halves' output run and
positions' pointer. -/
theorem osBodyA_addrs (c : OsCfg) (hy : c.yrLevel + 1 = c.levels.length) (hy0 : c.yrLevel ≠ 0)
    (hf : ∀ l < c.levels.length, 1 ≤ (osLvA c l).folds) :
    (∀ l < c.yrLevel, (((osBodyA c).filterMap Stmt.addrS).getD (3 * l) default).1 =
        osT1At c l (osLvA c l) (osStAt c l) ∧
      (((osBodyA c).filterMap Stmt.addrS).getD (3 * l + 1) default).1 = (osLpCallOf c l).1.getD 1 default) ∧
    ∀ l, 0 < l → l ≤ c.yrLevel →
      (((osBodyA c).filterMap Stmt.addrS).getD (3 * l - 1) default).1 = osRndPtrAt c l (osStAt c l) := by
  set G := (List.range c.levels.length).map (osLvAddrs c) with hG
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
  have hget : ∀ i < c.levels.length, G.getD i [] = osLvAddrs c i := fun i hi ↦ by
    rw [hG, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range]
  have htake : ∀ l ≤ c.levels.length, G.take l = (List.range l).map (osLvAddrs c) := fun l hl ↦ by
    rw [hG, ← List.map_take, List.take_range, Nat.min_eq_left hl]
  have hpos : ∀ l j, l < c.levels.length → j < (osLvAddrs c l).length →
      (((osBodyA c).filterMap Stmt.addrS).getD
        ((((List.range l).map (osLvAddrs c)).map List.length).sum + j) default).1 = (osLvAddrs c l).getD j default := by
    intro l j hl hj
    have e := flatten_append_getD (default : V) R G l j (by rw [hget l hl]; exact hj)
    rw [htake l hl.le, hget l hl] at e
    rw [hA, e]
  have hE := fun l (hl : l < c.levels.length) ↦ osLvAddrs_eq c hy hy0 hf hl
  refine ⟨fun l hl ↦ ?_, fun l hl0 hl ↦ ?_⟩
  · have hE' := hE l (by omega)
    simp only [show l ≠ c.yrLevel by omega, ↓reduceIte] at hE'
    by_cases h0 : l = 0
    · subst h0
      simp only [lt_self_iff_false, ↓reduceIte, List.nil_append] at hE'
      have e0 := hpos 0 0 (by omega) (by rw [hE']; simp)
      have e1 := hpos 0 1 (by omega) (by rw [hE']; simp)
      simp only [List.range_zero, List.map_nil, List.sum_nil, Nat.zero_add, hE'] at e0 e1
      exact ⟨e0, e1⟩
    · simp only [show 0 < l by omega, ↓reduceIte] at hE'
      have hb := osLvAddrs_before c hy hy0 hf l (by omega) (by omega)
      have e0 := hpos l 1 (by omega) (by rw [hE']; simp)
      have e1 := hpos l 2 (by omega) (by rw [hE']; simp)
      rw [show (((List.range l).map (osLvAddrs c)).map List.length).sum + 1 = 3 * l by omega, hE'] at e0
      rw [show (((List.range l).map (osLvAddrs c)).map List.length).sum + 2 = 3 * l + 1 by omega, hE'] at e1
      exact ⟨e0, e1⟩
  · have hE' := hE l (by omega)
    simp only [hl0, ↓reduceIte] at hE'
    have hb := osLvAddrs_before c hy hy0 hf l hl0 hl
    have e0 := hpos l 0 (by omega) (by rw [hE']; simp)
    rw [Nat.add_zero, show (((List.range l).map (osLvAddrs c)).map List.length).sum = 3 * l - 1 by omega, hE']
      at e0
    exact e0

/-! ## The frames passing them -/

theorem calls_osCurS (s : OsSt) : (osCurS s).1.filterMap Stmt.callS = [] := by
  unfold osCurS osMat; split <;> rfl

/-- A round's frame: `plain_round` on the sponge's pointer, the cursor and the claim. -/
theorem osRound_calls (c : OsCfg) (i : ℕ) (s : OsSt) :
    (osRound c i s).1.filterMap Stmt.callS =
      [(none, fn_idx% «plain_round», [.n (osPtr s).2.sp, .n (osCurS (osPtr s).2).2.1, .n s.claim],
        osRun (osCurS (osPtr s).2).2.2.k 4)] := by
  have hs : (osPtr s).1.filterMap Stmt.callS = [] := by unfold osPtr; split <;> rfl
  simp only [osRound, List.filterMap_append, hs, calls_osCurS, List.nil_append]
  rfl

/-- **A level's first round passes its pointer first.** -/
theorem osRndCalls_head (c : OsCfg) (l : ℕ) (hf : 1 ≤ (osLvA c l).folds) :
    ∃ x ∈ (osRndCallsA c l)[0]?, x.2.2.1.head? = some (osRndPtrAt c l (osStAt c l)) := by
  obtain ⟨n, hn⟩ : ∃ n, (osLvA c l).folds = n + 1 := ⟨(osLvA c l).folds - 1, by omega⟩
  have e : (osRndCallsA c l)[0]? = some ((osRound c (osLvA c l).foldsOff (osRates c l (osLvSt c l)).2).1.filterMap
      Stmt.callS).head! := by
    dsimp only [osRndCallsA]
    rw [hn, osRounds, List.filterMap_append, osRound_calls]
    rfl
  rw [osRound_calls] at e
  exact ⟨_, by rw [e]; rfl, rfl⟩

/-- **A non-final level's `squeeze_point_from` frame passes the root halves' output run first.** -/
theorem osPreA_spf (c : OsCfg) {l : ℕ} (hl : l ≠ c.yrLevel) :
    ∃ x ∈ (osPreA c l).filterMap Stmt.callS, x.2.1 = spfName (osLvA c l).logCols ∧
      x.2.2.1.head? = some (osT1At c l (osLvA c l) (osStAt c l)) := by
  set s1 := osRndSt c l (osLvA c l) (osStAt c l)
  set pd := osPad s1.pad (s1.k + 11)
  set o0 := osMatS c.plan (osOodz c) ((l + 1) * ligColsCap) { s1 with k := pd.2.2 + 17, pad := some pd.2.1 }
  refine ⟨(none, spfName (osLvA c l).logCols, [.n (pd.2.2 + 16), .n (pd.2.2 + 15), .n o0.2.1], [.n o0.2.2.k]),
    List.mem_filterMap.mpr ⟨.call (spfName (osLvA c l).logCols) [.n (pd.2.2 + 16), .n (pd.2.2 + 15), .n o0.2.1]
      [.n o0.2.2.k], ?_, rfl⟩, rfl, rfl⟩
  unfold osPreA
  simp only [hl, ↓reduceIte]
  refine List.mem_append_left _ (List.mem_append_right _ ?_)
  unfold osCommit
  exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
    (List.mem_append_right _ (List.mem_append_left _ (List.mem_singleton.mpr rfl))))))

/-! ## The frame addresses at the sponge's pointers -/

theorem map_getD_of_eq {L : List V} {σ : Val} {ys : List E} (h : L.map σ = ys) {i : ℕ} (hi : i < ys.length) :
    σ (L.getD i default) = ys.getD i 0 := by
  subst h
  rw [List.length_map] at hi
  rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map]

/-- **The body's frame addresses at the sponge's pointers**, from its named calls' and its helpers'
dispatches' values, every level folding. -/
theorem osAddrA_of {c : OsCfg} {Sp : OsSpD} {b : ℕ} {own : List (List E)} {cur tabs : E} {xs : List E}
    {z : ℕ} {σ : Val} (hy : c.yrLevel + 1 = c.levels.length) (hy0 : c.yrLevel ≠ 0)
    (hf : ∀ l < c.levels.length, 1 ≤ (osLvA c l).folds)
    (hnm : HonNames c) (hN : OsNamedA c b own cur xs Sp σ)
    (hH : OsHelperVals c b tabs own (osLvDA c Sp) z σ) : OsAddrA c Sp σ := by
  obtain ⟨hA, hR⟩ := osBodyA_addrs c hy hy0 hf
  simp only [OsAddrA]
  refine ⟨fun l hl ↦ ⟨?_, ?_⟩, fun l hl0 hl ↦ ?_⟩
  · rw [(hA l hl).1]
    obtain ⟨x, hx, hf', hh⟩ := osPreA_spf c (show l ≠ c.yrLevel by omega)
    have hk := (hnm.2.2.2.1 l hl).1
    rw [← hf'] at hk
    obtain ⟨z, p, ha, -⟩ := (hN.2.1 l (by omega) x hx).2 _ hk
    match e : x.2.2.1, hh, ha with
    | a :: as, hh, ha =>
      rw [List.head?_cons, Option.some.injEq] at hh
      rw [List.map_cons, List.cons.injEq] at ha
      rw [← hh]
      exact ha.1
  · rw [(hA l hl).2, map_getD_of_eq (hH l (by omega)).1 (by simp)]
    simp only [osLvDA, show l ≠ c.yrLevel by omega, ↓reduceIte, List.getD_cons_succ, List.getD_cons_zero]
  · rw [hR l hl0 hl]
    obtain ⟨x, hx, hh⟩ := osRndCalls_head c l (hf l (by omega))
    obtain ⟨p, cl, ha, -⟩ := hN.1 l (by omega) 0 (hf l (by omega)) x hx
    match e : x.2.2.1, hh, ha with
    | a :: as, hh, ha =>
      rw [List.head?_cons, Option.some.injEq] at hh
      rw [List.map_cons, List.cons.injEq] at ha
      rw [← hh, ha.1]
      rfl

end
end LeanVM.Guest.B1.Whir
