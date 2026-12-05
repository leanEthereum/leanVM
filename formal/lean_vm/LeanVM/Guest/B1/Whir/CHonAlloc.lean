/-
  LeanVM.Guest.B1.Whir.CHonAlloc

  Where open_stacked's body allocates, block by block, and the buffers' pointers and sizes in
  order.
-/

module

public import LeanVM.Guest.B1.Whir.CFinEval
public import LeanVM.Guest.B1.Whir.CHead
public import LeanVM.Guest.B1.Place.OsProtoSpec
public import LeanVM.Guest.B1.Place.OsBos

/-!
# The body's allocations

`bufsAt c b j m`: buffers `j ..< j + m`, their pointers from `b` and their sizes; `bufsAt_add`
joins them, `bufsAt_out`: all of them are `OsOutA`'s allocations.

`osStFrom`, `osStAt`, `osLvsEnd`: the states entering the levels and after them.

`BodyStatic c`: the head's, each level's
(`lvAllocsV`: a non-final level's `sent`, the final level's normalized lane) and the closing
rounds' allocation statements, and the sizes of the buffers they allocate. `osLevels_split`: the
levels' statements are each level's at its state `osStAt`. `BodyAllocs c`, `BodySizes c`: its
statements and its sizes (`bodyStatic_of`); `bodyAllocs_all`: the statements at every
configuration, every block but the heap buffers' allocating nothing.
-/

namespace LeanVM.Guest.B1.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Guest.Value LeanVM.Guest.Memory

@[expose] public section

/-! ## The levels' states -/

/-- The state entering level `j` of `lvs` from level `lvl` at `s`. -/
def osStFrom (c : OsCfg) (lvl : ℕ) (lvs : List OsLv) (s : OsSt) (j : ℕ) : OsSt :=
  (osLevels c lvl (lvs.take j) s).2

/-- The state entering level `l` of the body. -/
def osStAt (c : OsCfg) (l : ℕ) : OsSt := osStFrom c 0 c.levels (osHead c).2 l

/-- The state after the levels. -/
def osLvsEnd (c : OsCfg) : OsSt := (osLevels c 0 c.levels (osHead c).2).2

/-! ## Buffers in order -/

/-- Buffers `j ..< j + m`: their pointers from `b` and sizes. -/
def bufsAt (c : OsCfg) (b j m : ℕ) : List (E × ℕ) :=
  (List.range m).map fun i ↦ (osPtrA c b (j + i), (osSizesL c).getD (j + i) 0)

theorem bufsAt_add (c : OsCfg) (b j m m' : ℕ) :
    bufsAt c b j m ++ bufsAt c b (j + m) m' = bufsAt c b j (m + m') := by
  simp only [bufsAt, List.range_add, List.map_append, List.map_map]
  congr 1
  refine List.map_congr_left fun i _ ↦ ?_
  simp [Nat.add_assoc]

theorem bufsAt_one (c : OsCfg) (b j : ℕ) :
    bufsAt c b j 1 = [(osPtrA c b j, (osSizesL c).getD j 0)] := by
  simp [bufsAt]

/-- **All the buffers are `OsOutA`'s allocations.** -/
theorem bufsAt_out (c : OsCfg) (b : ℕ) :
    (bufsAt c b 0 (osSizesL c).length).map Prod.snd = osSizesL c ∧
      (bufsAt c b 0 (osSizesL c).length).map Prod.fst =
        (bases b (osSizesL c)).map (fun e ↦ ofK (addressOfIndex e)) := by
  refine ⟨?_, ?_⟩
  · refine List.ext_getElem (by simp [bufsAt]) fun i h1 h2 ↦ ?_
    simp [bufsAt, List.getElem?_eq_getElem h2]
  · refine List.ext_getElem (by simp [bufsAt, length_bases]) fun i h1 h2 ↦ ?_
    simp only [bufsAt, List.length_map, List.length_range] at h1
    simp [bufsAt, osPtrA, List.getElem?_eq_getElem (show i < (bases b (osSizesL c)).length by
      rw [length_bases]; exact h1)]

/-! ## The levels' statements -/

theorem osStFrom_succ (c : OsCfg) (lvl : ℕ) (lv : OsLv) (rest : List OsLv) (s : OsSt) (i : ℕ) :
    osStFrom c lvl (lv :: rest) s (i + 1) = osStFrom c (lvl + 1) rest (osLevel c lvl lv s).2 i := rfl

theorem osStFrom_zero (c : OsCfg) (lvl : ℕ) (lvs : List OsLv) (s : OsSt) :
    osStFrom c lvl lvs s 0 = s := by
  cases lvs <;> rfl

/-- **The levels' statements are each level's at its state.** -/
theorem osLevels_split (c : OsCfg) : ∀ (lvl : ℕ) (lvs : List OsLv) (s : OsSt),
    (osLevels c lvl lvs s).1 = ((List.range lvs.length).map fun i ↦
      (osLevel c (lvl + i) (lvs.getD i default) (osStFrom c lvl lvs s i)).1).flatten
  | _, [], _ => rfl
  | lvl, lv :: rest, s => by
    have ih := osLevels_split c (lvl + 1) rest (osLevel c lvl lv s).2
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, List.flatten_cons]
    show (osLevel c lvl lv s).1 ++ (osLevels c (lvl + 1) rest (osLevel c lvl lv s).2).1 = _
    rw [ih, Nat.add_zero, List.getD_cons_zero, osStFrom_zero]
    congr 2
    refine List.map_congr_left fun i _ ↦ ?_
    simp only [Function.comp_apply, List.getD_cons_succ, osStFrom_succ, show lvl + (i + 1) = lvl + 1 + i by ring]

/-! ## The allocation statements -/

/-- Level `l`'s allocations at its state: a non-final level's `sent` (after its rounds), the final
level's normalized lane (after its positions). -/
def lvAllocsV (c : OsCfg) (l : ℕ) : List (V × (ℕ ⊕ V)) :=
  let lv := c.levels.getD l default
  let s1 := (osRounds c true lv.foldsOff lv.folds (osRates c l (osStAt c l)).2).2
  if l = c.yrLevel then
    let s4 := (osPositions c l (osQGrind (osFinalMsg c lv s1).2).2).2
    [(.n (s4.k + 1), .inr (.n s4.k))]
  else [(.n (s1.k + 1), .inr (.n s1.k))]

/-- The head's allocations: nine buffers sized by the value before each, `pos_totals`, the queries'
cells sized by the rate's total and `qFold`. -/
def headAllocsV (c : OsCfg) : List (V × (ℕ ⊕ V)) :=
  (List.range 9).map (fun i ↦ (V.n (osB c + 12 + 2 * i), Sum.inr (V.n (osB c + 11 + 2 * i)))) ++
    [(V.n (osPosTab c), Sum.inl ligNRates), (.n (osQpos c), .inr (.n (osB c + 33 + ligNRates)))]

/-- **The body's allocation statements and sizes at a configuration.** -/
def BodyStatic (c : OsCfg) : Prop :=
  let n := c.levels.length
  let y := c.yrLevel
  let sz := osSizesL c
  (osHead c).1.filterMap Stmt.allocSz = headAllocsV c ∧
  (∀ l < n, (osLevel c l (c.levels.getD l default) (osStAt c l)).1.filterMap Stmt.allocSz = lvAllocsV c l) ∧
  (osTail c (osLvsEnd c)).1.filterMap Stmt.allocSz =
    [(.n ((osLvsEnd c).k + 1), .inr (.n (osLvsEnd c).k))] ∧
  sz.length = 19 + y ∧ y + 1 = n ∧
  (∀ j < 11, sz.getD j 0 = (headSizes c (osPosTotal c)).getD j 0) ∧
  (∀ l < y, sz.getD (11 + l) 0 = 2 + (c.levels.getD l default).folds) ∧
  sz.getD (11 + y) 0 = c.yrLen + (c.levels.getD y default).folds ∧
  sz.getD (12 + y) 0 = yrLogCap ∧ sz.getD (13 + y) 0 = pointCap ∧
  sz.getD (14 + y) 0 = pointCap ∧ sz.getD (15 + y) 0 = n * ligColsCap ∧
  sz.getD (16 + y) 0 = n ∧ sz.getD (17 + y) 0 = n ∧ sz.getD (18 + y) 0 = 2 * n ∧
  (∀ j < sz.length, sz.getD j 0 < 2 ^ 64 - 1)

/-- The final queries' first word, the echo round's last argument: below the next free value
after the levels, and `level_positions`' first argument at the final level. -/
def EndWord (c : OsCfg) : Prop :=
  (osLvsEnd c).word0 < (osLvsEnd c).k ∧
    (osLpCallOf c c.yrLevel).1.head? = some (.n (osLvsEnd c).word0)

instance (c : OsCfg) : Decidable (EndWord c) := by
  unfold EndWord; infer_instance

/-- `BodyStatic`'s allocation statements: at every configuration, by the templates
(`bodyAllocs_all`). -/
def BodyAllocs (c : OsCfg) : Prop :=
  (osHead c).1.filterMap Stmt.allocSz = headAllocsV c ∧
  (∀ l < c.levels.length,
    (osLevel c l (c.levels.getD l default) (osStAt c l)).1.filterMap Stmt.allocSz = lvAllocsV c l) ∧
  (osTail c (osLvsEnd c)).1.filterMap Stmt.allocSz =
    [(.n ((osLvsEnd c).k + 1), .inr (.n (osLvsEnd c).k))]

/-- `BodyStatic`'s sizes, decided at every rate (`Whir/CHonAlloc1`). -/
def BodySizes (c : OsCfg) : Prop :=
  let n := c.levels.length
  let y := c.yrLevel
  let sz := osSizesL c
  sz.length = 19 + y ∧ y + 1 = n ∧
  (∀ j < 11, sz.getD j 0 = (headSizes c (osPosTotal c)).getD j 0) ∧
  (∀ l < y, sz.getD (11 + l) 0 = 2 + (c.levels.getD l default).folds) ∧
  sz.getD (11 + y) 0 = c.yrLen + (c.levels.getD y default).folds ∧
  sz.getD (12 + y) 0 = yrLogCap ∧ sz.getD (13 + y) 0 = pointCap ∧
  sz.getD (14 + y) 0 = pointCap ∧ sz.getD (15 + y) 0 = n * ligColsCap ∧
  sz.getD (16 + y) 0 = n ∧ sz.getD (17 + y) 0 = n ∧ sz.getD (18 + y) 0 = 2 * n ∧
  (∀ j < sz.length, sz.getD j 0 < 2 ^ 64 - 1)

instance (c : OsCfg) : Decidable (BodySizes c) := by
  unfold BodySizes; dsimp only; infer_instance

theorem bodyStatic_of {c : OsCfg} (ha : BodyAllocs c) (hs : BodySizes c) : BodyStatic c :=
  ⟨ha.1, ha.2.1, ha.2.2, hs⟩

/-! ## The levels' allocations, by the templates -/

theorem allocSz_rename_none (r : V → V) {s : Stmt} (h : Stmt.allocSz s = none) :
    Stmt.allocSz (s.rename r) = none := by
  cases s with
  | atom a =>
    cases a with
    | hint hh => cases hh <;> first | rfl | exact absurd h (by simp [Stmt.allocSz])
    | _ => rfl
  | _ => rfl

theorem allocs_renameList (r : V → V) : ∀ {l : List Stmt}, l.filterMap Stmt.allocSz = [] →
    (Stmt.renameList r l).filterMap Stmt.allocSz = []
  | [], _ => rfl
  | s :: l, h => by
    rw [List.filterMap_cons] at h
    split at h
    · rw [Stmt.renameList, List.filterMap_cons, allocSz_rename_none r ‹_›]
      exact allocs_renameList r h
    · exact absurd h (by simp)

/-- A block of statements none of which allocates. -/
theorem allocs_map {α : Type} (l : List α) (g : α → Stmt) (h : ∀ a, Stmt.allocSz (g a) = none) :
    (l.map g).filterMap Stmt.allocSz = [] :=
  List.filterMap_eq_nil_iff.mpr fun a ha ↦ by
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha
    exact h x

theorem allocs_gcPre (b : ℕ) : (gcPre b).filterMap Stmt.allocSz = [] := by
  rw [gcPre, List.filterMap_append, List.filterMap_append, List.filterMap_flatten, List.map_map,
    List.flatten_eq_nil_iff.mpr fun l hl ↦ by obtain ⟨i, -, rfl⟩ := List.mem_map.mp hl; rfl]
  rfl

theorem allocs_gcInlineT (b o : ℕ) (w tabs : V) : (gcInlineT b o w tabs).filterMap Stmt.allocSz = [] :=
  allocs_renameList _ (allocs_gcPre b)

theorem allocs_osMat (b o k : ℕ) : (osMat b o k).1.filterMap Stmt.allocSz = [] := by
  unfold osMat; split <;> rfl

theorem allocs_osMatP (plan : List (ℕ × ℕ × ℕ)) (mats : List OsMat) (base off k : ℕ) :
    (osMatP plan mats base off k).1.filterMap Stmt.allocSz = [] := by
  unfold osMatP; split <;> rfl

theorem allocs_osPad (pad : Option ℕ) (k : ℕ) : (osPad pad k).1.filterMap Stmt.allocSz = [] := by
  cases pad <;> rfl

theorem allocs_osHsCoefs (src dst : ℕ) (sc : ℕ → ℕ) (si di : ℕ) : ∀ n i k,
    (osHsCoefs src dst sc si di n i k).1.filterMap Stmt.allocSz = []
  | 0, _, _ => rfl
  | n + 1, i, k => by
    simp only [osHsCoefs, List.filterMap_append, allocs_osHsCoefs src dst sc si di n, List.append_nil]
    unfold osHsCoef; split <;> rfl

theorem allocs_round (c : OsCfg) (cp last : Bool) (i : ℕ) (s : OsSt) :
    (osRound c cp last i s).1.filterMap Stmt.allocSz = [] := by
  simp only [osRound, osRoundCore, List.filterMap_append, allocs_gcInlineT]
  cases cp <;> cases last <;> rfl

theorem allocs_rounds (c : OsCfg) (cp : Bool) :
    ∀ i n s, (osRounds c cp i n s).1.filterMap Stmt.allocSz = []
  | _, 0, _ => rfl
  | i, n + 1, s => by
    simp only [osRounds, List.filterMap_append, allocs_round, allocs_rounds c false (i + 1) n, List.append_nil]

theorem allocs_rates (c : OsCfg) (lvl : ℕ) (s : OsSt) : (osRates c lvl s).1.filterMap Stmt.allocSz = [] :=
  rfl

theorem allocs_finalMsg (c : OsCfg) (lv : OsLv) (s : OsSt) :
    (osFinalMsg c lv s).1.filterMap Stmt.allocSz = [] := by
  simp only [osFinalMsg, osCurS, List.filterMap_append, allocs_osMat]
  rfl

theorem allocs_commit (c : OsCfg) (lvl : ℕ) (lv : OsLv) (s : OsSt) :
    (osCommit c lvl lv s).1.filterMap Stmt.allocSz = [(.n (s.k + 1), .inr (.n s.k))] := by
  simp only [osCommit, osCurS, osMatS, List.filterMap_append, allocs_osMat, allocs_osMatP, allocs_osPad,
    allocs_gcInlineT]
  rfl

theorem allocs_qgrind (s : OsSt) : (osQGrind s).1.filterMap Stmt.allocSz = [] := allocs_gcInlineT ..

theorem allocs_positions (c : OsCfg) (lvl : ℕ) (s : OsSt) :
    (osPositions c lvl s).1.filterMap Stmt.allocSz = [] := rfl

theorem allocs_lam (s : OsSt) : (osLam s).1.filterMap Stmt.allocSz = [] := by
  simp only [osLam, List.filterMap_append, allocs_osPad,
    allocs_map s.fs.zipIdx (fun x ↦ osCp (s.k + x.2) x.1) fun _ ↦ rfl]
  rfl

theorem allocs_hsMid (c : OsCfg) (lvl : ℕ) (lv : OsLv) (s : OsSt) :
    (osHsMid c lvl lv s).1.filterMap Stmt.allocSz = [] :=
  allocs_osHsCoefs ..

theorem allocs_hsFinal (c : OsCfg) (lv : OsLv) (s : OsSt) :
    (osHsFinal c lv s).1.filterMap Stmt.allocSz = [(.n (s.k + 1), .inr (.n s.k))] := by
  simp only [osHsFinal, List.filterMap_append, allocs_osHsCoefs, List.append_nil]
  rfl

theorem allocs_queries (c : OsCfg) (lvl : ℕ) (lv : OsLv) (s : OsSt) :
    (osQueries c lvl lv s).1.filterMap Stmt.allocSz = [] := by
  by_cases h : lvl = c.yrLevel <;>
    simp only [osQueries, h, ↓reduceIte, osMatS, List.filterMap_append, allocs_osMatP] <;> rfl

theorem allocs_glue (c : OsCfg) (lvl : ℕ) (s : OsSt) : (osGlue c lvl s).1.filterMap Stmt.allocSz = [] := rfl

/-- **A level's allocations**: a non-final level's `sent`, the final level's normalized lane. -/
theorem osLevel_allocs (c : OsCfg) (l : ℕ) :
    (osLevel c l (c.levels.getD l default) (osStAt c l)).1.filterMap Stmt.allocSz = lvAllocsV c l := by
  unfold osLevel lvAllocsV
  by_cases h : l = c.yrLevel
  · simp only [h, ↓reduceIte, List.filterMap_append, allocs_rates, allocs_rounds, allocs_finalMsg, allocs_qgrind,
      allocs_positions, allocs_hsFinal, allocs_queries, List.nil_append, List.append_nil]
  · simp only [h, ↓reduceIte, List.filterMap_append, allocs_rates, allocs_rounds, allocs_commit, allocs_qgrind,
      allocs_positions, allocs_lam, allocs_hsMid, allocs_queries, allocs_glue, List.nil_append, List.append_nil]

theorem allocs_tailRound (tch j : ℕ) (s : OsSt) : (osTailRound tch j s).1.filterMap Stmt.allocSz = [] := by
  simp only [osTailRound, osCurS, List.filterMap_append, allocs_osMat]
  by_cases hj : j = 0 <;> simp [hj, Stmt.allocSz, osLd]

theorem allocs_tailRounds (tch : ℕ) : ∀ j n s, (osTailRounds tch j n s).1.filterMap Stmt.allocSz = []
  | _, 0, _ => rfl
  | j, n + 1, s => by
    simp only [osTailRounds, List.filterMap_append, allocs_tailRound, allocs_tailRounds tch (j + 1) n, List.append_nil]

/-- **The head's allocations.** -/
theorem allocs_osHeap (e k : ℕ) : (osHeap e k).filterMap Stmt.allocSz = [(.n (k + 1), .inr (.n k))] := rfl

theorem allocs_lanes (c : OsCfg) : (osLanes c).filterMap Stmt.allocSz = [] := by
  refine List.filterMap_eq_nil_iff.mpr fun a ha ↦ ?_
  simp only [osLanes, List.mem_append, List.mem_cons, List.mem_map, List.mem_range,
    List.not_mem_nil, or_false] at ha
  rcases ha with ((rfl | rfl | rfl) | ⟨i, -, rfl⟩) | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem osHead_allocs (c : OsCfg) : (osHead c).1.filterMap Stmt.allocSz = headAllocsV c := by
  simp only [osHead, List.filterMap_append, allocs_osPad, allocs_osHeap, allocs_lanes, List.filterMap_flatten,
    List.map_map, List.append_nil, List.nil_append]
  rw [List.flatten_eq_nil_iff.mpr fun l hl ↦ by obtain ⟨i, -, rfl⟩ := List.mem_map.mp hl; rfl]
  rfl

/-- **The closing rounds' allocation**: `tail_challenges`. -/
theorem osTail_allocs (c : OsCfg) (s : OsSt) :
    (osTail c s).1.filterMap Stmt.allocSz = [(.n (s.k + 1), .inr (.n s.k))] := by
  simp only [osTail, List.filterMap_append, allocs_tailRounds, List.filterMap_flatten, List.map_map]
  rw [List.flatten_eq_nil_iff.mpr fun l hl ↦ by obtain ⟨i, -, rfl⟩ := List.mem_map.mp hl; rfl,
    List.append_nil]
  rfl

/-- **The body's allocation statements**, at every configuration. -/
theorem bodyAllocs_all (c : OsCfg) : BodyAllocs c :=
  ⟨osHead_allocs c, fun l _ ↦ osLevel_allocs c l, osTail_allocs c _⟩

end
end LeanVM.Guest.B1.Whir
