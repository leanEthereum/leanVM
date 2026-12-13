/-
  Guest.Functions.Whir.Facts

  A candidate's static facts as one decidable proposition, for the kernel to decide, and what
  they give.
-/

module

public import Guest.Functions.Whir.Levels
public import Guest.Functions.FiatShamir.Message
public import Guest.Functions.Eq.MeaningP
public import Guest.Functions.Merkle.Meaning
public import Guest.Functions.Whir.OqKey
public import Guest.Functions.Whir.TableKeys
public import Guest.Functions.Whir.DataSpec
import Guest.Functions.Whir.HelperAll

/-!
# A candidate's facts, decided

`CandOk m ri μ r cfg`: the configuration `Whir.ladder μ r = cfg` against size `m`'s rows at rate
`ri` (`osCfgR m ri`) level by level (`MidOk`, `FinOkF`: the arithmetic `MidFacts`, `FinFacts`,
`LvFin` and the finish need, the names of the level's callees in the function level's tables and the helpers'
(`lpTable`, `lqTable`, `lrTable`, `ffTable`), the `opening_queries` specialization's shape), decided by
the entries' numbers (`Whir/TableKeys`, `Whir/OqKey`). `candB m ri`
decides it at `μ = m + minOpenLog`, `r = ri + 1`; `Whir/Facts{m}.lean` decide it, one size a
module.
-/

namespace LeanVM.Guest.Functions.Whir

open LeanVM.Parameters Pcs.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.Functions
open LeanVM.Protocol LeanVM.Protocol.Verifier Pcs.Verifier

@[expose] public section

/-! ## A level's `opening_queries` shape -/

/-- The level's `opening_queries` entry and its shape, checked. -/
def QshOk (lvl : ℕ) (lv : OsLv) : Prop :=
  (oqEntry (osOqName lvl lv)).map (·.1) = some (osOqName lvl lv) ∧
    (oqShapeOf (osOqName lvl lv)).base = lvBase lvl ∧
    (oqShapeOf (osOqName lvl lv)).folds = lv.folds ∧
    (oqShapeOf (osOqName lvl lv)).pd = lv.depth - lv.capDepth ∧
    2 ≤ lv.capDepth ∧ lv.capDepth ≤ 8 ∧ lv.capDepth ≤ lv.depth

/-- `QshOk` by numbers: the entry and shape of the level's numbers (`Whir/OqKey`). -/
def QshOkK (k : List ℕ) (lvl : ℕ) (lv : OsLv) : Prop :=
  (oqEntryK k).isSome ∧
    (oqShapeK k).base = lvBase lvl ∧
    (oqShapeK k).folds = lv.folds ∧
    (oqShapeK k).pd = lv.depth - lv.capDepth ∧
    2 ≤ lv.capDepth ∧ lv.capDepth ≤ 8 ∧ lv.capDepth ≤ lv.depth

instance (k : List ℕ) (lvl : ℕ) (lv : OsLv) : Decidable (QshOkK k lvl lv) := by
  unfold QshOkK; infer_instance

instance (lvl : ℕ) (lv : OsLv) : Decidable (QshOk lvl lv) :=
  decidable_of_iff (QshOkK (osOqKey lvl lv) lvl lv) <| by
    unfold QshOk QshOkK
    rw [oqEntry_name_iff, oqShapeOf_osOqName]

theorem qshOk_sound {lvl : ℕ} {lv : OsLv} (h : QshOk lvl lv) :
    QShapeOk lvl lv (oqLoopOf (osOqName lvl lv)) (oqFirstOf (osOqName lvl lv))
      (oqShapeOf (osOqName lvl lv)) := by
  obtain ⟨he, h1, h2, h3, h5, h6, h7⟩ := h
  set name := osOqName lvl lv
  obtain ⟨e, hE, he1⟩ : ∃ e, oqEntry name = some e ∧ e.1 = name := by
    rcases hE : oqEntry name with _ | e
    · rw [hE] at he; simp at he
    · rw [hE] at he; simp at he; exact ⟨e, rfl, he⟩
  have heq : e = (name, oqLoopOf name, oqFirstOf name, oqShapeOf name) := by
    obtain ⟨a, b, f, s⟩ := e
    simp only at he1
    simp [oqLoopOf, oqFirstOf, oqShapeOf, hE, he1]
  have hmem : e ∈ openingQueriesLoops := List.mem_of_find?_eq_some hE
  rw [heq] at hE hmem
  exact ⟨hmem, hE, h1, h2, h3, h5, h6, h7⟩

/-! ## A level's helpers -/

/-- `level_positions`' specialization at the row, in `lpTable`, and its decoder in the `Functions/Bits/` family's. -/
def LpOk (lv : OsLv) : Prop :=
  (osPositionsName lv, lpLoopOf (osPositionsName lv), lv.depth, lv.capDepth) ∈ lpTable ∧
    (dqwName lv.depth lv.capDepth, lv.depth, lv.capDepth) ∈ queryWindowsShapes

instance (lv : OsLv) : Decidable (LpOk lv) :=
  decidable_of_iff ((lpLoopK lv, lv.depth, lv.capDepth) ∈ lpTable.map (·.2) ∧
      (dqwName lv.depth lv.capDepth, lv.depth, lv.capDepth) ∈ queryWindowsShapes) <| by
    unfold LpOk
    rw [lp_mem, lpLoopOf_eq]

/-- `level_queries`' specialization at level `lvl`'s row, in `lqTable`. -/
def LqOk (c : OsCfg) (lvl : ℕ) (lv : OsLv) : Prop :=
  (osQueriesName c lvl lv, lv.queries, lvBase lvl, lv.folds, lv.leafCells, lv.depth, lv.capDepth,
    (if lvl = c.yrLevel then lv.logCols else 0), (if lvl = c.yrLevel then c.yrLen + lv.folds else 0),
    (if lvl = c.yrLevel then c.yrLog + 1 else 0), (if lvl = c.yrLevel then 1 else 0)) ∈ lqTable

instance (c : OsCfg) (lvl : ℕ) (lv : OsLv) : Decidable (LqOk c lvl lv) :=
  decidable_of_iff _ (lq_mem c lvl lv).symm

/-- `level_residual`'s specialization at the row, in `lrTable`, its query count in range. -/
def LrOk (lv : OsLv) : Prop :=
  (osResidualName lv, lv.logCols, lv.folds, lv.highBits, (lrLoopsOf (osResidualName lv)).1,
    (lrLoopsOf (osResidualName lv)).2) ∈ lrTable ∧ resBatch ≤ lv.queries ∧ lv.queries < ordG

instance (lv : OsLv) : Decidable (LrOk lv) :=
  decidable_of_iff ((lv.logCols, lv.folds, lv.highBits, (lrLoopsK lv).1, (lrLoopsK lv).2) ∈
      lrTable.map (·.2) ∧ resBatch ≤ lv.queries ∧ lv.queries < ordG) <| by
    unfold LrOk
    rw [lr_mem, lrLoopsOf_eq]

/-- The final level's `final_folds` specialization, in `ffTable`. -/
def FfOk (c : OsCfg) (lv : OsLv) : Prop :=
  (lv.logCols, c.yrLen + lv.folds, c.yrLog + 1,
    ffLoopK lv.logCols (c.yrLen + lv.folds) (c.yrLog + 1)) ∈ ffTable.map (·.2)

instance (c : OsCfg) (lv : OsLv) : Decidable (FfOk c lv) := by
  unfold FfOk; infer_instance

/-- `level_repeats`' loop. -/
def lrpLoop : FnId := (lrpTable.headD (0, 0)).2

theorem lrp_fn : FnIs levelRepeatsName (osParams 3) (lrpBody lrpLoop) ∧
    FnIs lrpLoop (osParams 4) (lrpLoopBody lrpLoop) :=
  lrpTable_ok (levelRepeatsName, lrpLoop) (by decide)

theorem lpOk_fn {lv : OsLv} (h : LpOk lv) :
    FnIs (osPositionsName lv) (osParams 5)
        (lpBody lv.depth lv.capDepth (lpLoopOf (osPositionsName lv))) ∧
      FnIs (lpLoopOf (osPositionsName lv)) (osParams 5)
        (lpLoopBody lv.depth lv.capDepth (lpLoopOf (osPositionsName lv))) := by
  have := lpTable_ok _ h.1
  exact this

theorem lqOk_fn {c : OsCfg} {lvl : ℕ} {lv : OsLv} (h : LqOk c lvl lv) :
    FnIs (osQueriesName c lvl lv) (osParams 6) (osLqBody c lvl lv) := by
  have := lqTable_ok _ h
  exact this

theorem lrOk_fn {lv : OsLv} (h : LrOk lv) :
    FnIs (osResidualName lv) (osParams 6)
        (lrBody (lrLoopsOf (osResidualName lv)).1 (lrLoopsOf (osResidualName lv)).2) ∧
      FnIs (lrLoopsOf (osResidualName lv)).1 (osParams 7)
        (lrLoop1Body lv.logCols lv.folds lv.highBits (lrLoopsOf (osResidualName lv)).1) ∧
      FnIs (lrLoopsOf (osResidualName lv)).2 (osParams 7)
        (lrLoop2Body lv.logCols lv.folds lv.highBits (lrLoopsOf (osResidualName lv)).2) := by
  have := lrTable_ok _ h.1
  exact this

/-! ## A level's facts -/

/-- A non-final level's facts, checked. -/
def MidOk (c : OsCfg) (logN lvl : ℕ) (lv : OsLv) (level next : Whir.Level) (lv' : OsLv) : Prop :=
  lvl ≠ c.yrLevel ∧ level.fold = lv.folds ∧ logN - (lv.foldsOff + lv.folds) = lv.logCols ∧
  2 ≤ lv.logCols ∧ lv.depth = lv.logCols + level.logInvRate ∧ level.queries = lv.queries ∧
  0 < lv.queries ∧ lv.queries < u128Bound ∧ 1 ≤ 128 / lv.depth ∧
  lv.squeezes = sqCount (128 / lv.depth) lv.queries ∧
  digitsVal (osPowDigits (128 / lv.depth)) 1 = 128 / lv.depth ∧
  digitsVal (osPowDigits lv.queries) 1 = lv.queries ∧ lv.posOff < u128Bound ∧ 1 ≤ lv.squeezes ∧
  lv.squeezes < ordG ∧ lv.squeezes * 5 < u128Bound ∧ 2 * (lv.foldsOff + lv.folds) < u128Bound ∧
  5 * lv.folds + 2 < u128Bound ∧ (lvl + 1) * ligColsCap < u128Bound ∧ lvl * hsStride < u128Bound ∧
  (levelHeight lv.logCols next, 2 * 2 ^ next.fold) = (lv'.depth, lvWidth (lvl + 1) lv') ∧
  lv'.foldsOff = lv.foldsOff + lv.folds ∧ QshOk lvl lv ∧
  (lv.queries ≤ 2 ^ 11 ∧ lv.queries / (1 + lvBase lvl) < 128) ∧ lv.depth ≤ 64 ∧
  -- the callees' names
  (2 + lv.folds, 1) ∈ omDeployed ∧ lv.logCols ∈ spfDeployed ∧
  LpOk lv ∧ LqOk c lvl lv ∧
  (merkleCapName lv.capDepth, lv.capDepth) ∈ merkleCapNames ∧ LrOk lv ∧
  -- the finish's
  lv.prefixLen + c.yrLog = lv.logCols ∧ lv.resFoldOff = lv.foldsOff + lv.folds ∧
  lv.foldsOff + lv.folds ≤ c.nFolds ∧ c.nFolds - (lv.foldsOff + lv.folds) + c.yrLog = lv.logCols ∧
  lv.logCols < 64 ∧ 1 ≤ lv.folds ∧ lv.highBits ≤ 3 ∧ lv.highBits ≤ lv.logCols + 1 ∧
  lv.folds ≤ 2 ^ lv.highBits ∧ lv.vanish = lv.logCols * (lv.logCols + 1) / 2

instance (c : OsCfg) (logN lvl : ℕ) (lv : OsLv) (level next : Whir.Level) (lv' : OsLv) :
    Decidable (MidOk c logN lvl lv level next lv') := by
  unfold MidOk; infer_instance

/-- The final level's facts, checked. -/
def FinOkF (c : OsCfg) (logN lvl : ℕ) (lv : OsLv) (level : Whir.Level) : Prop :=
  lvl = c.yrLevel ∧ level.fold = lv.folds ∧ logN - (lv.foldsOff + lv.folds) = c.yrLog ∧
  2 ^ c.yrLog = c.yrLen ∧ lv.depth = c.yrLog + level.logInvRate ∧ level.queries = lv.queries ∧
  0 < lv.queries ∧ lv.queries < u128Bound ∧ 1 ≤ 128 / lv.depth ∧
  lv.squeezes = sqCount (128 / lv.depth) lv.queries ∧
  digitsVal (osPowDigits (128 / lv.depth)) 1 = 128 / lv.depth ∧ lv.posOff < u128Bound ∧
  1 ≤ lv.squeezes ∧ lv.squeezes < ordG ∧ lv.squeezes * 5 < u128Bound ∧
  2 * (lv.foldsOff + lv.folds) < u128Bound ∧ 5 * lv.folds + 2 < u128Bound ∧ lvl * hsStride < u128Bound ∧
  digitsVal (osPowDigits lv.queries) 1 = lv.queries ∧
  QshOk lvl lv ∧
  (lv.queries ≤ 2 ^ 11 ∧ lv.queries / (1 + lvBase lvl) < 128) ∧ lv.depth ≤ 64 ∧ lv.vanish = c.yrLog * (c.yrLog + 1) / 2 ∧
  FfOk c lv ∧ 1 ≤ c.yrLen + lv.folds ∧
  c.yrLog < 64 ∧ c.yrLen + lv.folds ≤ 2 ^ (c.yrLog + 1) ∧ lv.logCols = c.yrLog ∧
  -- the callees' names
  (c.yrLen + lv.folds, 1) ∈ omDeployed ∧
  LpOk lv ∧ LqOk c lvl lv ∧
  (merkleCapName lv.capDepth, lv.capDepth) ∈ merkleCapNames

instance (c : OsCfg) (logN lvl : ℕ) (lv : OsLv) (level : Whir.Level) :
    Decidable (FinOkF c logN lvl lv level) := by
  unfold FinOkF; infer_instance

/-- Every level's facts, from level `lvl`. -/
def levelsB (c : OsCfg) (logN : ℕ) : ℕ → List OsLv → List Whir.Level → Bool
  | lvl, [lv], [level] => decide (FinOkF c logN lvl lv level)
  | lvl, lv :: lv' :: lvs, level :: next :: cfg =>
      decide (MidOk c logN lvl lv level next lv') && levelsB c logN (lvl + 1) (lv' :: lvs) (next :: cfg)
  | _, _, _ => false

/-- **A size's facts at a rate.** -/
def CandOk (m ri μ r : ℕ) (cfg : List Whir.Level) : Prop :=
  let c := osCfgR m ri
  c.nFolds + c.yrLog = μ ∧
    stackShape μ r = ((c.levels.headD default).depth, lvWidth 0 (c.levels.headD default)) ∧
    (c.levels.headD default).foldsOff = 0 ∧
    (cfg.head?.map (·.fold)).getD 0 = (c.levels.headD default).folds ∧
    2 ≤ c.levels.length ∧ c.yrLevel = c.levels.length - 1 ∧ 1 ≤ c.yrLog ∧ 2 ^ c.yrLog = c.yrLen ∧
    lvsFolds c.levels = c.nFolds ∧ (c.levels.headD default).folds ≤ c.nFolds ∧
    c.nFolds + c.yrLog ≤ pointCap ∧
    (foldFinalMsgName c.yrLog, c.yrLog) ∈ foldFinalMsgNames ∧
    c.levels.length ≤ 64 ∧ levelsB c μ 0 c.levels cfg = true ∧
    lvWidth 0 (c.levels.headD default) = lanes0 ∧ c.laneLog = μ - Whir.initialFold

instance (m ri μ r : ℕ) (cfg : List Whir.Level) : Decidable (CandOk m ri μ r cfg) := by
  unfold CandOk; infer_instance

/-- Size `m`'s facts at rate `ri`, checked: at `μ = m + minOpenLog`, `r = ri + 1`. -/
def candB (m ri : ℕ) : Bool :=
  match Whir.ladder (m + minOpenLog) (ri + 1) with
  | none => false
  | some cfg => decide (CandOk m ri (m + minOpenLog) (ri + 1) cfg)

theorem candB_sound {m ri : ℕ} (h : candB m ri = true) :
    ∃ cfg, Whir.ladder (m + minOpenLog) (ri + 1) = some cfg ∧
      CandOk m ri (m + minOpenLog) (ri + 1) cfg := by
  unfold candB at h
  split at h
  · exact absurd h (by simp)
  · rename_i cfg hdc
    exact ⟨cfg, hdc, of_decide_eq_true h⟩

end
end LeanVM.Guest.Functions.Whir
