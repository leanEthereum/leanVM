/-
  LeanVM.Guest.B1.Place.ArmDataDefs

  The facts of `open_stacked`'s placed lift the kernel decides at every arm and rate, stated.
-/

module

public import LeanVM.Guest.B1.Place.ArmCalls
public import LeanVM.Guest.B1.Place.OsPlace
public import LeanVM.Guest.B1.Place.OsMean
public import LeanVM.Guest.B1.Whir.HelperTables
public import LeanVM.Guest.B1.Whir.OqKey
import LeanVM.Guest.B1.Whir.TableKeys
import LeanVM.Guest.StmtsAppend
public import LeanVM.Guest.B1.Whir.RateFree
import VCVio.EvalDist.ProbabilityNotation

/-!
# The arms' decided facts

`BodyOk c`: every call statement of the body names a callee of `osKindOf`, every dispatch is on
the rate's selector over four names, and the body takes no frame address. `LvFacts c l`: level
`l`'s helpers are entries of their tables (`level_positions` with its loop `lpLoopA c l`), its
queries' cells sit at its offset (`posOff`) and hold its queries, its `opening_queries` shape matches its row, and its words fit
their buffers. `armBody_ok`, `armLv_ok`: both at every arm `m < 11` and rate `ri < 4`, by the
kernel, the body once per arm (`bodyOkB` on the function's body; `bodyOk_rate`: it is the same at every rate), in modules of their
own (`ArmDataBody{k}`, `ArmDataLv{k}`, joined in `ArmKids`).
-/

namespace LeanVM.Guest.B1.Arm

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Guest.B1 LeanVM.Guest.B1.Whir

@[expose] public section

/-- A statement the lift places: a call of a named callee, or a dispatch on the rate's selector
over four names. -/
def bodyOkS : Stmt → Bool
  | .call f _ _ => (osKindOf f).isSome
  | .callIf _ f _ => (osKindOf f).isSome
  | .dispatch x fs _ _ => decide (x = .n osRate) && fs.length == 4
  | .match_ x arms => decide (x = .n osRate) && arms.length == 4 && arms.all fun a ↦ a.all Stmt.quietS
  | _ => true

theorem bodyOkS_dispatch {x : V} {fs : List FnId} {a r : List V}
    (h : bodyOkS (.dispatch x fs a r) = true) : x = .n osRate ∧ fs.length = 4 := by
  simpa [bodyOkS] using h

theorem bodyOkS_match {x : V} {arms : List (List Stmt)} (h : bodyOkS (.match_ x arms) = true) :
    x = .n osRate ∧ arms.length = 4 ∧ (arms.all fun a ↦ a.all Stmt.quietS) = true := by
  simp only [bodyOkS, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem bodyOkS_call {s : Stmt} (h : bodyOkS s = true) {x : Option V × FnId × List V × List V}
    (hx : Main.Stmt.callS s = some x) : (osKindOf x.2.1).isSome = true := by
  cases s with
  | call f a r =>
    simp only [Main.Stmt.callS, Option.some.injEq] at hx
    subst hx
    exact h
  | callIf cv f a =>
    simp only [Main.Stmt.callS, Option.some.injEq] at hx
    subst hx
    exact h
  | _ => simp [Main.Stmt.callS] at hx

/-- A call the lift places apart: into a specialization of `level_residual` or `level_residual_slow` (the
finish's, named by `lrTable` and `lrsTable`), or of `assert_small_g_power` (the head's). -/
def isLrCall : Stmt → Bool
  | .call f _ _ => lrTable.any (·.1 == f) || lrsTable.any (·.1 == f) || f == fn_idx% «assert_small_g_power»
  | _ => false

/-- The body between the head and the finish: the levels, the closing rounds. -/
def osBodyPre (c : OsCfg) : List Stmt :=
  (osLevels c 0 c.levels (osHead c).2).1 ⧺ osTlA c

/-- A block's `frameAddr`s at its top level: their pointers and runs. -/
def frAt : List Stmt → List (V × List V)
  | [] => []
  | .atom (.frameAddr p run) :: ss => (p, run) :: frAt ss
  | _ :: ss => frAt ss

/-- **The body's frame runs**: `2 · yrLevel + 1` of them, each non-final level's message and positions, then the
final level's message, each `13` long, no value in two of them or twice in one. -/
def FrOk (c : OsCfg) : Prop :=
  (frAt (osBodyA c)).length = 2 * c.yrLevel + 1 ∧ (∀ q ∈ frAt (osBodyA c), q.2.length = 13) ∧
    ((frAt (osBodyA c)).map Prod.snd).flatten.Nodup

/-- No two equal numbers, by raw comparisons. -/
def natNodupB : List ℕ → Bool
  | [] => true
  | x :: xs => !xs.any (Nat.beq x) && natNodupB xs

theorem nodup_of_natNodupB : ∀ {l : List ℕ}, natNodupB l = true → l.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [natNodupB, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false] at h
    refine List.nodup_cons.mpr ⟨fun hx ↦ ?_, nodup_of_natNodupB h.2⟩
    have := h.1 x hx
    simp at this

/-- `FrOk`'s facts of the frame runs `fa`, by raw comparisons of the values' indices. -/
def frOkB (y : ℕ) (fa : List (V × List V)) : Bool :=
  Nat.beq fa.length (2 * y + 1) && fa.all (fun q ↦ Nat.beq q.2.length 13) &&
    natNodupB (((fa.map Prod.snd).flatten).map V.idx)

theorem frOk_of {c : OsCfg} (h : frOkB c.yrLevel (frAt (osBodyA c)) = true) : FrOk c := by
  simp only [frOkB, Bool.and_eq_true, Nat.beq_eq, List.all_eq_true] at h
  exact ⟨h.1.1, fun q hq ↦ h.1.2 q hq, (nodup_of_natNodupB h.2).of_map _⟩

/-- **The body's decided facts**: every statement placed (a call into `level_residual` or `level_residual_slow`
aside, which only the finish makes, and the head's of `assert_small_g_power`), the levels and the closing rounds
placed, `fold_final_msg` named, its frame runs (`FrOk`), the final level a level. -/
def BodyOk (c : OsCfg) : Prop :=
  (osBodyA c).all (fun s ↦ bodyOkS s || isLrCall s) = true ∧ (osBodyPre c).all bodyOkS = true ∧
    (osKindOf (foldFinalMsgName c.yrLog)).isSome = true ∧ FrOk c ∧ c.yrLevel < c.levels.length

/-- `s` calls `fold_final_msg` at `L`: the finish's first statement. -/
def isFfm (L : ℕ) : Stmt → Bool
  | .call f _ _ => f == foldFinalMsgName L
  | _ => false

/-- **`BodyOk c` read off a body `b`**: each statement but the return placed (or a `level_residual` call), its frame
runs (`frOkB`); past the head, `fold_final_msg` called once, and the statements before that call (the
levels and the closing rounds, `osBodyPre`) placed; that callee named; the final level a level. One walk of `b` for
the first, one for the rest: with `b` the function's body (`bodyOk_of`), the kernel reads it as data and never
evaluates the template. -/
def bodyOkB (c : OsCfg) (b : List Stmt) : Bool :=
  let r := b.drop (osHead c).1.length
  b.dropLast.all (fun s ↦ bodyOkS s || isLrCall s) && frOkB c.yrLevel (frAt b.dropLast) &&
    Nat.beq (r.countP (isFfm c.yrLog)) 1 && (r.takeWhile fun s ↦ !isFfm c.yrLog s).all bodyOkS &&
    (osKindOf (foldFinalMsgName c.yrLog)).isSome && decide (c.yrLevel < c.levels.length)

/-- Before the only statement passing `p`, the statements failing it. -/
theorem takeWhile_of_countP {p : Stmt → Bool} {x : Stmt} (hx : p x = true) :
    ∀ (X Y : List Stmt), (X ++ x :: Y).countP p = 1 → (X ++ x :: Y).takeWhile (fun s ↦ !p s) = X
  | [], Y, _ => by simp [hx]
  | y :: X, Y, h => by
    have hpos : 0 < (X ++ x :: Y).countP p := List.countP_pos_iff.mpr ⟨x, by simp, hx⟩
    have hy : p y = false := by
      cases hy : p y
      · rfl
      · rw [List.cons_append, List.countP_cons_of_pos hy] at h
        omega
    have h' : (X ++ x :: Y).countP p = 1 := by
      rwa [List.cons_append, List.countP_cons_of_neg (by simp [hy])] at h
    simp [hy, takeWhile_of_countP hx X Y h']

/-- **`BodyOk` from `bodyOkB`** at a body that is the template. -/
theorem bodyOk_of {c : OsCfg} {b : List Stmt} (hb : b = osBody c) (h : bodyOkB c b = true) : BodyOk c := by
  have hA : b.dropLast = osBodyA c := by rw [hb, osBody_eq, List.dropLast_concat]
  obtain ⟨x, st, hf, hx⟩ : ∃ x st, osBody c = (osHead c).1 ++ (osBodyPre c ++ x :: st) ∧ isFfm c.yrLog x = true :=
    ⟨_, _, by simp only [osBody, osBodyPre, osTlA, osFinish, List.append_assoc, List.cons_append, List.nil_append]; rfl,
      by simp [isFfm]⟩
  simp only [bodyOkB, Bool.and_eq_true, hA] at h
  obtain ⟨⟨⟨⟨⟨h1, h5⟩, h2⟩, h3⟩, h4⟩, h6⟩ := h
  rw [hb, hf, List.drop_left] at h2 h3
  rw [takeWhile_of_countP hx _ _ (Nat.eq_of_beq_eq_true h2)] at h3
  exact ⟨h1, h3, h4, frOk_of h5, of_decide_eq_true h6⟩

/-- Level `l`'s `level_positions` loop, from `lpTable`'s entry of its depths (`LvFacts` checks the
entry's name). -/
def lpLoopA (c : OsCfg) (l : ℕ) : FnId :=
  let lv := osLvA c l
  ((lpTable.find? fun e ↦ e.2.2.1 == lv.depth && e.2.2.2 == lv.capDepth).map (·.2.1)).getD 0

/-- Level `l`'s `level_residual` loops, from `lrTable`'s entry of its columns and high part. -/
def lrLoopsA (c : OsCfg) (l : ℕ) : FnId × FnId :=
  let lv := osLvA c l
  ((lrTable.find? fun e ↦ e.2.1 == lv.logCols && e.2.2.1 == lv.folds && e.2.2.2.1 == lv.highBits).map
    (·.2.2.2.2)).getD (0, 0)

/-- **Level `l`'s decided facts.** -/
def LvFacts (c : OsCfg) (l : ℕ) : Prop :=
  (osPositionsName (osLvA c l), lpLoopA c l, (osLvA c l).depth, (osLvA c l).capDepth) ∈ lpTable ∧
  (osQueriesName c l (osLvA c l), (osLvA c l).queries, lvBase l, (osLvA c l).folds,
    (osLvA c l).leafCells, (osLvA c l).depth, (osLvA c l).capDepth,
    (if l = c.yrLevel then (osLvA c l).logCols else 0),
    (if l = c.yrLevel then c.yrLen + (osLvA c l).folds else 0),
    (if l = c.yrLevel then c.yrLog + 1 else 0), (if l = c.yrLevel then 1 else 0)) ∈ lqTable ∧
  (l < c.yrLevel → (osResidualName (osLvA c l), (osLvA c l).logCols, (osLvA c l).folds,
    (osLvA c l).highBits, (lrLoopsA c l).1, (lrLoopsA c l).2) ∈ lrTable ∧
    resBatch ≤ (osLvA c l).queries ∧ (osLvA c l).queries ≤ 2 ^ 20) ∧
  (osLvA c l).posOff = ((c.levels.take l).map fun lv ↦ lv.squeezes * (192 / lv.depth)).sum ∧
  (osLvA c l).queries ≤ (osLvA c l).squeezes * (192 / (osLvA c l).depth) ∧
  0 < 192 / (osLvA c l).depth ∧ 1 ≤ (osLvA c l).squeezes ∧ (osLvA c l).squeezes ≤ 64 ∧
  (oqSA c l).pd + (osLvA c l).capDepth = (osLvA c l).depth ∧
  2 * (osLvA c l).foldsOff + 2 * (oqSA c l).folds ≤ 2 * c.nFolds ∧
  (osLvA c l).logCols ≤ ligColsCap ∧ (osLvA c l).folds ≤ hsStride

/-- `LvFacts` by numbers, at the `opening_queries` shape `S`: `LvFacts c l` is it at the shape of
level `l`'s name (`lvFacts_iff`: the tables' names are their numbers, `Whir/TableKeys`), which
the kernel finds by its numbers too (`oqShapeOf_osOqName`). -/
def LvFactsS (S : OqShape) (c : OsCfg) (l : ℕ) : Prop :=
  (lpLoopA c l, (osLvA c l).depth, (osLvA c l).capDepth) ∈ lpTable.map (·.2) ∧
  ((osLvA c l).queries, lvBase l, (osLvA c l).folds, (osLvA c l).leafCells, (osLvA c l).depth,
    (osLvA c l).capDepth, (if l = c.yrLevel then (osLvA c l).logCols else 0),
    (if l = c.yrLevel then c.yrLen + (osLvA c l).folds else 0),
    (if l = c.yrLevel then c.yrLog + 1 else 0), (if l = c.yrLevel then 1 else 0)) ∈ lqTable.map (·.2) ∧
  (l < c.yrLevel → ((osLvA c l).logCols, (osLvA c l).folds, (osLvA c l).highBits, (lrLoopsA c l).1,
    (lrLoopsA c l).2) ∈ lrTable.map (·.2) ∧
    resBatch ≤ (osLvA c l).queries ∧ (osLvA c l).queries ≤ 2 ^ 20) ∧
  (osLvA c l).posOff = ((c.levels.take l).map fun lv ↦ lv.squeezes * (192 / lv.depth)).sum ∧
  (osLvA c l).queries ≤ (osLvA c l).squeezes * (192 / (osLvA c l).depth) ∧
  0 < 192 / (osLvA c l).depth ∧ 1 ≤ (osLvA c l).squeezes ∧ (osLvA c l).squeezes ≤ 64 ∧
  S.pd + (osLvA c l).capDepth = (osLvA c l).depth ∧
  2 * (osLvA c l).foldsOff + 2 * S.folds ≤ 2 * c.nFolds ∧
  (osLvA c l).logCols ≤ ligColsCap ∧ (osLvA c l).folds ≤ hsStride

theorem lvFacts_iff (c : OsCfg) (l : ℕ) :
    LvFacts c l ↔ LvFactsS (oqShapeOf (osOqName l (osLvA c l))) c l := by
  unfold LvFacts LvFactsS
  rw [lp_mem, lq_mem, lr_mem]
  exact Iff.rfl

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 2048 in
instance (S : OqShape) (c : OsCfg) (l : ℕ) : Decidable (LvFactsS S c l) := by
  unfold LvFactsS; infer_instance

instance (c : OsCfg) (l : ℕ) : Decidable (LvFacts c l) :=
  decidable_of_iff (LvFactsS (oqShapeK (osOqKey l (osLvA c l))) c l) <| by
    rw [lvFacts_iff, oqShapeOf_osOqName]

theorem osBodyPre_wl (c : OsCfg) (L : List OsLv) :
    osBodyPre (c.withLevels L) = osBodyPre (c.withLevels (L.map OsLv.rf)) := by
  simp only [osBodyPre, osTlA, osHead, osTail, osLevels_wl, List.length_map, getD_rf, OsLv.rf_folds,
    List.map_map, osHeadK, osB_wl]
  simp only [Function.comp_def, OsLv.rf_rf]

theorem osBodyPre_rate (m ri : ℕ) : osBodyPre (osCfgR m ri) = osBodyPre (osCfg m) := by
  have h : (osLevelsR m ri).map OsLv.rf = (osLevelsR m 0).map OsLv.rf := by
    simp only [osLevelsR, List.map_map]; rfl
  exact (osBodyPre_wl _ _).trans ((congrArg (fun L ↦ osBodyPre ((osCfg m).withLevels L)) h).trans
    (osBodyPre_wl (osCfg m) (osLevelsR m 0)).symm)

theorem osBodyA_rate (m ri : ℕ) : osBodyA (osCfgR m ri) = osBodyA (osCfg m) := by
  have h := osBody_rate m ri
  rw [osBody_eq, osBody_eq] at h
  exact (List.append_inj_left' h (by simp only [List.length_singleton])).symm

/-- **The body's decided facts are the same at every rate**: the body reads the levels' rate-free
columns alone. -/
theorem bodyOk_rate (m ri : ℕ) : BodyOk (osCfgR m ri) ↔ BodyOk (osCfg m) := by
  have hl : (osCfgR m ri).levels.length = (osCfg m).levels.length :=
    (osCfgR_levels_length m ri).trans (osCfgR_levels_length m 0).symm
  unfold BodyOk FrOk
  rw [osBodyA_rate, osBodyPre_rate, hl]
  exact Iff.rfl

end
end LeanVM.Guest.B1.Arm
