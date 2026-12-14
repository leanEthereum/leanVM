module

public import LeanVM.Guest.Fast.WhirTables
public import LeanVM.Guest.Fast.WhirTemplate
public import LeanVM.Guest.Fast.FunctionNames
public import LeanVM.Guest.B1.Whir.Witness

/-!
# `open_stacked`'s tables, checked

* `osQCalls c` (`Fast/WhirTemplate.lean`): each level's `level_queries` dispatch of the template at
  the configuration `c`, the states threaded as `osLevelsW` threads them (`osLevelsW_eq`);
* `callMatch c r q`: the `OsCall` `r` is the dispatch `q` in numbers: its `opening_queries`
  callee's shape, the indices of `level_queries`' specialization, of its `opening_queries`
  callee, of its first position's function and of that callee's loop (`canonIndex`,
  `Fast/FunctionNames.lean`), the level's sampled queries and base, its depth and cap depth, its folds, the
  dispatch's arguments' and returns' cells (cells all);
* `osWordsTab_eq`, `CallsOKN`: the literal tables of `Fast/WhirTables.lean` are the template's at
  every size and rate (`osCfgAt j`: size `j % ligNSizes`, rate index `j / ligNSizes`), by kernel
  evaluation, a configuration at a time (`callsOK_j`, `Fast/WhirCalls/R*.lean`, a module per rate,
  joined in `Fast/WhirTablesCheck.lean`), the `opening_queries` specialization found by its entry
  in the table (`oqAt`, `callMatchN`), not by its index, the table's indices being distinct
  (`oqNames_nodup`).
-/

namespace LeanVM.Guest.Fast

open LeanVM.Guest.Core LeanVM.Guest.B1 LeanVM.Guest.B1.Whir

@[expose] public section

/-- A cell's number. -/
def vIdx (v : V) : ℕ := v.idx

/-- Whether a value is the cell of its number. -/
def isN (v : V) : Bool := v == .n v.idx

/-- Two shapes, field by field. -/
def shapeBEq (a b : OqShape) : Bool :=
  a.base == b.base && a.folds == b.folds && a.leafCells == b.leafCells && a.pd == b.pd

theorem eq_of_shapeBEq {a b : OqShape} (h : shapeBEq a b = true) : a = b := by
  obtain ⟨_, _, _, _⟩ := a
  obtain ⟨_, _, _, _⟩ := b
  simp only [shapeBEq, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  subst h1 h2 h3 h4
  rfl

theorem osLevelsW_eq (rd : Reader) (V : FrameMap) (σ : Val) (c : OsCfg) :
    ∀ lvl lvs s, osLevelsW rd V σ c lvl lvs s =
      (osQCallsFrom c lvl lvs s).map fun q ↦ osLevelW rd V c q.1 q.2.1 (q.2.2.1.map σ) (q.2.2.2.map σ)
  | _, [], _ => rfl
  | lvl, lv :: rest, s => by
    rw [osLevelsW, osQCallsFrom, List.map_cons, osLevelsW_eq rd V σ c (lvl + 1) rest]

/-- **The table's call `r` is the dispatch `q`** of the configuration `c`. -/
noncomputable def callMatch (c : OsCfg) (r : OsCall) : ℕ × OsLv × List V × List V → Bool
  | (lvl, lv, args, rets) =>
    shapeBEq (oqShapeAt r.sh) (oqShapeOf (osOqName lvl lv)) &&
      canonIndex r.lq == osQueriesName c lvl lv &&
      canonIndex r.fn == osOqName lvl lv &&
      canonIndex r.first == oqFirstOf (osOqName lvl lv) &&
      canonIndex r.loop == oqLoopOf (osOqName lvl lv) &&
      r.queries == lv.queries && r.base == lvBase lvl && r.depth == lv.depth &&
      r.cd == lv.capDepth && (oqShapeAt r.sh).folds == lv.folds &&
      r.args == args.map vIdx && r.rets == rets.map vIdx && args.all isN && rets.all isN

/-- `canonIndex j = f`, `j` a function's index. -/
def nameIs (j : ℕ) (f : FnId) : Bool := isFunctionIndex j && j == f

theorem nameIs_spec {j : ℕ} {f : FnId} (h : nameIs j f = true) : canonIndex j = f := by
  simp only [nameIs, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨h1, rfl⟩ := h
  simp only [canonIndex, h1, ↓reduceIte]

/-- Entry `i` of the specializations' table. -/
def oqAt (i : ℕ) : Option (FnId × FnId × FnId × OqShape) := openingQueriesLoops[i]?

/-- The loop helper of entry `i`. -/
def oqLoopAt (i : ℕ) : FnId := ((oqAt i).map (·.2.1)).getD 0

/-- The first position's function of entry `i`. -/
def oqFirstAt (i : ℕ) : FnId := ((oqAt i).map (·.2.2.1)).getD 0

/-- **The specializations' indices are distinct.** -/
theorem oqNames_nodup : (openingQueriesLoops.map (·.1)).Nodup := by decide +kernel

theorem find_fst_of_nodup {β : Type} : ∀ {l : List (FnId × β)} {i : ℕ} {p : FnId × β},
    (l.map (·.1)).Nodup → l[i]? = some p → l.find? (·.1 == p.1) = some p
  | [], _, _, _, h => by simp at h
  | q :: l, 0, p, _, h => by simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h; simp
  | q :: l, i + 1, p, hn, h => by
      rw [List.map_cons, List.nodup_cons] at hn
      simp only [List.getElem?_cons_succ] at h
      have hne : (q.1 == p.1) = false := by
        simp only [beq_eq_false_iff_ne]
        rintro he
        exact hn.1 (he ▸ List.mem_map_of_mem (List.mem_of_getElem? h))
      rw [List.find?_cons, hne]
      exact find_fst_of_nodup hn.2 h

/-- An entry found by its index is entry `i`. -/
theorem oqEntry_of_at {i : ℕ} {n : FnId} (h : ((oqAt i).map (·.1)) = some n) :
    oqEntry n = oqAt i := by
  rcases hp : oqAt i with _ | p
  · rw [hp] at h; cases h
  rw [hp, Option.map_some, Option.some.injEq] at h
  subst h
  exact find_fst_of_nodup oqNames_nodup hp

/-- `callMatch`, the specialization by its entry in the table. -/
noncomputable def callMatchN (c : OsCfg) (r : OsCall) : ℕ × OsLv × List V × List V → Bool
  | (lvl, lv, args, rets) =>
    decide (((oqAt r.sh).map (·.1)) = some (osOqName lvl lv)) &&
      nameIs r.lq (osQueriesName c lvl lv) &&
      nameIs r.fn (osOqName lvl lv) &&
      nameIs r.first (oqFirstAt r.sh) &&
      nameIs r.loop (oqLoopAt r.sh) &&
      r.queries == lv.queries && r.base == lvBase lvl && r.depth == lv.depth &&
      r.cd == lv.capDepth && (oqShapeAt r.sh).folds == lv.folds &&
      r.args == args.map vIdx && r.rets == rets.map vIdx && args.all isN && rets.all isN

theorem callMatch_of_N {c : OsCfg} {r : OsCall} {q : ℕ × OsLv × List V × List V}
    (h : callMatchN c r q = true) : callMatch c r q = true := by
  obtain ⟨lvl, lv, args, rets⟩ := q
  simp only [callMatchN, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, hf⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h8'⟩, h9⟩, h10⟩, h11⟩, h12⟩ := h
  have he := oqEntry_of_at h1
  have hl : oqLoopOf (osOqName lvl lv) = oqLoopAt r.sh := by rw [oqLoopOf, oqLoopAt, he]
  have hs : oqShapeOf (osOqName lvl lv) = oqShapeAt r.sh := by rw [oqShapeOf, oqShapeAt, he, oqAt]
  have hfo : oqFirstOf (osOqName lvl lv) = oqFirstAt r.sh := by rw [oqFirstOf, oqFirstAt, he]
  simp only [callMatch, Bool.and_eq_true, beq_iff_eq, nameIs_spec h2, nameIs_spec h3,
    nameIs_spec hf, nameIs_spec h4, hl, hfo, hs]
  simp_all [shapeBEq]

theorem osWordsTab_eq :
    osWordsTab = (List.range (ligNSizes * ligNRates)).map fun j ↦ osWordsLen (osCfgAt j) := by
  decide +kernel

/-- Configuration `j`'s dispatches are the table's. -/
def CallsOK (j : ℕ) : Prop :=
  (osCallsTab.getD j []).length = (osQCalls (osCfgAt j)).length ∧
    ((osCallsTab.getD j []).zip (osQCalls (osCfgAt j))).all
      (fun p ↦ callMatch (osCfgAt j) p.1 p.2) = true

/-- `CallsOK`, through `callMatchN`. -/
def CallsOKN (j : ℕ) : Prop :=
  (osCallsTab.getD j []).length = (osQCalls (osCfgAt j)).length ∧
    ((osCallsTab.getD j []).zip (osQCalls (osCfgAt j))).all
      (fun p ↦ callMatchN (osCfgAt j) p.1 p.2) = true

theorem CallsOKN.ok {j : ℕ} (h : CallsOKN j) : CallsOK j :=
  ⟨h.1, List.all_eq_true.mpr fun p hp => callMatch_of_N (List.all_eq_true.mp h.2 p hp)⟩

end
end LeanVM.Guest.Fast
