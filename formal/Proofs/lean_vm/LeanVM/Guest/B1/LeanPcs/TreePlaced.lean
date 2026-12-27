/-
  LeanVM.Guest.B1.LeanPcs.TreePlaced

  `lean_pcs_tree`, placed: on a level's honest phase, a tree of its shape that pops the level's pushes
  and is exact at every node, within its shape's words.
-/

module

public import LeanVM.Guest.B1.LeanPcs.TreeC
public import LeanVM.Guest.B1.LeanPcs.TreeAt
public import LeanVM.Guest.B1.LeanPcs.TreePlacedDefs
public import LeanVM.Guest.B1.LeanPcs.CapHintsPlaced
public import LeanVM.Guest.B1.Terminal.KidsDepBP
public import LeanVM.Guest.Exact.Kids
public import LeanVM.Guest.B1.Common.MutePops
import LeanVM.Guest.B1.Common.Find
import LeanVM.Core.StmtsAppend
import Mathlib.Tactic.IntervalCases

/-!
# `lean_pcs_tree`, placed

`lean_pcs_tree`'s body is flat: what its rows fold by, then two calls, the second reading what the
first returned. Its placed lemma composes theirs (`completeAt_flatDepRBPR`).

* the kernel checks of the two deployed bodies: flat, no frame address, no branch, one buffer,
  where they load, no witness hint, every computed hint pinned;
* `treeKids`: the two callees, the queries on the buffers `lean_pcs_cap_hints` returned
  (`treeKids_placed`, `treeKids_regions`, `treeKids_mem`);
* `tree_sigma`: the honest valuation's facts on a memory holding the callees' results;
* `tree_placedT`: a valid node whose callees' trees are placed is placed;
* **`lean_pcs_tree_placedW`**: level `i` of `2^n` words, on the phase `openings` whose sorted openings
  are a walk to `root` and the fold challenges `alphas` in the caller's layout, given
  `lean_pcs_queries`' placed lemma (`QueriesPlacedW`): the call is complete within the words of
  `treeShp n i`, returning `root`'s cells, by a tree of that shape that pops the level's pushes
  (`Prover.leanPcsLevelHints`) and is exact at every node (`TreePlacedW`).
-/

namespace LeanVM.Guest.B1.LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.B1
open LeanVM.Core.Memory LeanVM.Guest.Memory LeanVM.Guest.Budget LeanVM.Guest.Count
open LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Main (MemL RegionL)
open LeanVM.Guest.B1.VerifySub (ptr)
open LeanVM.Guest.B1.Whir (lqTabOff lqTabLen eqwT gw)
open _root_.LeanPcs

@[expose] public section

variable {cert : FnId → V → ℕ}

/-! ## The body's kernel facts -/

/-- A load of `lean_pcs_tree`'s body: a fold challenge, a word of the table's buffer, or a root's
cell. -/
def ptLoadOk (base folds : ℕ) (q : V × ℕ) : Bool :=
  (decide (q.1 = .n 1) && decide (q.2 < folds)) ||
    (decide (q.1 = .n 7) && decide (q.2 < lqTabLen base folds)) ||
    (decide (q.1 = .n (ptCap base folds)) && decide (3 ≤ q.2) && decide (q.2 < 6))

theorem ptPre_flat : leanPcsTreeNames.all (fun p ↦ (ptPre p.2.1 p.2.2).all Stmt.flat) = true := by
  decide +kernel

theorem ptPre_addrs : leanPcsTreeNames.all (fun p ↦
    ((ptPre p.2.1 p.2.2).filterMap Main.Stmt.addrS).isEmpty) = true := by decide +kernel

theorem ptPre_notIte : leanPcsTreeNames.all (fun p ↦ (ptPre p.2.1 p.2.2).all notIteB) = true := by
  decide +kernel

theorem ptPre_allocs : leanPcsTreeNames.all (fun p ↦
    decide ((ptPre p.2.1 p.2.2).filterMap Main.Stmt.allocSz = [(.n 7, .inr (.n 6))])) = true := by
  decide +kernel

theorem ptPre_loads : leanPcsTreeNames.all (fun p ↦
    ((ptPre p.2.1 p.2.2).filterMap Stmt.loadS).all (ptLoadOk p.2.1 p.2.2)) = true := by
  decide +kernel

theorem ptBody_mute : leanPcsTreeNames.all (fun p ↦
    Stmt.muteList (fun _ ↦ true) (ptBody p.2.1 p.2.2)) = true := by decide +kernel

theorem ptBody_pin : leanPcsTreeNames.all (fun p ↦
    Stmt.blockPinOk isComputed pinsAll [] (ptBody p.2.1 p.2.2)) = true := by decide +kernel

theorem pt_notLoop : leanPcsTreeNames.all (fun p ↦ !coreProgram.loop p.1) = true := by decide +kernel

/-- The table's buffer has at most `126` words. -/
theorem lqTabLen_le {base folds : ℕ} (hf : folds ≤ 6) : lqTabLen base folds ≤ 126 := by
  have hp : (2 : ℕ) ^ (folds + 1) ≤ 2 ^ 7 := Nat.pow_le_pow_right (by decide) (by omega)
  unfold lqTabLen
  split
  · decide
  · omega

/-- The words of the tree's own buffer, as its shape counts them (`treeShp`). -/
theorem treeHeap_eq (i : ℕ) :
    (if i = 0 then eqw0 else 2 ^ (levelFold i + 1) - 2) =
      lqTabLen (levelBase i) (levelFolds i) := by
  by_cases h : i = 0
  · subst h
    rfl
  · rw [ite_eq_right h, lqTabLen, show levelBase i = 0 from ite_eq_right h,
      ite_eq_right (show ¬ (0 : ℕ) = 1 by decide), levelFolds_eq]

/-- Atoms set up no frame. -/
theorem filterMap_callSF_atoms {σ : Val} {ss : List Stmt} (h : AllAtoms ss) :
    ss.filterMap (Stmt.callSF σ) = [] :=
  List.filterMap_eq_nil_iff.mpr fun s hs ↦ by
    obtain ⟨a, rfl⟩ := h s hs
    rfl

/-- **The two frames `lean_pcs_tree` sets up**: the arm of `lean_pcs_cap_hints`, the arm of
`lean_pcs_queries`. -/
theorem flatCalls_ptPre (σ : Val) (base folds : ℕ) :
    flatCalls (ptPre base folds) σ =
      [⟨capHintsFns.getD (logG (σ (.n 4))) 0, [],
          [.n (ptCap base folds), .n (ptCap base folds + 1), .n (ptCap base folds + 2)], true⟩,
        ⟨(leanPcsQueriesFns base).getD (logG (σ (.n 5))) 0,
          [.n (ptCap base folds + 1), .n (ptCap base folds + 2), .n (ptC base folds).2.1, .n 0,
            .n 2, .n 3],
          [.n (ptC base folds).2.2], true⟩] := by
  unfold flatCalls ptPre ptC ptCalls
  rw [List.filterMap_append, List.filterMap_append, filterMap_callSF_atoms (lqTabT_atoms _ _),
    filterMap_callSF_atoms (ptChecks_atoms _)]
  by_cases h0 : lqTabOff base folds = 0
  · simp only [h0, eqwT_zero]
    rfl
  · simp only [eqwT_pos h0]
    rfl

/-- The selectors of the body's two dispatches name one of their arms. -/
theorem ptPre_dispOk {σ : Val} {base folds jc jw : ℕ} (hjc : jc < 6)
    (hjw : jw < (leanPcsQueriesFns base).length) (h4 : σ (.n 4) = gen ^ jc)
    (h5 : σ (.n 5) = gen ^ jw) : ∀ s ∈ ptPre base folds, DispOk σ s := by
  have hl : (leanPcsQueriesFns base).length = 4 := by cases base <;> rfl
  intro s hs
  rcases ptPre_mem hs with rfl | rfl | ⟨a, rfl⟩
  · exact ⟨jc, hjc, by omega, by rw [h4, gen_pow_eq_ofK]⟩
  · exact ⟨jw, hjw, by omega, by rw [h5, gen_pow_eq_ofK]⟩
  · trivial

/-! ## The callees -/

/-- The cap's buffer's address in what `lean_pcs_cap_hints` returned. -/
def capEOf (o : List E × Main.Layout) : ℕ := (o.2.getD 0 (0, [])).1

/-- The flags' buffer's address in what `lean_pcs_cap_hints` returned. -/
def flagsEOf (o : List E × Main.Layout) : ℕ := (o.2.getD 1 (0, [])).1

theorem capOut_fst {height cd : ℕ} {ops : List Opening} {o : List E × Main.Layout}
    (h : CapOut height cd ops o.1 o.2) :
    o.1 = [ptr (capEOf o), ptr (capEOf o + 3 * 2 ^ cd), ptr (flagsEOf o + 2 ^ cd)] ∧
      o.2 = [(capEOf o, capBuf height cd ops), (flagsEOf o, flagsBuf height cd ops)] := by
  obtain ⟨c, f, h1, h2⟩ := h
  have e1 : capEOf o = c := by rw [capEOf, h2]; rfl
  have e2 : flagsEOf o = f := by rw [flagsEOf, h2]; rfl
  rw [e1, e2]
  exact ⟨h1, h2⟩

/-- A layout no memory holds: two words at one address. -/
def noLayout : Main.Layout := [(0, [0]), (0, [1])]

theorem not_memL_noLayout (rd : Reader) : ¬ MemL rd noLayout := fun h ↦
  zero_ne_one (α := E) (loadHolds_unique
    (h (0, [0]) List.mem_cons_self 0 (Nat.zero_lt_one))
    (h (0, [1]) (List.mem_cons_of_mem _ List.mem_cons_self) 0 (Nat.zero_lt_one)))

/-- A call on a layout no memory holds is complete, vacuously. -/
theorem completeAtDTBR_of_noMem {fs : FnId → ℕ} {cert : FnId → V → ℕ} {κ : ℕ} {f : FnId}
    {Lin : Main.Layout} {args : List E} (rets : List E) {T : Reader → Tree → Prop} {B : ℕ}
    (h : ∀ rd, ¬ MemL rd Lin) : CompleteAtDTBR fs cert κ f Lin args (Returns rets) T B := fun _ ↦
  ⟨0, [], rets, [], Nat.zero_le _, ⟨rfl, rfl⟩, by simp [Within], disj_nil,
    fun rd _ hm ↦ absurd (by simpa using hm) (h rd)⟩

/-- Level `i`'s cap in the two buffers `lean_pcs_cap_hints` returns, on the phase `openings`. -/
abbrev LevelCap (n i : ℕ) (openings : List Opening) : List E → Main.Layout → Prop :=
  CapOut (levelDepth n i) (levelCapDepth n i) ((Prover.leanPcsOpenedQueries openings).map (·.1))

/-- **`lean_pcs_tree`'s own buffer at `b`**: what level `i`'s rows fold by at the challenges
`alphas` (`lqTabW`). -/
abbrev treeBuf (i : ℕ) (alphas : List E) (b : ℕ) : Main.Layout :=
  bufL b [lqTabLen (levelBase i) (levelFolds i)] [lqTabW (levelBase i) alphas (levelFolds i)]

/-- Where level `i`'s rows read `lean_pcs_tree`'s buffer at `b`. -/
abbrev treeEqwE (i b : ℕ) : ℕ := b + lqTabOff (levelBase i) (levelFolds i)

/-- **What `lean_pcs_queries` reads below `lean_pcs_tree`**: the cap's leaves and their flags in the buffers
at `capE` and `flagsE`, what the level's rows fold by at `eqwE`, then the level's `Lq`. -/
def queriesLin (n i : ℕ) (openings : List Opening) (alphas : List E) (Lq : Main.Layout)
    (capE flagsE eqwE : ℕ) : Main.Layout :=
  [(capE + 3 * 2 ^ levelCapDepth n i, capLeafCells (levelDepth n i) (levelCapDepth n i)
      ((Prover.leanPcsOpenedQueries openings).map (·.1))),
    (flagsE + 2 ^ levelCapDepth n i, capLeafFlags (levelDepth n i) (levelCapDepth n i)
      ((Prover.leanPcsOpenedQueries openings).map (·.1))),
    (eqwE, foldTabW (levelBase i) alphas)] ++ Lq

open Classical in
/-- **`lean_pcs_tree`'s two callees** at level `i`, in order: the level's arm of `lean_pcs_cap_hints`; the
level's arm of `lean_pcs_queries` on the cap's leaves and their flags in the buffers it returned, what
the level's rows fold by at `eqwE`, and the level's `Lq`. Where the first result is no cap's, the
queries read a layout no memory holds. -/
noncomputable def treeKids (n i : ℕ) (openings : List Opening) (alphas : List E)
    (queries tabs : E) (Lq : Main.Layout) (eqwE : ℕ) : List KidD :=
  [fun _ ↦ ⟨leanPcsCapHintsArms.getD (levelCapDepth n i - leanPcsCapMin) 0, true, [], [],
      LevelCap n i openings⟩,
    fun pv ↦ ⟨queriesFn i (levelWindows n i), true,
      [ptr (capEOf (pv.getD 0 ([], [])) + 3 * 2 ^ levelCapDepth n i),
        ptr (flagsEOf (pv.getD 0 ([], [])) + 2 ^ levelCapDepth n i), ptr eqwE, queries, tabs,
        gen ^ levelQueries n i],
      if LevelCap n i openings (pv.getD 0 ([], [])).1 (pv.getD 0 ([], [])).2 then
        queriesLin n i openings alphas Lq (capEOf (pv.getD 0 ([], [])))
          (flagsEOf (pv.getD 0 ([], []))) eqwE
      else noLayout, Returns [0]⟩]

/-- The two callees' functions. -/
def treeNames (n i : ℕ) : List FnId :=
  [leanPcsCapHintsArms.getD (levelCapDepth n i - leanPcsCapMin) 0, queriesFn i (levelWindows n i)]

/-- **The two callees' trees**: each of its shape in the tree's, popping its pushes, exact at
every node. -/
def treePs (n i : ℕ) (openings : List Opening) : List (Reader → Tree → Prop) :=
  [PlacedT (capShp (leanPcsCapHintsArms.getD (levelCapDepth n i - leanPcsCapMin) 0) (levelCapDepth n i))
      (capPops (levelDepth n i) (levelCapDepth n i)
        ((Prover.leanPcsOpenedQueries openings).map (·.1))),
    PlacedT (armShp (if i = 0 then leanPcsQueriesArms0 else leanPcsQueriesArms) (levelWindows n i - 1)
        [(5, levelQueries n i)])
      (queryPushes (levelDepth n i) openings)]

theorem opened_ne_nil {openings : List Opening} (hne : openings ≠ []) :
    (Prover.leanPcsOpenedQueries openings).map (·.1) ≠ [] := fun h ↦ by
  have hl := (leanPcsOpenedQueries_perm openings).length_eq
  rw [h] at hl
  exact hne (List.eq_nil_of_length_eq_zero hl.symm)

/-- A list's first element, among its first `k ≥ 1`. -/
theorem getD_take_zero {α : Type} (l : List α) (d : α) {k : ℕ} (hk : 0 < k) :
    ([] ++ l.take k).getD 0 d = l.getD 0 d := by
  rcases l with _ | ⟨a, l⟩ <;> rcases k with _ | k <;>
    first | rfl | exact absurd hk (Nat.lt_irrefl 0)

section Kids

variable {n i : ℕ} {openings : List Opening} {alphas : List E} {queries tabs : E}
  {Lq : Main.Layout} {eqwE : ℕ} {outs : List (List E × Main.Layout)}

/-- **The cap hints' result is the level's cap**, wherever the callees' results are theirs. -/
theorem treeKids_cap
    (ho : OutsOk (kidsAt (treeKids n i openings alphas queries tabs Lq eqwE) [] outs) outs)
    (h0 : 0 < outs.length) :
    LevelCap n i openings (outs.getD 0 ([], [])).1 (outs.getD 0 ([], [])).2 :=
  outsOk_at ho 0 (Nat.zero_lt_succ 1) h0 rfl

open Classical in
/-- What `lean_pcs_queries` reads: `queriesLin` at the buffers the cap's hints returned. -/
theorem treeKids_lin1
    (ho : OutsOk (kidsAt (treeKids n i openings alphas queries tabs Lq eqwE) [] outs) outs)
    (h1 : 1 < outs.length) :
    (kidAt (treeKids n i openings alphas queries tabs Lq eqwE) [] outs 1).Lin =
      queriesLin n i openings alphas Lq (capEOf (outs.getD 0 ([], [])))
        (flagsEOf (outs.getD 0 ([], []))) eqwE := by
  show (if LevelCap n i openings (([] ++ outs.take 1).getD 0 ([], [])).1 _ then _ else noLayout) = _
  rw [getD_take_zero outs _ Nat.one_pos, ite_eq_left (treeKids_cap ho (by omega))]

end Kids

/-! ## The shape's bound -/

/-- **A node's two callees' bounds**, from the bound of the two. -/
theorem evalL_two {α : Bool} {cert : FnId → Cert} {ω : FnId → ℕ} {a b : Shp} {m : ℕ}
    (h : Shp.evalL α cert ω [a, b] = some m) :
    ∃ x y, a.eval α cert ω = some x ∧ b.eval α cert ω = some y ∧ m = x + y := by
  rcases ha : a.eval α cert ω with _ | x <;> rcases hb : b.eval α cert ω with _ | y <;>
    simp [Shp.evalL, ha, hb] at h
  exact ⟨x, y, rfl, rfl, by omega⟩

/-- **The cap's shape's bound**: its frame, its two buffers and `lean_pcs_cap`'s leaf's bound. -/
theorem eval_capShp {cert : FnId → Cert} {ω : FnId → ℕ} {f : FnId} {cd x : ℕ}
    (h : (capShp f cd).eval true cert ω = some x) :
    ∃ y, (Shp.leaf fn_idx% «lean_pcs_cap» [(2, 2 ^ cd)]).eval true cert ω = some y ∧
      x = ω f + 8 * 2 ^ cd + y := by
  rw [capShp, Shp.eval, Option.map_eq_some_iff] at h
  obtain ⟨m, hm, rfl⟩ := h
  rcases hy : (Shp.leaf fn_idx% «lean_pcs_cap» [(2, 2 ^ cd)]).eval true cert ω with _ | y <;>
    simp [Shp.evalL, hy] at hm
  exact ⟨y, rfl, by rw [hm]; rfl⟩

/-- Arm `j` of the cap's hints is the depth `j + LEAN_PCS_CAP_MIN`'s. -/
theorem capHintsNames_getD {j : ℕ} (hj : j < 6) :
    (leanPcsCapHintsArms.getD j 0, j + leanPcsCapMin) ∈ capHintsNames := by
  interval_cases j <;> decide

/-- A level's cap's depth is its tree's depth's. -/
theorem levelCapDepth_eq (n i : ℕ) :
    levelCapDepth n i = Prover.leanPcsCapDepth (levelDepth n i) := rfl

/-! ## The callees, placed -/

open Classical in
/-- **`lean_pcs_tree`'s two callees are placed**, each within its bound in the tree's shape: the cap's
hints, which check the cap, and `lean_pcs_queries` by its placed lemma (`QueriesPlacedW`). -/
theorem treeKids_placed {n i : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) (hi : i < levelCount n)
    {root : Digest320} {openings : List Opening} (hne : openings ≠ [])
    (hw : Walk treeHash root (levelDepth n i) ((Prover.leanPcsOpenedQueries openings).map (·.1)))
    {alphas : List E} {queries tabs : E} {Lq : Main.Layout}
    (hq : QueriesPlacedW cert n i openings alphas queries tabs Lq) {y z : ℕ}
    (hy : (Shp.leaf fn_idx% «lean_pcs_cap» [(2, 2 ^ levelCapDepth n i)]).eval true wcertOf
      LeanVM.Guest.Deployed.fs = some y)
    (hz : (armShp (if i = 0 then leanPcsQueriesArms0 else leanPcsQueriesArms) (levelWindows n i - 1)
      [(5, levelQueries n i)]).eval true wcertOf LeanVM.Guest.Deployed.fs = some z) (eqwE : ℕ) :
    KidsDepBPR LeanVM.Guest.Deployed.fs cert 16
      (treeKids n i openings alphas queries tabs Lq eqwE)
      [LeanVM.Guest.Deployed.fs (leanPcsCapHintsArms.getD (levelCapDepth n i - leanPcsCapMin) 0) +
        8 * 2 ^ levelCapDepth n i + y, z] (treePs n i openings) := by
  have hrow := levelTables h16 h32 hi
  have hcd1 := hrow.capMin_le
  have hcd2 := hrow.capDepth_lt
  have hdep := hrow.depth_eq
  have hmin : leanPcsCapMin = 2 := rfl
  have hcaps : leanPcsCaps = 6 := rfl
  have hjc6 : levelCapDepth n i - leanPcsCapMin < 6 := by omega
  have hjcd : levelCapDepth n i - leanPcsCapMin + leanPcsCapMin = levelCapDepth n i :=
    Nat.sub_add_cancel hcd1
  have hcdh : levelCapDepth n i - leanPcsCapMin + leanPcsCapMin ≤ levelDepth n i := by omega
  have hy' : (Shp.leaf fn_idx% «lean_pcs_cap»
      [(2, 2 ^ (levelCapDepth n i - leanPcsCapMin + leanPcsCapMin))]).eval true wcertOf
      LeanVM.Guest.Deployed.fs = some y := by
    rw [hjcd]
    exact hy
  have hP0 := lean_pcs_cap_hints_placed (cert := cert) (capHintsNames_getD hjc6) hcdh hw
    (opened_ne_nil hne) [] hy'
  rw [hjcd] at hP0
  refine ⟨fun pv ↦ ⟨fun _ ↦ hP0, fun h ↦ nomatch h⟩,
    fun pv ↦ ⟨fun _ ↦ ?_, fun h ↦ nomatch h⟩, trivial⟩
  show CompleteAtDTBR _ _ 16 (queriesFn i (levelWindows n i))
    (if LevelCap n i openings (pv.getD 0 ([], [])).1 (pv.getD 0 ([], [])).2 then
      queriesLin n i openings alphas Lq (capEOf (pv.getD 0 ([], [])))
        (flagsEOf (pv.getD 0 ([], []))) eqwE
    else noLayout) _ (Returns [0]) _ z
  by_cases hgood : LevelCap n i openings (pv.getD 0 ([], [])).1 (pv.getD 0 ([], [])).2
  · rw [ite_eq_left hgood]
    obtain ⟨z', hz', hcz⟩ := hq (capEOf (pv.getD 0 ([], [])) + 3 * 2 ^ levelCapDepth n i)
      (flagsEOf (pv.getD 0 ([], [])) + 2 ^ levelCapDepth n i) eqwE
      (queriesLin n i openings alphas Lq (capEOf (pv.getD 0 ([], [])))
        (flagsEOf (pv.getD 0 ([], []))) eqwE)
      (fun e he ↦ List.mem_append_right _ he)
      (List.mem_append_left _ List.mem_cons_self)
      (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self))
      (List.mem_append_left _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    obtain rfl : z' = z := Option.some.inj (hz'.symm.trans hz)
    exact hcz
  · rw [ite_eq_right hgood]
    exact completeAtDTBR_of_noMem [0] not_memL_noLayout

/-- **The callees read the caller's words, the table's buffer or the cap's buffers**:
`lean_pcs_queries` runs of the buffers the cap's hints returned, what the rows fold by in `lean_pcs_tree`'s
own buffer at `b`, and the level's `Lq`. -/
theorem treeKids_regions {n i : ℕ} {openings : List Opening} {alphas : List E} {queries tabs : E}
    {Lq Lin : Main.Layout} (hLq : ∀ e ∈ Lq, e ∈ Lin) (has : alphas.length = levelFolds i)
    (hf : 1 ≤ levelFolds i) (b : ℕ) {outs : List (List E × Main.Layout)}
    (ho : OutsOk (kidsAt (treeKids n i openings alphas queries tabs Lq
      (treeEqwE i b)) [] outs) outs) :
    RegionsOk (fun j ↦ RegionL Lin j ∨
        RegionL (treeBuf i alphas b) j) (fun _ ↦ False)
      (kidsAt (treeKids n i openings alphas queries tabs Lq (treeEqwE i b)) [] outs)
      outs := by
  refine regionsOk_kidsAt _ _ _ _ fun j hj hjo _ q hq' ↦ ?_
  have hj3 : j < 2 := hj
  interval_cases j
  · obtain ⟨p, hp, -⟩ := hq'
    exact absurd hp List.not_mem_nil
  · rw [treeKids_lin1 ho hjo] at hq'
    obtain ⟨-, ho2⟩ := capOut_fst (treeKids_cap ho (by omega))
    obtain ⟨p, hp, hp1, hp2⟩ := hq'
    have h1 : 1 ≤ 2 ^ levelCapDepth n i := Nat.one_le_two_pow
    simp only [queriesLin, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with (rfl | rfl | rfl) | hp
    · refine Or.inr (Or.inr ⟨0, Nat.one_pos, rfl, ?_⟩)
      rw [ho2]
      refine ⟨_, List.mem_cons_self, le_trans (Nat.le_add_right _ _) hp1, ?_⟩
      have hp2' : q < capEOf (outs.getD 0 ([], [])) + 3 * 2 ^ levelCapDepth n i +
          (capLeafCells (levelDepth n i) (levelCapDepth n i)
            ((Prover.leanPcsOpenedQueries openings).map (·.1))).length := hp2
      rw [length_capLeafCells] at hp2'
      show q < capEOf _ + (capBuf _ _ _).length
      rw [length_capBuf, pow_succ]
      omega
    · refine Or.inr (Or.inr ⟨0, Nat.one_pos, rfl, ?_⟩)
      rw [ho2]
      refine ⟨_, List.mem_cons_of_mem _ List.mem_cons_self,
        le_trans (Nat.le_add_right _ _) hp1, ?_⟩
      have hp2' : q < flagsEOf (outs.getD 0 ([], [])) + 2 ^ levelCapDepth n i +
          (capLeafFlags (levelDepth n i) (levelCapDepth n i)
            ((Prover.leanPcsOpenedQueries openings).map (·.1))).length := hp2
      rw [length_capLeafFlags] at hp2'
      show q < flagsEOf _ + (flagsBuf _ _ _).length
      rw [length_flagsBuf, pow_succ]
      omega
    · refine Or.inl (Or.inr ⟨_, List.mem_cons_self, le_trans (Nat.le_add_right _ _) hp1, ?_⟩)
      have hp1' : b + lqTabOff (levelBase i) (levelFolds i) ≤ q := hp1
      have hp2' : q < b + lqTabOff (levelBase i) (levelFolds i) +
          (foldTabW (levelBase i) alphas).length := hp2
      rw [length_foldTabW levelFolds_of_base has] at hp2'
      have hin := foldTab_in (base := levelBase i) (folds := levelFolds i)
        (l := q - (b + lqTabOff (levelBase i) (levelFolds i))) hf (by omega)
      show q < b + (lqTabW (levelBase i) alphas (levelFolds i)).length
      rw [lqTabW_length levelFolds_of_base has]
      omega
    · exact Or.inl (Or.inl ⟨p, hLq p hp, hp1, hp2⟩)

/-- **A memory holding the caller's words, the table's buffer and the callees' results holds what
the callees read.** -/
theorem treeKids_mem {n i : ℕ} (hcd : 1 ≤ levelCapDepth n i) {root : Digest320}
    {openings : List Opening} (hne : openings ≠ [])
    (hw : Walk treeHash root (levelDepth n i) ((Prover.leanPcsOpenedQueries openings).map (·.1)))
    {alphas : List E} {queries tabs : E} {Lq Lin : Main.Layout} (hLq : ∀ e ∈ Lq, e ∈ Lin)
    (has : alphas.length = levelFolds i) (hf : 1 ≤ levelFolds i) (b : ℕ)
    {outs : List (List E × Main.Layout)}
    (ho : OutsOk (kidsAt (treeKids n i openings alphas queries tabs Lq
      (treeEqwE i b)) [] outs) outs) {rd : Reader}
    (hB : MemL rd (treeBuf i alphas b)) (hLin : MemL rd Lin)
    (hLo : MemL rd (outsL (kidsAt (treeKids n i openings alphas queries tabs Lq
      (treeEqwE i b)) [] outs) outs)) :
    MemL rd (Kid.lins (kidsAt (treeKids n i openings alphas queries tabs Lq
      (treeEqwE i b)) [] outs)) := by
  refine memL_lins_kidsAt _ _ _ fun j hj hjo ↦ ?_
  have hj3 : j < 2 := hj
  have hO : MemL rd (outs.getD 0 ([], [])).2 :=
    memL_outsL_at hLo 0 (Nat.zero_lt_succ 1) (by omega) rfl
  interval_cases j
  · intro p hp
    exact absurd hp List.not_mem_nil
  · rw [treeKids_lin1 ho hjo]
    obtain ⟨-, ho2⟩ := capOut_fst (treeKids_cap ho (by omega))
    rw [ho2] at hO
    obtain ⟨-, -, -, hlv, hlf, -⟩ := capOut_mem hw (opened_ne_nil hne) hcd hO
    have heq : ReadsAt rd (ptr b) (lqTabW (levelBase i) alphas (levelFolds i)) :=
      hB _ List.mem_cons_self
    have hlast := readsAt_foldTabW (foldTabAt_of_tab hf has heq)
    rw [ofK_addr_mul_gen_pow] at hlast
    intro p hp
    simp only [queriesLin, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with (rfl | rfl | rfl) | hp
    · exact hlv
    · exact hlf
    · exact hlast
    · exact hLin p (hLq p hp)

/-! ## The honest valuation -/

/-- **`lean_pcs_tree`'s honest valuation on a memory holding its callees' results**: the facts
`completeAt_flatDepRBPR` takes of it, at the level's counts, the fold challenges at `ptE` in the
caller's layout and what the rows fold by in its own buffer at `b`. -/
theorem tree_sigma {n i : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) (hi : i < levelCount n)
    {root : Digest320} {openings : List Opening} (hne : openings ≠ [])
    (hw : Walk treeHash root (levelDepth n i) ((Prover.leanPcsOpenedQueries openings).map (·.1)))
    {alphas : List E} (has : alphas.length = levelFolds i) (queries tabs : E) {ptE : ℕ}
    {Lq Lin : Main.Layout} (hpt : (ptE, alphas) ∈ Lin) (b : ℕ)
    {outs : List (List E × Main.Layout)} (hlen : outs.length = 2)
    (ho : OutsOk (kidsAt (treeKids n i openings alphas queries tabs Lq
      (treeEqwE i b)) [] outs) outs) {rd : Reader} (hlow : LowDef 16 rd)
    (hB : MemL rd (treeBuf i alphas b)) (hLin : MemL rd Lin)
    (hLo : MemL rd (outsL (kidsAt (treeKids n i openings alphas queries tabs Lq
      (treeEqwE i b)) [] outs) outs)) :
    ∃ σ : Val, (∀ s ∈ ptPre (levelBase i) (levelFolds i), DispOk σ s) ∧
      [σ (.n 0), σ (.n 1), σ (.n 2), σ (.n 3), σ (.n 4), σ (.n 5)] =
        [queries, ptr ptE, tabs] ++ treeShapeArgs n i ∧
      Stmt.HoldsList (fun _ _ _ ↦ True) rd σ (ptBody (levelBase i) (levelFolds i)) False
        (fun r ↦ r = digestOdd root) ∧
      logG (σ (.n 6)) = lqTabLen (levelBase i) (levelFolds i) ∧ σ (.n 7) = ptr b ∧
      CallsMatch σ (flatCalls (ptPre (levelBase i) (levelFolds i)) σ)
        (kidsAt (treeKids n i openings alphas queries tabs Lq (treeEqwE i b)) []
          outs) outs ∧
      ∀ q ∈ (ptPre (levelBase i) (levelFolds i)).filterMap Stmt.loadS,
        ∃ j, (σ q.1).limb 0 * addressOfIndex q.2 = addressOfIndex j ∧
          (RegionL Lin j ∨ RegionL (treeBuf i alphas b) j ∨
            outRegion (kidsAt (treeKids n i openings alphas queries tabs Lq
              (treeEqwE i b)) [] outs) outs j) := by
  have hrow := levelTables h16 h32 hi
  have hQ := hrow.queries_lt
  have hcd1 := hrow.capMin_le
  have hcd2 := hrow.capDepth_lt
  have hw1 := hrow.windows_pos
  have hw2 := hrow.windows_le
  have hmin : leanPcsCapMin = 2 := rfl
  have hcaps : leanPcsCaps = 6 := rfl
  have hwins : leanPcsWindows = 4 := rfl
  have hmem := treeFn_mem i
  set folds := levelFolds i with hfolds
  set cd := levelCapDepth n i with hcdef
  set w := levelWindows n i with hwdef
  have hf : 1 ≤ folds ∧ 2 ^ folds - 2 < 64 ∧ folds ≤ 6 := by
    rw [hfolds]
    unfold levelFolds
    split <;> decide
  have hjc6 : cd - leanPcsCapMin < 6 := by omega
  have hl4 : w - 1 < (leanPcsQueriesFns (levelBase i)).length := by
    cases levelBase i <;> exact (by omega : w - 1 < 4)
  have hloads := List.all_eq_true.mp
    (List.all_eq_true.mp ptPre_loads (treeFn i, levelBase i, levelFolds i) hmem)
  have hTS := lqTabLen_le (base := levelBase i) hf.2.2
  have hlenT : (lqTabW (levelBase i) alphas folds).length = lqTabLen (levelBase i) folds :=
    lqTabW_length levelFolds_of_base has
  have hoff := lqTabOff_lt (base := levelBase i) hf.2.1
  -- the callees' results
  obtain ⟨o0, o1, rfl⟩ := List.length_eq_two.mp hlen
  have hg0 : CapOut (levelDepth n i) cd ((Prover.leanPcsOpenedQueries openings).map (·.1)) o0.1 o0.2 :=
    treeKids_cap ho (Nat.zero_lt_succ 1)
  obtain ⟨hO0, hO1, -⟩ := ho
  obtain ⟨ho1, ho2⟩ := capOut_fst hg0
  have hr2 : o1.1 = [0] := (hO1 rfl).1
  set capE := capEOf o0 with hcE
  set flagsE := flagsEOf o0 with hfE
  have hmo : MemL rd o0.2 := fun p hp ↦ hLo p (List.mem_append_left _ hp)
  rw [ho2] at hmo
  obtain ⟨-, -, -, -, -, hroot⟩ := capOut_mem hw (opened_ne_nil hne) (by omega) hmo
  obtain ⟨l0, l1, l2⟩ := readsAt_three.mp hroot
  have heq : ReadsAt rd (ptr b) (lqTabW (levelBase i) alphas folds) := hB _ List.mem_cons_self
  have halr : ReadsAt rd (ptr ptE) alphas := hLin _ hpt
  -- the valuation
  have hbc := pt_body_complete (κ := 16) (by decide) hlow (C := fun _ _ _ ↦ True)
    (base := levelBase i) hf.1 levelFolds_of_base hf.2.1 (queries := queries) (tabs := tabs)
    (nq := levelQueries n i) (r := 0) has halr heq (jc := cd - leanPcsCapMin) (jw := w - 1)
    (by omega) (by omega) (cap := ptr capE) (leaves := ptr (capE + 3 * 2 ^ cd))
    (reached := ptr (flagsE + 2 ^ cd)) trivial trivial
    ((loadHolds_mul_gen_pow rd _ 3 0 _).mp l0) ((loadHolds_mul_gen_pow rd _ 3 1 _).mp l1)
    ((loadHolds_mul_gen_pow rd _ 3 2 _).mp l2)
  set σ := ptVal rd (levelBase i) folds queries (ptr ptE) tabs (ptr b) (levelQueries n i)
    (cd - leanPcsCapMin) (w - 1) alphas (ptr capE) (ptr (capE + 3 * 2 ^ cd)) (ptr (flagsE + 2 ^ cd))
    0 _ _ _ with hσ
  have H : ∀ j, j < 8 → σ (.n j) = (ptHeadVals (levelBase i) folds queries (ptr ptE) tabs (ptr b)
      (levelQueries n i) (cd - leanPcsCapMin) (w - 1)).getD j 0 := fun j hj ↦ ptVal_head hj
  have a4 : σ (.n 4) = gen ^ (cd - leanPcsCapMin) := H 4 (by omega)
  have a5 : σ (.n 5) = gen ^ (w - 1) := H 5 (by omega)
  have a7 : σ (.n 7) = ptr b := H 7 (by omega)
  obtain ⟨e0, e1, e2, hw, e5, -, -, -⟩ := ptCalls_vals (σ := σ) (k := ptCap (levelBase i) folds)
    (fun j hj ↦ ptVal_call hj) a7
  have e4 : σ (.n (ptC (levelBase i) folds).2.1) =
      ptr (b + lqTabOff (levelBase i) folds) := by
    show σ (.n (eqwT (lqTabOff (levelBase i) folds) (ptCap (levelBase i) folds + 3)).2.1) = _
    rw [hw.val hoff, a7]
    exact ofK_addr_mul_gen_pow b _
  have hlogc : logG (σ (.n 4)) = cd - leanPcsCapMin := by
    rw [a4, gen_pow_eq_ofK, logG_spec (by omega)]
  have hlogw : logG (σ (.n 5)) = w - 1 := by rw [a5, gen_pow_eq_ofK, logG_spec (by omega)]
  refine ⟨σ, ptPre_dispOk hjc6 hl4 a4 a5, ?_, hbc, ?_, a7, ?_, ?_⟩
  · rw [H 0 (by omega), H 1 (by omega), H 2 (by omega), H 3 (by omega), a4, a5]
    rfl
  · rw [H 6 (by omega)]
    show logG (gw (lqTabLen (levelBase i) folds)) = _
    rw [Whir.gw_eq (lt_of_le_of_lt hTS (by decide)), gen_pow_eq_ofK, logG_spec (by omega)]
  · rw [flatCalls_ptPre, hlogc, hlogw]
    have hq1 : (leanPcsQueriesFns (levelBase i)).getD (w - 1) 0 = queriesFn i w := by
      rw [List.getD_eq_getElem _ 0 hl4, leanPcsQueriesFns_getElem i w hw1 hl4]
    have hc1 : capHintsFns.getD (cd - leanPcsCapMin) 0 = leanPcsCapHintsArms.getD (cd - leanPcsCapMin) 0 := by
      rw [capHintsArms_eq]
      rfl
    refine ⟨hc1, rfl, fun _ ↦ ⟨rfl, ?_⟩, hq1, rfl, fun _ ↦ ⟨?_, ?_⟩, trivial⟩
    · show [σ (.n (ptCap (levelBase i) folds)), σ (.n (ptCap (levelBase i) folds + 1)),
        σ (.n (ptCap (levelBase i) folds + 2))] = _
      rw [e0, e1, e2, ho1]
    · show [σ (.n (ptCap (levelBase i) folds + 1)), σ (.n (ptCap (levelBase i) folds + 2)),
        σ (.n (ptC (levelBase i) folds).2.1), σ (.n 0), σ (.n 2), σ (.n 3)] = _
      rw [e1, e2, e4, H 0 (by omega), H 2 (by omega), H 3 (by omega)]
      rfl
    · show [σ (.n (eqwT (lqTabOff (levelBase i) folds) (ptCap (levelBase i) folds + 3)).2.2)] = _
      rw [e5, hr2]
  · intro q hq'
    have hok := hloads q hq'
    simp only [ptLoadOk, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hok
    rcases hok with (⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨⟨h1, h2⟩, h3⟩
    · refine ⟨ptE + q.2, ?_, Or.inl ⟨_, hpt, Nat.le_add_right _ _, ?_⟩⟩
      · rw [h1, H 1 (by omega)]
        exact Main.addr_ofK ptE q.2
      · show ptE + q.2 < ptE + alphas.length
        omega
    · refine ⟨b + q.2, ?_, Or.inr (Or.inl ⟨_, List.mem_cons_self, Nat.le_add_right _ _, ?_⟩)⟩
      · rw [h1, a7]
        exact Main.addr_ofK b q.2
      · show b + q.2 < b + (lqTabW (levelBase i) alphas folds).length
        rw [hlenT]
        exact Nat.add_lt_add_left h2 b
    · refine ⟨capE + q.2, ?_, Or.inr (Or.inr (Or.inl ⟨rfl, ?_⟩))⟩
      · rw [h1, e0]
        exact Main.addr_ofK capE q.2
      · rw [ho2]
        refine ⟨_, List.mem_cons_self, Nat.le_add_right _ _, ?_⟩
        have h1' : 2 ^ 1 ≤ 2 ^ (cd + 1) := Nat.pow_le_pow_right (by decide) (by omega)
        show capE + q.2 < capE + (capBuf _ _ _).length
        rw [length_capBuf]
        omega

/-! ## The tree -/

/-- **A valid node of `lean_pcs_tree` whose callees' trees are placed is placed**: it has the tree's
shape, pops the level's pushes and is exact at every node. -/
theorem tree_placedT {n i : ℕ} {root : Digest320} {openings : List Opening} (hne : openings ≠ [])
    (hw : Walk treeHash root (levelDepth n i) ((Prover.leanPcsOpenedQueries openings).map (·.1)))
    {fn : Fn} (hfind : coreProgram.find? (treeFn i) = some fn)
    (hbody : fn.body = ptBody (levelBase i) (levelFolds i)) {rd : Reader} {t : Tree}
    {args rets : List E} {x z : ℕ} (hv : t.Valid coreProgram rd args rets)
    (hT : FlatShape coreProgram (treeFn i) (namedP LeanVM.Guest.Deployed.fs (treeNames n i) [x, z]
        ((treePs n i openings).map (· rd))) t ∧
      ∃ σ bufs ks, t = .node (treeFn i) σ bufs ks ∧
        ∀ s ∈ ptPre (levelBase i) (levelFolds i), DispOk σ s) :
    PlacedT (treeShp n i) (Prover.leanPcsLevelHints openings) rd t := by
  have hmem := treeFn_mem i
  have hbody' : fn.body = ptPre (levelBase i) (levelFolds i) ⧺
      [.ret (ptRets (ptC (levelBase i) (levelFolds i)).2.2)] := hbody
  have hflat : (ptPre (levelBase i) (levelFolds i)).all Stmt.flat = true :=
    List.all_eq_true.mp ptPre_flat (treeFn i, levelBase i, levelFolds i) hmem
  have hmute : Stmt.muteList (fun _ ↦ true) fn.body = true := by
    rw [hbody]
    exact List.all_eq_true.mp ptBody_mute (treeFn i, levelBase i, levelFolds i) hmem
  have hpin : Stmt.blockPinOk isComputed pinsAll [] fn.body = true := by
    rw [hbody]
    exact List.all_eq_true.mp ptBody_pin (treeFn i, levelBase i, levelFolds i) hmem
  have hdepth : (openings.head?.map (·.path.length)).getD 0 = levelDepth n i := by
    obtain ⟨o, tl, rfl⟩ := List.exists_cons_of_ne_nil hne
    exact hw.length o ((leanPcsOpenedQueries_perm (o :: tl)).mem_iff.mpr List.mem_cons_self)
  obtain ⟨hshape, σ, bufs, ks, rfl, hdo⟩ := hT
  have hv' := hv
  obtain ⟨fn', hf', -, es, vs, hwk, -, -, hkv⟩ := hv'
  rw [hfind, Option.some.injEq] at hf'
  subst hf'
  have hcalls := calls_of_walk_flat hfind hbody' hflat hdo fn es vs hfind hwk
  rw [flatCalls_ptPre] at hcalls
  obtain ⟨σ', bufs', ks', hnode, hK⟩ := hshape
  cases hnode
  obtain ⟨-, hKT⟩ := hK fn es vs hfind hwk
  rw [hcalls] at hKT hkv
  obtain ⟨k0, k1, rfl⟩ : ∃ k0 k1, ks = [k0, k1] := by
    match ks, kidsValid_len hkv with
    | [k0, k1], _ => exact ⟨k0, k1, rfl⟩
  obtain ⟨hT0, hT1, -⟩ := hKT
  obtain ⟨-, hp0⟩ := hT0 rfl
  obtain ⟨-, hp1⟩ := hT1 rfl
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · show FlatShape coreProgram (treeFn i) _ _
    refine ⟨σ, bufs, _, rfl, fun fn' es' vs' hf'' hw'' ↦ ?_⟩
    rw [hfind, Option.some.injEq] at hf''
    subst hf''
    rw [hwk, Out.ret.injEq] at hw''
    obtain ⟨rfl, -⟩ := hw''
    rw [hcalls]
    exact ⟨le_rfl, fun _ ↦ hp0.1.1, fun _ ↦ hp1.1.1, trivial⟩
  · rw [Tree.pops_of_prefix hv hfind (List.nil_append fn.body).symm ⟨[], rfl, rfl, rfl⟩ hmute
      (List.nil_append _).symm, leanPcsLevelHints_eq hdepth, ← capPops_eq, ← levelCapDepth_eq]
    simp only [Tree.popsKids, List.flatten_cons, List.flatten_nil, List.append_nil]
    exact hp0.1.2.append hp1.1.2
  · exact Tree.every_node.mpr ⟨exactAt_of_pins hfind hpin hv rd, hp0.2, hp1.2, trivial⟩

/-! ## Placed -/

/-- **`lean_pcs_tree`, placed**, at level `i` of `2^n` words: on the phase `openings`, whose openings
sorted by position are a walk to `root` in the level's tree, and the level's fold challenges
`alphas`, given `lean_pcs_queries`' placed lemma on the level's memory `Lq` (`QueriesPlacedW`) and a
bound of the tree's shape: on any layout that holds `Lq` and the challenges, the call
`lean_pcs_tree(queries, pt, tabs, n_g, capsel, wsel)` on the level's counts is complete within the
shape's words, returning the root's cells, by a tree of `treeShp n i` that pops the level's pushes
and is exact at every node (`TreePlacedW`). -/
theorem lean_pcs_tree_placedW {n i : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) (hi : i < levelCount n)
    {root : Digest320} {openings : List Opening} (hne : openings ≠ [])
    (hw : Walk treeHash root (levelDepth n i) ((Prover.leanPcsOpenedQueries openings).map (·.1)))
    {alphas : List E} (hal : alphas.length = levelFold i) {queries tabs : E} {Lq : Main.Layout}
    (hq : QueriesPlacedW cert n i openings alphas queries tabs Lq) {v : ℕ}
    (hev : (treeShp n i).eval true wcertOf LeanVM.Guest.Deployed.fs = some v) :
    TreePlacedW cert n i openings alphas root queries tabs Lq := by
  intro ptE Lin hLq hpt
  refine ⟨v, hev, ?_⟩
  have hcd1 := (levelTables h16 h32 hi).capMin_le
  have hmin : leanPcsCapMin = 2 := rfl
  have has : alphas.length = levelFolds i := hal.trans (levelFolds_eq i).symm
  have hmem := treeFn_mem i
  have hf : 1 ≤ levelFolds i := by
    unfold levelFolds
    split <;> decide
  obtain ⟨fn, hfind, hpar, hbody⟩ := ptFound hmem
  have hbody' : fn.body = ptPre (levelBase i) (levelFolds i) ⧺
      [.ret (ptRets (ptC (levelBase i) (levelFolds i)).2.2)] := hbody
  have hloop : coreProgram.loop (treeFn i) = false := by
    have h := List.all_eq_true.mp pt_notLoop (treeFn i, levelBase i, levelFolds i) hmem
    simpa using h
  have hflat : (ptPre (levelBase i) (levelFolds i)).all Stmt.flat = true :=
    List.all_eq_true.mp ptPre_flat (treeFn i, levelBase i, levelFolds i) hmem
  have haddrs : (ptPre (levelBase i) (levelFolds i)).filterMap Main.Stmt.addrS = [] :=
    List.isEmpty_iff.mp
      (List.all_eq_true.mp ptPre_addrs (treeFn i, levelBase i, levelFolds i) hmem)
  have hnite : (ptPre (levelBase i) (levelFolds i)).all notIteB = true :=
    List.all_eq_true.mp ptPre_notIte (treeFn i, levelBase i, levelFolds i) hmem
  have hallocs : (ptPre (levelBase i) (levelFolds i)).filterMap Main.Stmt.allocSz =
      [(.n 7, .inr (.n 6))] :=
    of_decide_eq_true
      (List.all_eq_true.mp ptPre_allocs (treeFn i, levelBase i, levelFolds i) hmem)
  have hlenT : (lqTabW (levelBase i) alphas (levelFolds i)).length =
      lqTabLen (levelBase i) (levelFolds i) := lqTabW_length levelFolds_of_base has
  -- the shape's bound, callee by callee
  rw [treeShp, Shp.eval, Option.map_eq_some_iff] at hev
  obtain ⟨m, hm, rfl⟩ := hev
  obtain ⟨x, z, hx, hz, rfl⟩ := evalL_two hm
  obtain ⟨y, hy, rfl⟩ := eval_capShp hx
  have h := completeAt_flatDepRBPR (fs := LeanVM.Guest.Deployed.fs) (cert := cert)
    hfind hloop 16 Lin ([queries, ptr ptE, tabs] ++ treeShapeArgs n i) (digestOdd root) hbody'
    hflat haddrs hnite [lqTabLen (levelBase i) (levelFolds i)]
    (fun _ ↦ [lqTabW (levelBase i) alphas (levelFolds i)])
    (fun _ ↦ .cons hlenT.le .nil)
    (fun fp ↦ treeKids n i openings alphas queries tabs Lq
      (fp + LeanVM.Guest.Deployed.fs (treeFn i) + lqTabOff (levelBase i) (levelFolds i)))
    (treeNames n i)
      [LeanVM.Guest.Deployed.fs (leanPcsCapHintsArms.getD (levelCapDepth n i - leanPcsCapMin) 0) +
      8 * 2 ^ levelCapDepth n i + y, z] (treePs n i openings)
    (fun _ σ ↦ ∀ s ∈ ptPre (levelBase i) (levelFolds i), DispOk σ s)
    (fun _ ↦ .cons (fun _ ↦ rfl) (.cons (fun _ ↦ rfl) .nil))
    (fun fp ↦ treeKids_placed h16 h32 hi hne hw hq hy hz _)
    (fun fp outs ho ↦ treeKids_regions hLq has hf _ ho)
    (fun fp outs ho rd _ hB hLin hLo ↦
      treeKids_mem (by omega) hne hw hLq has hf _ ho hB hLin hLo)
    (fun fp outs hlen ho rd hlow hB hLin hLo ↦ by
      obtain ⟨σ, hdo, hargs, hbc, h6, h7, hcm, hld⟩ :=
        tree_sigma h16 h32 hi hne hw has queries tabs hpt _ hlen ho hlow hB hLin hLo
      refine ⟨σ, hdo, ?_, hdo, ?_, ?_, ?_, hcm, hld⟩
      · rw [hpar]
        exact hargs
      · rw [hbody]
        exact hbc
      · rw [hallocs]
        exact congrArg (fun a ↦ [a]) h6
      · rw [hallocs]
        exact congrArg (fun a ↦ [a]) h7)
  refine h.monoV (le_of_eq ?_) fun rd t rets hv hT ↦ tree_placedT hne hw hfind hbody hv hT
  rw [← treeHeap_eq i]
  show _ = LeanVM.Guest.Deployed.fs (treeFn i) +
      (if i = 0 then eqw0 else 2 ^ (levelFold i + 1) - 2) +
    (LeanVM.Guest.Deployed.fs (leanPcsCapHintsArms.getD (levelCapDepth n i - leanPcsCapMin) 0) +
      8 * 2 ^ levelCapDepth n i + y + z)
  simp only [List.sum_cons, List.sum_nil]
  omega

end
end LeanVM.Guest.B1.LeanPcs
