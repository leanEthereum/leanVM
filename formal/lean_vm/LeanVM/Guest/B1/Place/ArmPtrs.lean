/-
  LeanVM.Guest.B1.Place.ArmPtrs

  The sponge's pointers an arm of `open_stacked` is placed at: its frame runs and its callees'
  returned runs.
-/

module

public import LeanVM.Guest.B1.Place.OsProtoSpec
public import LeanVM.Guest.B1.Place.ArmDataDefs
public import LeanVM.Guest.B1.Place.OsPlaceR
public import LeanVM.Guest.B1.Opening.QueriesPlacedD1
import LeanVM.Guest.StmtsAppend
import Mathlib.Data.List.GetD
import Mathlib.Tactic.IntervalCases

/-!
# An arm's sponge pointers

The placement fixes the sponge's pointers (`OsPtrs`) before the body's valuation: the body's frame
runs at `fp + cert f r`, and the callees' returned runs, which their placement gives.

* `OsKidPtrs`: the callees' returned pointers: per non-final level `opening_message`'s,
  `squeeze_point_from`'s and `level_positions`', the final level's `opening_message`'s and
  `level_positions`', the closing rounds'.
* `osFrI c f fp j`: the cell of the body's `frameAddr` `j` (body order) of `f` placed at `fp`;
  `osPtrsOf`: the sponge's pointers, the frame addresses there (each non-final level's message
  and positions, then the final level's message) and the callees' returns.
* `osFrL`: the frame runs' layout, each holding its state; `OsKidRunsA`: the callees' returned
  runs held, `OsSpMemA`'s other part; `osSpMemA_of`: the sponge's memory from them.
* `osFrL_within`, `osFrL_disj`, `osFrL_runs`: the frame runs lie in the frame, apart, as the body's runs (from the
  body's `FrOk`, `Lift.RunsFit` and `RunsInj`); `osAddr_of`: the body's frame addresses name their runs' cells.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Guest.B1.Main (Layout MemL RegionL)
open LeanVM.Guest.B1.Whir
open LeanVM.Guest.B1.Arm (frAt FrOk)

@[expose] public section

/-- **The callees' returned pointers**: per non-final level its rounds' returns, `squeeze_point_from`'s and
`level_positions`' (`ts`, `t2`, `tq`); the final level's rounds' returns, `opening_message`'s and `level_positions`'
(`ts`, `t`, `tq`); the closing rounds'. -/
structure OsKidPtrs where
  mid : ℕ → List E × E × E
  fin : List E × E × E
  ts : List E

/-- The body's `frameAddr`s, their pointers and runs' first values, in body order. -/
def osFr (c : OsCfg) : List (V × V) := (osBodyA c).filterMap Main.Stmt.addrS

/-- The cell of the body's `frameAddr` `j` of `f` placed at `fp`. -/
def osFrI (cert : FnId → V → ℕ) (c : OsCfg) (f : FnId) (fp j : ℕ) : ℕ :=
  fp + cert f ((osFr c).getD j default).2

/-- The pointer of the body's `frameAddr` `j` of `f` placed at `fp`. -/
abbrev osFrP (cert : FnId → V → ℕ) (c : OsCfg) (f : FnId) (fp j : ℕ) : E :=
  ofK (addressOfIndex (osFrI cert c f fp j))

/-- **The sponge's pointers of an arm placed at `fp`**: its frame addresses (level `l`'s first round at `3l - 1`,
its root halves' run at `3l`, its positions at `3l + 1`), then the callees' returns `Pk`. -/
def osPtrsOf (cert : FnId → V → ℕ) (c : OsCfg) (f : FnId) (fp : ℕ) (Pk : OsKidPtrs) : OsPtrs where
  mid l := (osFrP cert c f fp (3 * l - 1), (Pk.mid l).1, osFrP cert c f fp (3 * l), (Pk.mid l).2.1,
    osFrP cert c f fp (3 * l + 1), (Pk.mid l).2.2)
  fin := (osFrP cert c f fp (3 * c.yrLevel - 1), Pk.fin.1, Pk.fin.2.1, Pk.fin.2.2)
  ts := Pk.ts

/-- Frame run `j`'s state: a non-final level's root halves' permutation (`j = 3l`), its query nonce's
(`j = 3l + 1`), the state entering the next level (`j = 3l + 2`). -/
def osFrW (c : OsCfg) (Sp : OsSpD) (j : ℕ) : KeccakState :=
  if j % 3 = 0 then (Sp.mid (j / 3)).P1 (osLvStA c Sp (j / 3)) 0
  else if j % 3 = 1 then (Sp.mid (j / 3)).S2 (osLvA c (j / 3)) (osLvStA c Sp (j / 3)) 0
  else osLvStA c Sp (j / 3 + 1)

/-- **The frame runs**, each holding its state. -/
def osFrL (cert : FnId → V → ℕ) (c : OsCfg) (f : FnId) (Sp : OsSpD) (fp : ℕ) : Layout :=
  (List.range (3 * c.yrLevel)).map fun j ↦ (osFrI cert c f fp j, cellsList (osFrW c Sp j))

/-- **The callees' returned runs held**: `OsSpMemA` but the parameter pointer and the frame runs. -/
def OsKidRunsA (rd : Reader) (c : OsCfg) (Sp : OsSpD) : Prop :=
  (∀ l < c.yrLevel,
    (∀ j < (Sp.mid l).pairs.length,
      RunHeld rd ((Sp.mid l).ts.getD j 0) (osRndStA (Sp.mid l).pairs (osLvStA c Sp l) (j + 1))) ∧
      PtrAt rd (Sp.mid l).t2 ((Sp.mid l).S2s (osLvA c l) (osLvStA c Sp l) 0) ∧
      PtrAt rd (Sp.mid l).tq ((Sp.mid l).S3 (osLvA c l) (osLvStA c Sp l) 0)) ∧
  (∀ j < Sp.fin.pairs.length,
    RunHeld rd (Sp.fin.ts.getD j 0) (osRndStA Sp.fin.pairs (osLvStA c Sp c.yrLevel) (j + 1))) ∧
  RunHeld rd Sp.fin.t (osMsgOutA c Sp) ∧
  PtrAt rd Sp.fin.tq (Sp.fin.S3 (osLvA c c.yrLevel) (osLvStA c Sp c.yrLevel) 0) ∧
  ∀ j < c.yrLog, RunHeld rd (Sp.ts.getD j 0) (osTailStA c Sp (j + 1))

/-! ## The states do not read the pointers -/

theorem osLvStA_withP (c : OsCfg) (Sp : OsSpD) (P : OsPtrs) : ∀ l, osLvStA c (Sp.withP P) l = osLvStA c Sp l
  | 0 => rfl
  | l + 1 => by
    simp only [osLvStA]
    rw [osLvStA_withP c Sp P l]
    rfl

theorem osMsgInA_withP (c : OsCfg) (Sp : OsSpD) (P : OsPtrs) (l : ℕ) :
    osMsgInA c (Sp.withP P) l = osMsgInA c Sp l := by
  unfold osMsgInA
  rw [osLvStA_withP]
  rfl

/-! ## The sponge's memory from the layouts -/

/-- A run of a state's cells is held there. -/
theorem runHeld_of_reads {rd : Reader} {p : E} {S : KeccakState} (h : ReadsAt rd p (cellsList S)) :
    RunHeld rd p S := fun k hk ↦ by
  have := h k (by simp [cellsList]; omega)
  interval_cases k <;> exact this

theorem runHeld_of_memL {rd : Reader} {L : Layout} (hm : MemL rd L) {i : ℕ} {S : KeccakState}
    (hi : (i, cellsList S) ∈ L) : RunHeld rd (ofK (addressOfIndex i)) S :=
  runHeld_of_reads (hm _ hi)

/-- **The sponge's memory** at the pointers of an arm placed at `fp`: the parameter pointer naming `S0`, the frame
runs and the callees' returned runs held. -/
theorem osSpMemA_of {rd : Reader} {cert : FnId → V → ℕ} {c : OsCfg} {f : FnId} {Sp : OsSpD} {fp : ℕ}
    {Pk : OsKidPtrs} (h0 : PtrAt rd Sp.fs0 Sp.S0) (hfr : MemL rd (osFrL cert c f Sp fp))
    (hk : OsKidRunsA rd c (Sp.withP (osPtrsOf cert c f fp Pk))) :
    OsSpMemA rd c (Sp.withP (osPtrsOf cert c f fp Pk)) := by
  obtain ⟨hmid, hfr', hft, hftq, hts⟩ := hk
  have hrun : ∀ j < 3 * c.yrLevel, RunHeld rd (osFrP cert c f fp j) (osFrW c Sp j) := fun j hj ↦
    runHeld_of_memL hfr (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)
  refine ⟨h0, fun l hl ↦ ⟨(hmid l hl).1, ?_, (hmid l hl).2.1, ?_, (hmid l hl).2.2, fun hl0 ↦ ?_⟩, hfr',
    fun hy ↦ ?_, hft, hftq, hts⟩
  · have h := hrun (3 * l) (by omega)
    rw [osFrW, ite_eq_left (by omega), show 3 * l / 3 = l by omega] at h
    show StateAt rd _ ((Sp.mid l).P1 (osLvStA c (Sp.withP _) l) 0)
    rw [osLvStA_withP]
    exact h.stateAt
  · have h := hrun (3 * l + 1) (by omega)
    rw [osFrW, ite_eq_right (by omega), ite_eq_left (by omega), show (3 * l + 1) / 3 = l by omega] at h
    show RunHeld rd _ ((Sp.mid l).S2 (osLvA c l) (osLvStA c (Sp.withP _) l) 0)
    rw [osLvStA_withP]
    exact h
  · have h := hrun (3 * l - 1) (by omega)
    rw [osFrW, ite_eq_right (by omega), ite_eq_right (by omega), show (3 * l - 1) / 3 + 1 = l by omega] at h
    show RunHeld rd (if l = 0 then _ else _) _
    rw [ite_eq_right (by omega), osLvStA_withP]
    exact h
  · have h := hrun (3 * c.yrLevel - 1) (by omega)
    rw [osFrW, ite_eq_right (by omega), ite_eq_right (by omega), show (3 * c.yrLevel - 1) / 3 + 1 = c.yrLevel by omega] at h
    rw [osLvStA_withP]
    exact h

/-! ## The frame runs of the body -/

theorem frAt_cons_atom_frame (p : V) (run : List V) (ss : List Stmt) :
    frAt (.atom (.frameAddr p run) :: ss) = (p, run) :: frAt ss := rfl

/-- The frame runs, by statement: a `frameAddr` adds its own. -/
theorem frAt_cons (s : Stmt) (ss : List Stmt) :
    frAt (s :: ss) = (match s with | .atom (.frameAddr p run) => [(p, run)] | _ => []) ++ frAt ss := by
  match s with
  | .atom a => cases a <;> rfl
  | .call .. => rfl
  | .callIf .. => rfl
  | .ite .. => rfl
  | .match_ .. => rfl
  | .dispatch .. => rfl
  | .ret _ => rfl

theorem frAt_mem : ∀ {ss : List Stmt} {q : V × List V}, q ∈ frAt ss → Stmt.atom (.frameAddr q.1 q.2) ∈ ss
  | [], _, h => by simp [frAt] at h
  | s :: ss, q, h => by
    rw [frAt_cons, List.mem_append] at h
    rcases h with h | h
    · match s, h with
      | .atom (.frameAddr p run), h =>
        rw [List.mem_singleton] at h
        subst h
        exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (frAt_mem h)

/-- The frame addresses, from the frame runs, none empty. -/
theorem frAt_addrS : ∀ {ss : List Stmt}, (∀ q ∈ frAt ss, q.2 ≠ []) →
    ss.filterMap Main.Stmt.addrS = (frAt ss).map fun q ↦ (q.1, q.2.headD default)
  | [], _ => rfl
  | s :: ss, h => by
    have ih := frAt_addrS (ss := ss) fun q hq ↦ h q (by rw [frAt_cons]; exact List.mem_append_right _ hq)
    rw [List.filterMap_cons, frAt_cons, List.map_append, ← ih]
    cases s with
    | atom a =>
      cases a with
      | frameAddr p run =>
        have hr := h (p, run) (by rw [frAt_cons_atom_frame]; exact List.mem_cons_self)
        obtain ⟨r, rs, rfl⟩ := List.exists_cons_of_ne_nil hr
        rfl
      | _ => rfl
    | _ => rfl

/-- The runs, from the frame runs, none empty. -/
theorem frAt_runS : ∀ {ss : List Stmt}, (∀ q ∈ frAt ss, q.2 ≠ []) →
    ss.filterMap Stmt.runS = (frAt ss).map fun q ↦ (q.2.headD default, q.2.length)
  | [], _ => rfl
  | s :: ss, h => by
    have ih := frAt_runS (ss := ss) fun q hq ↦ h q (by rw [frAt_cons]; exact List.mem_append_right _ hq)
    rw [List.filterMap_cons, frAt_cons, List.map_append, ← ih]
    cases s with
    | atom a =>
      cases a with
      | frameAddr p run =>
        have hr := h (p, run) (by rw [frAt_cons_atom_frame]; exact List.mem_cons_self)
        obtain ⟨r, rs, rfl⟩ := List.exists_cons_of_ne_nil hr
        rfl
      | _ => rfl
    | _ => rfl

/-! ## The frame runs, placed -/

variable {c : OsCfg}

theorem frOk_ne (hok : FrOk c) : ∀ q ∈ frAt (osBodyA c), q.2 ≠ [] := fun q hq h ↦ by
  have := hok.2.1 q hq
  rw [h] at this
  simp at this

theorem osFr_eq (hok : FrOk c) : osFr c = (frAt (osBodyA c)).map fun q ↦ (q.1, q.2.headD default) :=
  frAt_addrS (frOk_ne hok)

theorem osFr_length (hok : FrOk c) : (osFr c).length = 3 * c.yrLevel := by
  rw [osFr_eq hok, List.length_map, hok.1]

theorem osFrI_getElem (hok : FrOk c) (cert : FnId → V → ℕ) (f : FnId) (fp : ℕ) {j : ℕ}
    (hj : j < (frAt (osBodyA c)).length) :
    osFrI cert c f fp j = fp + cert f ((frAt (osBodyA c))[j].2.headD default) := by
  unfold osFrI
  rw [osFr_eq hok, List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hj), List.getElem_map]

theorem frame_mem_blockAtoms {a : Atom} : ∀ {ss : List Stmt}, Stmt.atom a ∈ ss → a ∈ Lift.blockAtoms ss
  | [], h => by cases h
  | s :: ss, h => by
    rw [Lift.blockAtoms, List.mem_append]
    rcases List.mem_cons.mp h with rfl | h
    · exact Or.inl (by simp [Lift.stmtAtoms])
    · exact Or.inr (frame_mem_blockAtoms h)

/-- A frame run of the body, among the function's atoms. -/
theorem frAt_blockAtoms {fn : Fn} (hb : fn.body = osBody c) {q : V × List V} (hq : q ∈ frAt (osBodyA c)) :
    Atom.frameAddr q.1 q.2 ∈ Lift.blockAtoms fn.body :=
  frame_mem_blockAtoms (by rw [hb, osBody_eq]; exact List.mem_append_left _ (frAt_mem hq))

/-- **The frame runs lie in the frame.** -/
theorem osFrL_within {fs : FnId → ℕ} {cert : FnId → V → ℕ} (hrf : Lift.RunsFit fs cert) {f : FnId} {fn : Fn}
    (hfind : coreProgram.find? f = some fn) (hb : fn.body = osBody c) (hok : FrOk c) (Sp : OsSpD) (fp : ℕ) :
    Within (osFrL cert c f Sp fp) fp (fs f) := by
  intro q hq
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
  have hjl : j < (frAt (osBodyA c)).length := by rw [hok.1]; exact List.mem_range.mp hj
  have hqm := List.getElem_mem hjl
  have hlen := hok.2.1 _ hqm
  obtain ⟨r, rs, hr⟩ := List.exists_cons_of_ne_nil (frOk_ne hok _ hqm)
  have hfit := hrf f fn hfind _ r rs (by rw [← hr]; exact frAt_blockAtoms hb hqm)
  rw [hr, List.length_cons] at hlen
  rw [osFrI_getElem hok cert f fp hjl, hr]
  simp only [List.headD_cons, cellsList, List.length_cons, List.length_nil]
  omega

/-- Two lists of a list whose concatenation has no duplicate share no element. -/
theorem nodup_flatten_apart {α : Type} {L : List (List α)} (h : L.flatten.Nodup) {i j : ℕ} (hij : i < j)
    (hj : j < L.length) {x : α} (hi : x ∈ L[i]) (hj' : x ∈ L[j]) : False :=
  List.pairwise_iff_getElem.mp (List.nodup_flatten.mp h).2 i j (by omega) hj hij hi hj'

/-- **The frame runs are disjoint**, their cells at distinct values. -/
theorem osFrL_disj {cert : FnId → V → ℕ} (hinj : RunsInj cert) {f : FnId} {fn : Fn}
    (hfind : coreProgram.find? f = some fn) (hb : fn.body = osBody c) (hok : FrOk c) (Sp : OsSpD) (fp : ℕ) :
    DisjL (osFrL cert c f Sp fp) := by
  unfold DisjL osFrL
  rw [List.pairwise_map]
  refine List.Pairwise.imp_of_mem (fun {i j} hi hj hij ↦ ?_) List.pairwise_lt_range
  have hil : i < (frAt (osBodyA c)).length := by rw [hok.1]; exact List.mem_range.mp hi
  have hjl : j < (frAt (osBodyA c)).length := by rw [hok.1]; exact List.mem_range.mp hj
  have hqi := List.getElem_mem hil
  have hqj := List.getElem_mem hjl
  obtain ⟨r, rs, hr⟩ := List.exists_cons_of_ne_nil (frOk_ne hok _ hqi)
  obtain ⟨r', rs', hr'⟩ := List.exists_cons_of_ne_nil (frOk_ne hok _ hqj)
  have hli := hok.2.1 _ hqi
  have hlj := hok.2.1 _ hqj
  rw [hr, List.length_cons] at hli
  rw [hr', List.length_cons] at hlj
  have hmi : Atom.frameAddr (frAt (osBodyA c))[i].1 (r :: rs) ∈ Lift.blockAtoms fn.body := by rw [← hr]; exact frAt_blockAtoms hb hqi
  have hmj : Atom.frameAddr (frAt (osBodyA c))[j].1 (r' :: rs') ∈ Lift.blockAtoms fn.body := by
    rw [← hr']; exact frAt_blockAtoms hb hqj
  have hnd : ((frAt (osBodyA c)).map Prod.snd).flatten.Nodup := hok.2.2
  have hapart : ∀ (k : ℕ) (hk : k < (r :: rs).length) (k' : ℕ) (hk' : k' < (r' :: rs').length),
      cert f r + k = cert f r' + k' → False := fun k hk k' hk' he ↦ by
    have hx := hinj f fn hfind _ r rs _ r' rs' hmi hmj k hk k' hk' he
    refine nodup_flatten_apart hnd hij (by rw [List.length_map]; exact hjl)
      (x := (r :: rs)[k]) (by rw [List.getElem_map, hr]; exact List.getElem_mem hk) ?_
    rw [hx, List.getElem_map, hr']
    exact List.getElem_mem hk'
  rw [osFrI_getElem hok cert f fp hil, osFrI_getElem hok cert f fp hjl, hr, hr']
  simp only [List.headD_cons, cellsList, List.length_cons, List.length_nil]
  by_contra hcon
  rcases Nat.le_total (cert f r) (cert f r') with hle | hle
  · exact hapart (cert f r' - cert f r) (by simp only [List.length_cons]; omega) 0 (by simp) (by omega)
  · exact hapart 0 (by simp) (cert f r - cert f r') (by simp only [List.length_cons]; omega) (by omega)

/-- **The frame runs are the body's runs**, at their frame cells. -/
theorem osFrL_runs {cert : FnId → V → ℕ} {f : FnId} (hok : FrOk c) (Sp : OsSpD) (fp : ℕ) :
    ∀ i, RegionL (osFrL cert c f Sp fp) i →
      ∃ q ∈ (osBodyA c).filterMap Stmt.runS, fp + cert f q.1 ≤ i ∧ i < fp + cert f q.1 + q.2 := by
  rintro i ⟨q, hq, h1, h2⟩
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
  have hjl : j < (frAt (osBodyA c)).length := by rw [hok.1]; exact List.mem_range.mp hj
  have hqm := List.getElem_mem hjl
  have hlen := hok.2.1 _ hqm
  rw [osFrI_getElem hok cert f fp hjl] at h1 h2
  refine ⟨_, by rw [frAt_runS (frOk_ne hok)]; exact List.mem_map_of_mem hqm, h1, ?_⟩
  simp only [cellsList, List.length_cons, List.length_nil] at h2
  dsimp only
  omega

/-! ## The frame addresses -/

/-- **The body's frame addresses at the pointers of an arm placed at `fp`** name their runs' frame cells. -/
theorem osAddr_of {cert : FnId → V → ℕ} {f : FnId} {Sp : OsSpD} {fp : ℕ} {Pk : OsKidPtrs} {σ : Val}
    (hok : FrOk c) (h : OsAddrA c (Sp.withP (osPtrsOf cert c f fp Pk)) σ) :
    ∀ q ∈ (osBodyA c).filterMap Main.Stmt.addrS, σ q.1 = ofK (addressOfIndex (fp + cert f q.2)) := by
  have hlen := osFr_length hok
  intro q hq
  change q ∈ osFr c at hq
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq
  have hg : (osFr c).getD j default = (osFr c)[j] := List.getD_eq_getElem _ _ hj
  rw [← hg]
  obtain ⟨hmid, hR⟩ := h
  rw [hlen] at hj
  obtain ⟨l, r, hr, rfl⟩ : ∃ l r, r < 3 ∧ j = 3 * l + r := ⟨j / 3, j % 3, Nat.mod_lt _ (by omega), by omega⟩
  interval_cases r
  · exact (hmid l (by omega)).1
  · exact (hmid l (by omega)).2
  · have := hR (l + 1) (by omega) (by omega)
    rw [show 3 * (l + 1) - 1 = 3 * l + 2 by omega] at this
    refine this.trans ?_
    unfold osARA
    split_ifs with hy
    · show osFrP cert c f fp (3 * c.yrLevel - 1) = _
      rw [← hy, show 3 * (l + 1) - 1 = 3 * l + 2 by omega]
      rfl
    · show (if l + 1 = 0 then Sp.fs0 else osFrP cert c f fp (3 * (l + 1) - 1)) = _
      rw [ite_eq_right (by omega), show 3 * (l + 1) - 1 = 3 * l + 2 by omega]
      rfl

end
end LeanVM.Guest.B1
