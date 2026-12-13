/-
  Guest.Functions.Place.ArmCalls

  `open_stacked`'s frames at the merged template: level by level, then the closing rounds' and the
  finish's.
-/

module

public import Guest.Functions.Place.OsProtoSpec
public import Guest.Functions.Place.OsKids
public import Guest.Functions.Tables.FlatAt
import Guest.StmtsAppend
meta import Common.KernelRfl
public import Guest.Data.NameStrings
import Mathlib.Data.List.GetD

/-!
# `open_stacked`'s frames

The head calls `assert_small_g_power` twice (`headFrames`). A level (`Whir.osLevel`) is its rounds, its message and its query grind (`lvPre`, no dispatch),
its positions (one dispatch into `level_positions`, `osPosCall`) and the rest (`lvPost`: on a
non-final level `is_zero` of `λ`, `lvIzF`, then one dispatch into `level_queries`, `osQCallOf`).
`osLvKOf σ c`: the levels' frames as `OsLvK`s; `osLvKOf_get`: level `l`'s, at the state
`osLvSt c l`. After the levels, the closing rounds' (no dispatch), then the finish's:
`fold_final_msg`, the basis rows' `is_zero`, and per non-final level the dispatch into
`level_residual`, `is_zero` and the call of `level_residual_slow` (`resFrames`).
`osBodyA_calls`: the body's frames in that order.

`kid_mem_callees`, `kids_bound_le`: each frame of a flat block names a callee of its call
statement (`Stmt.calleesS`), within the statements' `osCallB`; `osKids_names`, `osKids_bound` for
the body.
-/

namespace LeanVM.Guest.Functions.Arm

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Guest.Functions LeanVM.Guest.Functions.Whir

@[expose] public section

/-! ## Atoms and dispatch-free blocks -/

/-- An atom. -/
def atomS : Stmt → Bool
  | .atom _ => true
  | _ => false

/-- Not a dispatch. -/
def plainS : Stmt → Bool
  | .dispatch .. => false
  | _ => true

/-- A block of atoms. -/
abbrev Atoms (l : List Stmt) : Prop := l.all atomS = true

/-- A block without dispatches. -/
abbrev Plain (l : List Stmt) : Prop := l.all plainS = true

theorem atoms_append {a b : List Stmt} (ha : Atoms a) (hb : Atoms b) : Atoms (a ++ b) := by
  simp only [Atoms, List.all_append, ha, hb, Bool.and_self]

theorem plain_append {a b : List Stmt} (ha : Plain a) (hb : Plain b) : Plain (a ++ b) := by
  simp only [Plain, List.all_append, ha, hb, Bool.and_self]

theorem atoms_cons {s : Stmt} {a : List Stmt} (hs : atomS s = true) (ha : Atoms a) :
    Atoms (s :: a) := by
  simp only [Atoms, List.all_cons, hs, ha, Bool.true_and]

theorem plain_cons {s : Stmt} {a : List Stmt} (hs : plainS s = true) (ha : Plain a) :
    Plain (s :: a) := by
  simp only [Plain, List.all_cons, hs, ha, Bool.true_and]

theorem plain_of_atoms : ∀ {l : List Stmt}, Atoms l → Plain l
  | [], _ => rfl
  | s :: l, h => by
    simp only [Atoms, List.all_cons, Bool.and_eq_true] at h
    match s, h.1 with
    | .atom _, _ => exact plain_cons rfl (plain_of_atoms h.2)

theorem callSF_atoms (σ : Val) : ∀ l : List Stmt, Atoms l → l.filterMap (Stmt.callSF σ) = []
  | [], _ => rfl
  | s :: l, h => by
    simp only [Atoms, List.all_cons, Bool.and_eq_true] at h
    match s, h.1 with
    | .atom _, _ =>
      simp only [List.filterMap_cons, Stmt.callSF, Main.Stmt.callS]
      exact callSF_atoms σ l h.2

theorem callSF_plain (σ : Val) : ∀ l : List Stmt, Plain l →
    l.filterMap (Stmt.callSF σ) = l.filterMap Main.Stmt.callS
  | [], _ => rfl
  | s :: l, h => by
    simp only [Plain, List.all_cons, Bool.and_eq_true] at h
    have ih := callSF_plain σ l h.2
    match s, h.1 with
    | .atom _, _ => simp only [List.filterMap_cons, Stmt.callSF, Main.Stmt.callS, ih]
    | .call .., _ => simp only [List.filterMap_cons, Stmt.callSF, Main.Stmt.callS, ih]
    | .callIf .., _ => simp only [List.filterMap_cons, Stmt.callSF, Main.Stmt.callS, ih]
    | .ite .., _ => simp only [List.filterMap_cons, Stmt.callSF, Main.Stmt.callS, ih]
    | .match_ .., _ => simp only [List.filterMap_cons, Stmt.callSF, Main.Stmt.callS, ih]
    | .ret _, _ => simp only [List.filterMap_cons, Stmt.callSF, Main.Stmt.callS, ih]

theorem osMatP_atoms (P : List (ℕ × ℕ × ℕ)) (m : List OsMat) (b o k : ℕ) :
    Atoms (osMatP P m b o k).1 := by
  unfold osMatP; split_ifs <;> rfl

theorem osMatS_atoms (P : List (ℕ × ℕ × ℕ)) (b o : ℕ) (s : OsSt) : Atoms (osMatS P b o s).1 :=
  osMatP_atoms _ _ _ _ _

theorem osCurS_atoms (s : OsSt) : Atoms (osCurS s).1 := by
  unfold osCurS osMat; dsimp only; split_ifs <;> rfl

theorem osHeap_atoms (e k : ℕ) : Atoms (osHeap e k) := rfl

theorem osPad_atoms (pad : Option ℕ) (k : ℕ) : Atoms (osPad pad k).1 := by
  unfold osPad; split <;> rfl

theorem osPtr_atoms (s : OsSt) : Atoms (osPtr s).1 := by
  unfold osPtr; split <;> rfl

theorem osStIn_atoms (run : Bool) (sp b : ℕ) : Atoms (osStIn run sp b) := by
  unfold osStIn; split <;> rfl

/-- `osLam`'s frame: `is_zero` of `λ`. -/
def lamIz (s : OsSt) : Option V × FnId × List V × List V :=
  (none, fn_idx% «is_zero», [.n (osLam s).2.lam], [.n ((osLam s).2.lam + 14)])

theorem osLam_callSF (σ : Val) (s : OsSt) : (osLam s).1.filterMap (Stmt.callSF σ) = [lamIz s] := by
  unfold osLam
  simp only [List.filterMap_append, callSF_atoms σ _ (osStIn_atoms _ _ _),
    callSF_atoms σ _ (osPad_atoms _ _), List.nil_append]
  rfl

theorem osHsCoefs_atoms (src dst : ℕ) (sc : ℕ → ℕ) (si di : ℕ) :
    ∀ n i k, Atoms (osHsCoefs src dst sc si di n i k).1
  | 0, _, _ => rfl
  | n + 1, i, k => by
    refine atoms_append ?_ (osHsCoefs_atoms src dst sc si di n (i + 1) _)
    unfold osHsCoef; split_ifs <;> rfl

theorem osHsMid_atoms (c : OsCfg) (lvl : ℕ) (lv : OsLv) (s : OsSt) : Atoms (osHsMid c lvl lv s).1 :=
  osHsCoefs_atoms _ _ _ _ _ _ _ _

theorem osHsFinal_atoms (c : OsCfg) (lv : OsLv) (s : OsSt) : Atoms (osHsFinal c lv s).1 :=
  atoms_append (osHeap_atoms _ _) (osHsCoefs_atoms _ _ _ _ _ _ _ _)

theorem osGlue_atoms (c : OsCfg) (lvl : ℕ) (s : OsSt) : Atoms (osGlue c lvl s).1 := rfl

theorem atoms_of_isAtom : ∀ l : List Stmt, l.all Stmt.isAtom = true → Atoms l
  | [], _ => rfl
  | s :: l, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    match s, h.1 with
    | .atom _, _ => exact atoms_cons rfl (atoms_of_isAtom l h.2)

theorem gcInlineT_atoms (b o : ℕ) (w tabs : V) : Atoms (gcInlineT b o w tabs) :=
  atoms_of_isAtom _ (renameList_isAtom _ _ (gcPre_isAtom b))

theorem osRoundCore_atoms (c : OsCfg) (b cb co claim i sp : ℕ) (run : Bool) (pad : Option ℕ) :
    Atoms (osRoundCore c b cb co claim i sp run pad) := by
  unfold osRoundCore
  refine atoms_append ?_ (atoms_append (osStIn_atoms _ _ _) (atoms_append (osPad_atoms _ _)
    (atoms_append rfl (atoms_cons rfl (atoms_append (gcInlineT_atoms _ _ _ _) rfl)))))
  simp [Atoms, atomS, List.range_succ]

theorem osRound_atoms (c : OsCfg) (i : ℕ) (s : OsSt) : Atoms (osRound c i s).1 :=
  osRoundCore_atoms _ _ _ _ _ _ _ _ _

theorem osRounds_plain (c : OsCfg) : ∀ i n s, Plain (osRounds c i n s).1
  | _, 0, _ => rfl
  | i, n + 1, _ => plain_append (plain_of_atoms (osRound_atoms _ _ _)) (osRounds_plain c (i + 1) n _)

theorem osRates_plain (c : OsCfg) (lvl : ℕ) (s : OsSt) : Plain (osRates c lvl s).1 := by
  unfold osRates
  exact plain_append (plain_of_atoms (osPad_atoms _ _)) rfl

theorem osQGrind_plain (s : OsSt) : Plain (osQGrind s).1 := plain_of_atoms (gcInlineT_atoms _ _ _ _)

theorem osFinalMsg_plain (c : OsCfg) (lv : OsLv) (s : OsSt) : Plain (osFinalMsg c lv s).1 :=
  plain_append (plain_of_atoms (osPtr_atoms _)) (plain_append (plain_of_atoms (osCurS_atoms _)) rfl)

theorem osCommit_plain (c : OsCfg) (lvl : ℕ) (lv : OsLv) (s : OsSt) : Plain (osCommit c lvl lv s).1 := by
  have h1 : ∀ t, Plain (osCurS t).1 := fun t ↦ plain_of_atoms (osCurS_atoms t)
  have h2 : ∀ P b o (t : OsSt), Plain (osMatS P b o t).1 := fun P b o t ↦
    plain_of_atoms (osMatS_atoms P b o t)
  have h4 : ∀ b o w t, Plain (gcInlineT b o w t) := fun b o w t ↦ plain_of_atoms (gcInlineT_atoms b o w t)
  have h5 : ∀ t, Plain (osPtr t).1 := fun t ↦ plain_of_atoms (osPtr_atoms t)
  have h6 : ∀ p k, Plain (osPad p k).1 := fun p k ↦ plain_of_atoms (osPad_atoms p k)
  have h7 : ∀ p b, Plain (stLoadT p b) := fun _ _ ↦ rfl
  unfold osCommit
  simp only [Plain] at h1 h2 h4 h5 h6 h7
  simp only [Plain, List.all_append, List.all_cons, List.all_nil, plainS,
    plain_of_atoms (osHeap_atoms _ _), h1, h2, h4, h5, h6, h7, osPerm, permA, Bool.and_true]

theorem osTailRounds_plain (tch : ℕ) : ∀ j n s, Plain (osTailRounds tch j n s).1
  | _, 0, _ => rfl
  | j, n + 1, _ => plain_append (plain_append (plain_of_atoms (osPtr_atoms _))
      (plain_append (plain_of_atoms (osCurS_atoms _)) rfl)) (osTailRounds_plain tch (j + 1) n _)

theorem osTail_plain (c : OsCfg) (s : OsSt) : Plain (osTail c s).1 := by
  unfold osTail
  refine plain_append (plain_of_atoms (osHeap_atoms _ _)) (plain_append (osTailRounds_plain _ _ _ _) ?_)
  simp only [Plain, List.all_flatten, List.all_map, List.all_eq_true, List.mem_range]
  intro i _
  rfl

theorem osPtBlks_atoms (c : OsCfg) (pt pt1 tch : ℕ) : ∀ i n k, Atoms (osPtBlks c pt pt1 tch i n k).1
  | _, 0, _ => rfl
  | i, n + 1, k => by
    refine atoms_append ?_ (osPtBlks_atoms c pt pt1 tch (i + 1) n _)
    unfold osPtBlk; split <;> rfl

theorem osBasisRow_atoms (bd : ℕ) : ∀ cs sc z nz k, Atoms (osBasisRow bd cs sc z nz k).1
  | [], _, _, _, _ => rfl
  | (slot, src, inv) :: rest, sc, z, nz, k => by
    refine atoms_append ?_ (osBasisRow_atoms bd rest _ _ _ _)
    unfold osBasisBlk
    dsimp only
    split_ifs <;> simp [Atoms, atomS]

theorem osAfterRow_atoms : ∀ cs prev k, Atoms (osAfterRow cs prev k).1
  | [], _, _ => rfl
  | _ :: rest, none, _ => atoms_cons rfl (osAfterRow_atoms rest _ _)
  | _ :: rest, some _, _ => atoms_cons rfl (atoms_cons rfl (osAfterRow_atoms rest _ _))

/-- The basis rows' frames are `is_zero`'s. -/
theorem osBases_callSF (σ : Val) (c : OsCfg) (tch bd ls la : ℕ) : ∀ lvl lvs k,
    ∀ x ∈ (osBases c tch bd ls la lvl lvs k).1.filterMap (Stmt.callSF σ), x.2.1 = fn_idx% «is_zero»
  | _, [], _ => by simp [osBases]
  | lvl, lv :: rest, k => fun x hx ↦ by
    have e : (osBases c tch bd ls la lvl (lv :: rest) k).1 = (osBasisLv c tch bd ls la lvl lv k).1 ++
        (osBases c tch bd ls la (lvl + 1) rest (osBasisLv c tch bd ls la lvl lv k).2).1 := rfl
    rw [e, List.filterMap_append, List.mem_append] at hx
    rcases hx with hx | hx
    · unfold osBasisLv at hx
      dsimp only at hx
      simp only [List.filterMap_cons, List.filterMap_append, Stmt.callSF, Main.Stmt.callS,
        callSF_atoms σ _ (osAfterRow_atoms _ _ _), callSF_atoms σ _ (osBasisRow_atoms _ _ _ _ _ _),
        List.filterMap_nil, List.nil_append, List.append_nil, List.cons_append, List.mem_cons,
        List.not_mem_nil, or_false] at hx
      subst hx
      rfl
    · exact osBases_callSF σ c tch bd ls la (lvl + 1) rest _ x hx

theorem osOodFacs_atoms (c : OsCfg) (sc : ℕ) : ∀ cs k, Atoms (osOodFacs c sc cs k).1
  | [], _ => rfl
  | (_, _) :: rest, k => atoms_append rfl (osOodFacs_atoms c (k + 5) rest _)

theorem osOodWeights_atoms (c : OsCfg) (tch : ℕ) :
    ∀ prevCols ol lvs acc k, Atoms (osOodWeights c tch prevCols ol lvs acc k).1
  | _, _, [], _, _ => rfl
  | _, _, _ :: rest, acc, _ => by
    refine atoms_append (atoms_cons rfl (osOodFacs_atoms _ _ _ _))
      (atoms_append ?_ (osOodWeights_atoms c tch _ _ rest _ _))
    unfold osAcc; split <;> rfl

/-! ## A level's frames -/

/-- The name a dispatch on the rate's selector over `f` enters at level `lvl`. -/
noncomputable def selName (σ : Val) (c : OsCfg) (lvl : ℕ) (f : OsLv → FnId) : FnId :=
  ((c.lvAt lvl).map f).getD (logG (σ (.n osRate))) 0

/-- A level's state at its positions. -/
def lvPosSt (c : OsCfg) (lvl : ℕ) (lv : OsLv) (s : OsSt) : OsSt :=
  let rt := osRates c lvl s
  let f := osRounds c lv.foldsOff lv.folds rt.2
  (osQGrind (if lvl = c.yrLevel then osFinalMsg c lv f.2 else osCommit c lvl lv f.2).2).2

/-- A level before its positions: its `level_rate` values, its rounds, its message, its query grind. -/
def lvPre (c : OsCfg) (lvl : ℕ) (lv : OsLv) (s : OsSt) : List Stmt :=
  let rt := osRates c lvl s
  let f := osRounds c lv.foldsOff lv.folds rt.2
  let m := if lvl = c.yrLevel then osFinalMsg c lv f.2 else osCommit c lvl lv f.2
  rt.1 ⧺ f.1 ⧺ m.1 ⧺ (osQGrind m.2).1

/-- A level after its positions. -/
def lvPost (c : OsCfg) (lvl : ℕ) (lv : OsLv) (s : OsSt) : List Stmt :=
  let sq := osPositions c lvl (lvPosSt c lvl lv s)
  let la := if lvl = c.yrLevel then (([] : List Stmt), sq.2) else osLam sq.2
  let h := if lvl = c.yrLevel then osHsFinal c lv la.2 else osHsMid c lvl lv la.2
  let q := osQueries c lvl lv h.2
  let g := if lvl = c.yrLevel then (([] : List Stmt), q.2) else osGlue c lvl q.2
  la.1 ⧺ h.1 ⧺ q.1 ⧺ g.1

theorem osLevel_split (c : OsCfg) (lvl : ℕ) (lv : OsLv) (s : OsSt) :
    (osLevel c lvl lv s).1 =
      lvPre c lvl lv s ++ ((osPositions c lvl (lvPosSt c lvl lv s)).1 ++ lvPost c lvl lv s) := by
  simp only [osLevel, lvPre, lvPost, lvPosSt, List.append_assoc]

theorem lvPre_plain (c : OsCfg) (lvl : ℕ) (lv : OsLv) (s : OsSt) : Plain (lvPre c lvl lv s) := by
  refine plain_append (plain_append (plain_append (osRates_plain _ _ _) (osRounds_plain _ _ _ _)) ?_)
    (osQGrind_plain _)
  split_ifs
  · exact osFinalMsg_plain _ _ _
  · exact osCommit_plain _ _ _ _

theorem osPositions_callSF (σ : Val) (c : OsCfg) (lvl : ℕ) (s : OsSt) :
    (osPositions c lvl s).1.filterMap (Stmt.callSF σ) =
      [(none, selName σ c lvl osPositionsName, (osPosCall s).1, (osPosCall s).2)] := by
  unfold osPositions
  simp only [List.filterMap_append, callSF_atoms σ _ (osPtr_atoms _), List.nil_append]
  rfl

theorem osQueries_callSF (σ : Val) (c : OsCfg) (lvl : ℕ) (lv : OsLv) (s : OsSt) :
    (osQueries c lvl lv s).1.filterMap (Stmt.callSF σ) =
      [(none, selName σ c lvl (osQueriesName c lvl), (osQCallOf c lvl lv s).1,
        (osQCallOf c lvl lv s).2)] := by
  have hm : ∀ P b o (t : OsSt), (osMatS P b o t).1.filterMap (Stmt.callSF σ) = [] :=
    fun P b o t ↦ callSF_atoms σ _ (osMatS_atoms P b o t)
  unfold osQueries osQCallOf
  dsimp only
  split_ifs <;>
    simp only [List.filterMap_append, hm, List.filterMap_cons, List.filterMap_nil, Stmt.callSF,
      Main.Stmt.callS, List.nil_append] <;> rfl

/-- A non-final level's `is_zero` of `λ`, after its positions. -/
def lvIzF (c : OsCfg) (lvl : ℕ) (lv : OsLv) (s : OsSt) : List (Option V × FnId × List V × List V) :=
  if lvl = c.yrLevel then [] else [lamIz (osPositions c lvl (lvPosSt c lvl lv s)).2]

theorem lvIzF_f {c : OsCfg} {lvl : ℕ} {lv : OsLv} {s : OsSt} {x : Option V × FnId × List V × List V}
    (h : x ∈ lvIzF c lvl lv s) : x.2.1 = fn_idx% «is_zero» := by
  unfold lvIzF at h
  split_ifs at h
  · simp at h
  · rw [List.mem_singleton] at h
    subst h
    rfl

theorem lvPost_callSF (σ : Val) (c : OsCfg) (lvl : ℕ) (lv : OsLv) (s : OsSt) :
    (lvPost c lvl lv s).filterMap (Stmt.callSF σ) = lvIzF c lvl lv s ++
      [(none, selName σ c lvl (osQueriesName c lvl), (osQCallOf c lvl lv (osPreQ c lvl lv s)).1,
        (osQCallOf c lvl lv (osPreQ c lvl lv s)).2)] := by
  unfold lvPost
  dsimp only
  rw [List.filterMap_append, List.filterMap_append, List.filterMap_append]
  have ha : ((if lvl = c.yrLevel then (([] : List Stmt), (osPositions c lvl (lvPosSt c lvl lv s)).2)
      else osLam (osPositions c lvl (lvPosSt c lvl lv s)).2).1).filterMap (Stmt.callSF σ) =
      lvIzF c lvl lv s := by
    unfold lvIzF
    split_ifs
    · rfl
    · exact osLam_callSF σ _
  have hg : ∀ t : OsSt, ((if lvl = c.yrLevel then (([] : List Stmt), t) else osGlue c lvl t).1).filterMap
      (Stmt.callSF σ) = [] := fun t ↦ by
    split_ifs
    · rfl
    · exact callSF_atoms σ _ (osGlue_atoms _ _ _)
  have hh : ∀ t : OsSt, ((if lvl = c.yrLevel then osHsFinal c lv t else osHsMid c lvl lv t).1).filterMap
      (Stmt.callSF σ) = [] := fun t ↦ by
    split_ifs
    · exact callSF_atoms σ _ (osHsFinal_atoms _ _ _)
    · exact callSF_atoms σ _ (osHsMid_atoms _ _ _ _)
  rw [ha, hg, hh, osQueries_callSF]
  simp only [List.append_nil]
  rfl

/-- A level's frames at the state `s`. -/
noncomputable def lvK (σ : Val) (c : OsCfg) (lvl : ℕ) (lv : OsLv) (s : OsSt) : OsLvK :=
  ⟨((lvPre c lvl lv s).filterMap Main.Stmt.callS).map (Main.mkCall σ),
    Main.mkCall σ (none, selName σ c lvl osPositionsName, (osPosCall (lvPosSt c lvl lv s)).1,
      (osPosCall (lvPosSt c lvl lv s)).2),
    (lvIzF c lvl lv s).map (Main.mkCall σ) ++ [Main.mkCall σ (none, selName σ c lvl (osQueriesName c lvl),
      (osQCallOf c lvl lv (osPreQ c lvl lv s)).1, (osQCallOf c lvl lv (osPreQ c lvl lv s)).2)]⟩

theorem osLevel_callSF (σ : Val) (c : OsCfg) (lvl : ℕ) (lv : OsLv) (s : OsSt) :
    ((osLevel c lvl lv s).1.filterMap (Stmt.callSF σ)).map (Main.mkCall σ) = (lvK σ c lvl lv s).calls := by
  rw [osLevel_split, List.filterMap_append, List.filterMap_append, callSF_plain σ _ (lvPre_plain _ _ _ _),
    osPositions_callSF, lvPost_callSF]
  simp only [List.map_append, List.map_cons, List.map_nil, lvK, OsLvK.calls, List.cons_append,
    List.nil_append]

/-- The levels' frames from level `lvl` at the state `s`. -/
noncomputable def osLvKOf (σ : Val) (c : OsCfg) : ℕ → List OsLv → OsSt → List OsLvK
  | _, [], _ => []
  | lvl, lv :: rest, s => lvK σ c lvl lv s :: osLvKOf σ c (lvl + 1) rest (osLevel c lvl lv s).2

theorem osLvKOf_length (σ : Val) (c : OsCfg) :
    ∀ (lvl : ℕ) (lvs : List OsLv) (s : OsSt), (osLvKOf σ c lvl lvs s).length = lvs.length
  | _, [], _ => rfl
  | lvl, _ :: rest, _ => by simp [osLvKOf, osLvKOf_length σ c (lvl + 1) rest]

theorem osLevels_callSF (σ : Val) (c : OsCfg) : ∀ (lvl : ℕ) (lvs : List OsLv) (s : OsSt),
    ((osLevels c lvl lvs s).1.filterMap (Stmt.callSF σ)).map (Main.mkCall σ) =
      (osLvKOf σ c lvl lvs s).flatMap OsLvK.calls
  | _, [], _ => rfl
  | lvl, lv :: rest, s => by
    have e : (osLevels c lvl (lv :: rest) s).1 = (osLevel c lvl lv s).1 ++
        (osLevels c (lvl + 1) rest (osLevel c lvl lv s).2).1 := rfl
    rw [e, List.filterMap_append, List.map_append, osLevel_callSF, osLevels_callSF σ c (lvl + 1) rest]
    rfl

/-- **Level `i`'s frames** at the state the earlier levels leave. -/
theorem osLvKOf_get (σ : Val) (c : OsCfg) : ∀ (lvl : ℕ) (lvs : List OsLv) (s : OsSt) (i : ℕ)
    (h : i < lvs.length), (osLvKOf σ c lvl lvs s)[i]'(by rw [osLvKOf_length]; exact h) =
      lvK σ c (lvl + i) lvs[i] (osLevels c lvl (lvs.take i) s).2
  | _, [], _, _, h => absurd h (by simp)
  | lvl, lv :: rest, s, 0, _ => rfl
  | lvl, lv :: rest, s, i + 1, h => by
    have := osLvKOf_get σ c (lvl + 1) rest (osLevel c lvl lv s).2 i (by simpa using h)
    simp only [osLvKOf, List.getElem_cons_succ, List.take_succ_cons, List.getElem_cons_succ] at this ⊢
    rw [this, show lvl + 1 + i = lvl + (i + 1) by omega]
    rfl

/-! ## The closing rounds and the finish -/

/-- Non-final level `lvl`'s residual frames: the call into `level_residual`, `is_zero` of its
product, the call of `level_residual_slow`. -/
def resFrames1 (c : OsCfg) (rts : List (List ℕ)) (tch bd lvl : ℕ) (lv : OsLv)
    (mats : List OsMat) (k : ℕ) : List (Option V × FnId × List V × List V) :=
  let rt := rts.getD lvl []
  let bp := osMatP c.plan mats bd (lvl * ligColsCap) (k + 1)
  let m2 := osMatsAfter c.plan mats bd (lvl * ligColsCap) (k + 1)
  let hp := osMatP c.plan m2 (osHs c) (lvl * hsStride) bp.2.2
  let j := hp.2.2
  [(none, osResidualName lv, [.n k, .n bp.2.1, .n hp.2.1, .n j, .n (rt.getD 2 0), .n (rt.getD 3 0)],
      osRun (j + 1) 2),
    (none, fn_idx% «is_zero», [.n (j + 3)], [.n (j + 4)]),
    (none, osSlowName c lv, (osSlowCall1 c rts tch bd lvl lv mats k).1, (osSlowCall1 c rts tch bd lvl lv mats k).2)]

/-- The residual frames from level `lvl`. -/
def resFrames (c : OsCfg) (rts : List (List ℕ)) (tch ich bd ls la : ℕ) :
    ℕ → List OsLv → List OsMat → ℕ → List (Option V × FnId × List V × List V)
  | _, [], _, _ => []
  | lvl, lv :: rest, mats, k =>
    resFrames1 c rts tch bd lvl lv mats k ++ resFrames c rts tch ich bd ls la (lvl + 1) rest
      (osResidual c rts tch ich bd ls la lvl lv mats k).2.1 (osResidual c rts tch ich bd ls la lvl lv mats k).2.2

theorem osResiduals_callSF (σ : Val) (c : OsCfg) (rts : List (List ℕ)) (tch ich bd ls la : ℕ) :
    ∀ (lvl : ℕ) (lvs : List OsLv) (mats : List OsMat) (k : ℕ),
    (osResiduals c rts tch ich bd ls la lvl lvs mats k).1.filterMap (Stmt.callSF σ) =
      resFrames c rts tch ich bd ls la lvl lvs mats k
  | _, [], _, _ => rfl
  | lvl, lv :: rest, mats, k => by
    have e : (osResiduals c rts tch ich bd ls la lvl (lv :: rest) mats k).1 =
        (osResidual c rts tch ich bd ls la lvl lv mats k).1 ++ (osResiduals c rts tch ich bd ls la (lvl + 1) rest
          (osResidual c rts tch ich bd ls la lvl lv mats k).2.1
          (osResidual c rts tch ich bd ls la lvl lv mats k).2.2).1 :=
      rfl
    rw [e, List.filterMap_append, osResiduals_callSF σ c rts tch ich bd ls la (lvl + 1) rest]
    have hm : ∀ P ms b o k, (osMatP P ms b o k).1.filterMap (Stmt.callSF σ) = [] :=
      fun P ms b o k ↦ callSF_atoms σ _ (osMatP_atoms P ms b o k)
    unfold osResidual
    dsimp only
    simp only [List.filterMap_append, hm, List.filterMap_cons, List.filterMap_nil, Stmt.callSF,
      Main.Stmt.callS, List.nil_append, List.cons_append]
    rfl

/-- The finish's frames: `fold_final_msg`, the basis rows' (`is_zero`'s), then the residual frames. -/
theorem osFinishA_callSF (σ : Val) (c : OsCfg) (st : OsSt) (tch : ℕ) :
    (osFinishA c st tch).1.filterMap (Stmt.callSF σ) =
      (none, foldFinalMsgName c.yrLog, [.n (osFmsg c), .n tch], [.n st.k]) ::
        (let pt := st.k + 1
         let pts := osPtBlks c pt (pt + 1) tch 0 pointCap (pt + 2)
         let bs := osBases c tch (pts.2 + 1) (pts.2 + 3) (pts.2 + 5) 0 (c.levels.take c.yrLevel)
           (pts.2 + 6)
         bs.1.filterMap (Stmt.callSF σ) ++
           resFrames c st.rts tch (bs.2 + 1) (pts.2 + 1) (pts.2 + 3) (pts.2 + 5) 0 (c.levels.take c.yrLevel)
             st.mats (bs.2 + 3)) := by
  unfold osFinishA
  dsimp only
  simp only [List.filterMap_append, List.filterMap_cons, List.filterMap_nil, Stmt.callSF,
    Main.Stmt.callS, callSF_atoms σ _ (osPtBlks_atoms _ _ _ _ _ _ _),
    callSF_atoms σ _ (osHeap_atoms _ _),
    callSF_atoms σ _ (osOodWeights_atoms _ _ _ _ _ _ _), List.nil_append,
    List.append_nil, List.cons_append]
  rw [osResiduals_callSF]

/-! ## The body's frames -/

theorem osLanes_atoms (c : OsCfg) : Atoms (osLanes c) := by
  unfold osLanes
  refine atoms_append (atoms_append rfl ?_) rfl
  simp [Atoms, atomS]

/-- The head's frames: the lane count's two `assert_small_g_power` calls. -/
def headFrames (c : OsCfg) : List (Option V × FnId × List V × List V) :=
  [(none, fn_idx% «assert_small_g_power», [.n (osRest c), .n osGSq], []),
    (none, fn_idx% «assert_small_g_power», [.n (osOver c), .n osGSq], [])]

theorem osHead_callSF (σ : Val) (c : OsCfg) :
    (osHead c).1.filterMap (Stmt.callSF σ) = headFrames c := by
  simp only [osHead, List.filterMap_append, callSF_atoms σ _ (osLanes_atoms c),
    callSF_atoms σ _ (osHeap_atoms _ _), List.nil_append]
  simp [List.filterMap_cons, osLanesChk, osCst, osLd, osMul, Stmt.callSF, Main.Stmt.callS, headFrames,
    List.range_succ]

/-- The closing rounds' statements. -/
def osTlA (c : OsCfg) : List Stmt := (osTail c (osLevels c 0 c.levels (osHead c).2).2).1

theorem callS_atoms {l : List Stmt} (h : Atoms l) : l.filterMap Main.Stmt.callS = [] :=
  (callSF_plain (fun _ ↦ 0) l (plain_of_atoms h)).symm.trans (callSF_atoms _ l h)

theorem osTailRounds_callS (tch : ℕ) : ∀ (n j : ℕ) (s : OsSt),
    ((osTailRounds tch j n s).1.filterMap Main.Stmt.callS).length = n ∧
    ∀ x ∈ (osTailRounds tch j n s).1.filterMap Main.Stmt.callS,
      x.1 = none ∧ x.2.1 = fn_idx% «opening_tail_round» ∧ x.2.2.1.length = 4 ∧ x.2.2.2.length = 4
  | 0, _, _ => ⟨rfl, fun _ h ↦ by simp [osTailRounds] at h⟩
  | n + 1, j, s => by
    have ih := osTailRounds_callS tch n (j + 1) (osTailRound tch j s).2
    have e : (osTailRound tch j s).1.filterMap Main.Stmt.callS =
        [(none, fn_idx% «opening_tail_round»,
          [.n (osPtr s).2.sp, .n (osCurS (osPtr s).2).2.1, .n s.claim, .n osTabs],
          osRun (osCurS (osPtr s).2).2.2.k 4)] := by
      unfold osTailRound
      dsimp only
      simp only [List.filterMap_append, callS_atoms (osPtr_atoms _), callS_atoms (osCurS_atoms _),
        List.nil_append]
      rfl
    simp only [osTailRounds, List.filterMap_append, e]
    refine ⟨by simp [ih.1], fun x hx ↦ ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨rfl, rfl, rfl, by simp [osRun]⟩
    · exact ih.2 x hx

/-- **The closing rounds' frames**: one `opening_tail_round` a round. -/
theorem osTlA_callS (c : OsCfg) :
    ((osTlA c).filterMap Main.Stmt.callS).length = c.yrLog ∧
    ∀ x ∈ (osTlA c).filterMap Main.Stmt.callS,
      x.1 = none ∧ x.2.1 = fn_idx% «opening_tail_round» ∧ x.2.2.1.length = 4 ∧ x.2.2.2.length = 4 := by
  have e : (osTlA c).filterMap Main.Stmt.callS = List.filterMap Main.Stmt.callS
      (osTailRounds ((osLevels c 0 c.levels (osHead c).2).2.k + 1) 0 c.yrLog
        { (osLevels c 0 c.levels (osHead c).2).2 with k := (osLevels c 0 c.levels (osHead c).2).2.k + 2 }).1 := by
    unfold osTlA osTail
    dsimp only
    rw [List.filterMap_append, List.filterMap_append, callS_atoms (osHeap_atoms _ _),
      callS_atoms (l := List.flatten _) ?_]
    · simp only [List.nil_append, List.append_nil]
    · simp only [Atoms, List.all_flatten, List.all_map, List.all_eq_true, List.mem_range]
      intro i _
      rfl
  rw [e]
  exact osTailRounds_callS _ _ _ _

/-- The finish's frames. -/
noncomputable def finFrames (σ : Val) (c : OsCfg) : List (Option V × FnId × List V × List V) :=
  let tl := osTail c (osLevels c 0 c.levels (osHead c).2).2
  (osFinishA c tl.2.1 tl.2.2).1.filterMap (Stmt.callSF σ)

/-- **The body's frames**: the head's, the levels', the closing rounds', the finish's. -/
theorem osBodyA_calls (σ : Val) (c : OsCfg) :
    ((osBodyA c).filterMap (Stmt.callSF σ)).map (Main.mkCall σ) =
      (headFrames c).map (Main.mkCall σ) ++
        ((osLvKOf σ c 0 c.levels (osHead c).2).flatMap OsLvK.calls ++
          (((osTlA c).filterMap Main.Stmt.callS).map (Main.mkCall σ) ++
            (finFrames σ c).map (Main.mkCall σ))) := by
  unfold osBodyA
  dsimp only
  rw [List.filterMap_append, List.filterMap_append, List.filterMap_append, osHead_callSF,
    List.map_append, List.map_append, List.map_append, osLevels_callSF,
    callSF_plain σ _ (osTail_plain _ _)]
  rfl

/-! ## The frames against the call statements -/

theorem dispatch_name_mem {σ : Val} {x : V} {fs : List FnId} {a r : List V}
    (h : DispOk σ (.dispatch x fs a r)) : fs.getD (logG (σ x)) 0 ∈ fs := by
  obtain ⟨j, hj, hj64, hx⟩ := h
  rw [hx, logG_spec hj64, List.getD_eq_getElem _ _ hj]
  exact List.getElem_mem hj

/-- **A frame of a flat block names a callee of its call statements.** -/
theorem kid_mem_callees {σ : Val} : ∀ {pre : List Stmt}, (∀ s ∈ pre, DispOk σ s) →
    ∀ c ∈ (pre.filterMap (Stmt.callSF σ)).map (Main.mkCall σ),
      c.f ∈ (pre.filterMap Functions.Stmt.calleesS).flatten
  | [], _, c, hc => by simp at hc
  | s :: pre, hdo, c, hc => by
    have ih := kid_mem_callees (pre := pre) (fun s' hs' ↦ hdo s' (List.mem_cons_of_mem _ hs')) c
    match s with
    | .atom _ =>
      simp only [List.filterMap_cons, Stmt.callSF, Main.Stmt.callS] at hc
      simpa [Functions.Stmt.calleesS] using ih hc
    | .ret _ =>
      simp only [List.filterMap_cons, Stmt.callSF, Main.Stmt.callS] at hc
      simpa [Functions.Stmt.calleesS] using ih hc
    | .ite .. =>
      simp only [List.filterMap_cons, Stmt.callSF, Main.Stmt.callS] at hc
      simpa [Functions.Stmt.calleesS] using ih hc
    | .match_ .. =>
      simp only [List.filterMap_cons, Stmt.callSF, Main.Stmt.callS] at hc
      simpa [Functions.Stmt.calleesS] using ih hc
    | .call f a r =>
      simp only [List.filterMap_cons, Stmt.callSF, Main.Stmt.callS, List.map_cons,
        List.mem_cons] at hc
      rcases hc with rfl | hc
      · simp [Functions.Stmt.calleesS, Main.mkCall]
      · simpa [Functions.Stmt.calleesS] using Or.inr (ih hc)
    | .callIf cv f a =>
      simp only [List.filterMap_cons, Stmt.callSF, Main.Stmt.callS, List.map_cons,
        List.mem_cons] at hc
      rcases hc with rfl | hc
      · simp [Functions.Stmt.calleesS, Main.mkCall]
      · simpa [Functions.Stmt.calleesS] using Or.inr (ih hc)
    | .dispatch x fs a r =>
      simp only [List.filterMap_cons, Stmt.callSF, List.map_cons, List.mem_cons] at hc
      rcases hc with rfl | hc
      · simp only [Functions.Stmt.calleesS, List.filterMap_cons, List.flatten_cons, List.mem_append]
        exact Or.inl (dispatch_name_mem (hdo _ (List.mem_cons_self ..)))
      · simpa [Functions.Stmt.calleesS] using Or.inr (ih hc)

/-- **A flat block's frames' bound** is at most its call statements' costliest callees'. -/
theorem kids_bound_le {σ : Val} (fs Bk : FnId → ℕ) : ∀ {pre : List Stmt}, (∀ s ∈ pre, DispOk σ s) →
    (((pre.filterMap (Stmt.callSF σ)).map (Main.mkCall σ)).map fun c ↦ max (fs c.f) (Bk c.f)).sum ≤
      ((pre.filterMap Functions.Stmt.calleesS).map (osCallB fs Bk)).sum
  | [], _ => by simp
  | s :: pre, hdo => by
    have ih := kids_bound_le fs Bk (pre := pre) fun s' hs' ↦ hdo s' (List.mem_cons_of_mem _ hs')
    match s with
    | .atom _ =>
      simp only [List.filterMap_cons, Stmt.callSF, Main.Stmt.callS, Functions.Stmt.calleesS]; exact ih
    | .ret _ =>
      simp only [List.filterMap_cons, Stmt.callSF, Main.Stmt.callS, Functions.Stmt.calleesS]; exact ih
    | .ite .. =>
      simp only [List.filterMap_cons, Stmt.callSF, Main.Stmt.callS, Functions.Stmt.calleesS]; exact ih
    | .match_ .. =>
      simp only [List.filterMap_cons, Stmt.callSF, Main.Stmt.callS, Functions.Stmt.calleesS]; exact ih
    | .call f a r =>
      simp only [List.filterMap_cons, Stmt.callSF, Main.Stmt.callS, Functions.Stmt.calleesS, List.map_cons,
        List.sum_cons, Main.mkCall]
      exact Nat.add_le_add (le_osCallB (List.mem_singleton_self f)) ih
    | .callIf cv f a =>
      simp only [List.filterMap_cons, Stmt.callSF, Main.Stmt.callS, Functions.Stmt.calleesS, List.map_cons,
        List.sum_cons, Main.mkCall]
      exact Nat.add_le_add (le_osCallB (List.mem_singleton_self f)) ih
    | .dispatch x fs' a r =>
      simp only [List.filterMap_cons, Stmt.callSF, Functions.Stmt.calleesS, List.map_cons, List.sum_cons,
        Main.mkCall]
      exact Nat.add_le_add (le_osCallB (dispatch_name_mem (hdo _ (List.mem_cons_self ..)))) ih

theorem osBody_calleesS (c : OsCfg) :
    (osBody c).filterMap Functions.Stmt.calleesS = (osBodyA c).filterMap Functions.Stmt.calleesS := by
  rw [osBody_eq, List.filterMap_append]
  simp [Functions.Stmt.calleesS]

/-- **`open_stacked`'s frames name its callees.** -/
theorem osKids_names {σ : Val} {c : OsCfg} (hdo : ∀ s ∈ osBodyA c, DispOk σ s) :
    ∀ c' ∈ ((osBodyA c).filterMap (Stmt.callSF σ)).map (Main.mkCall σ), c'.f ∈ osCalleeNames c :=
  fun c' hc' ↦ by
    unfold osCalleeNames osCallees
    rw [osBody_calleesS]
    exact kid_mem_callees hdo c' hc'

/-- **`open_stacked`'s frames within its calls' bound.** -/
theorem osKids_bound {σ : Val} {c : OsCfg} (fs Bk : FnId → ℕ) (hdo : ∀ s ∈ osBodyA c, DispOk σ s) :
    ((((osBodyA c).filterMap (Stmt.callSF σ)).map (Main.mkCall σ)).map
      fun c' ↦ max (fs c'.f) (Bk c'.f)).sum ≤ osKidsB fs Bk c := by
  unfold osKidsB osCallees
  rw [osBody_calleesS]
  exact kids_bound_le fs Bk hdo

end
end LeanVM.Guest.Functions.Arm
