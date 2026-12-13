/-
  Guest.Functions.Place.ArmShape

  The shape of an arm of `open_stacked` at the merged template: its decided facts, its frames by name, its callees'
  predicates' lists and the arguments it passes them.
-/

module

public import Guest.Functions.Place.ArmSpec
import Guest.Functions.Place.ArmDataBody0
import Guest.Functions.Place.ArmDataBody1
import Guest.Functions.Place.ArmDataBody2
import Guest.Functions.Place.ArmDataBody3
import Guest.Functions.Place.ArmDataLv0
import Guest.Functions.Place.ArmDataLv1
public import Guest.Functions.Place.ArmLay
public import Guest.Data.NameStrings
import Guest.StmtsAppend
import Guest.Functions.Whir.Flatness
import Guest.Value.Bits
import Mathlib.Data.List.GetD
import Mathlib.Tactic.IntervalCases

/-!
# The arms' decided facts

`armBody_ok`, `armLv_ok`: `BodyOk` and `LvFacts` (`ArmDataDefs`) at every arm `m < 11` and rate
`ri < 4`, from the kernel's checks, one per arm, in modules of their own (`ArmDataBody{k}`,
`ArmDataLv{k}`): one check of all the arms at once holds too much memory, and in one module they
run one after another.
-/

namespace LeanVM.Guest.Functions.Arm

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Guest.Functions LeanVM.Guest.Functions.Whir

@[expose] public section

/-- **Every arm's body has its decided facts at every rate** (a kernel check per arm: all at once
hold too much memory). -/
theorem armBody_ok {m : ℕ} (ri : ℕ) (hm : m < 11) : BodyOk (osCfgR m ri) := by
  rw [bodyOk_rate]
  interval_cases m
  exacts [armBody_0, armBody_1, armBody_2, armBody_3, armBody_4, armBody_5, armBody_6, armBody_7,
    armBody_8, armBody_9, armBody_10]

theorem armLv_all : ∀ m < 11, ∀ ri < 4, ∀ l < (osCfgR m ri).levels.length, LvFacts (osCfgR m ri) l := by
  intro m hm
  interval_cases m
  exacts [armLv_0, armLv_1, armLv_2, armLv_3, armLv_4, armLv_5, armLv_6, armLv_7, armLv_8, armLv_9,
    armLv_10]

/-- **Every arm's levels have their decided facts at every rate.** -/
theorem armLv_ok {m ri : ℕ} (hm : m < 11) (hri : ri < 4) :
    ∀ l < (osCfgR m ri).levels.length, LvFacts (osCfgR m ri) l :=
  armLv_all m hm ri hri

/-- **Every arm's positions fit before the queries' windows' pointers, at every rate.** -/
theorem armPos_ok : ∀ m < 11, ∀ ri < 4, osPosTotal (osCfgR m ri) ≤ qWins := by decide +kernel

end
end LeanVM.Guest.Functions.Arm

/-!
# The arm's frames and callees' predicates

* `lrAtO_of_D`: `level_residual`'s placed statement at no bound.
* `mem_lvK_B`, `mem_osLevels`, `lvPre_sub_body`, `named_of_plain`, `mem_resFrames`, `mem_finFrames`, `tl_sub_body`:
  the arm's frames by name; `selOk_body`, `selName_rate`: the body selected at the rate.
* `lvTs_length`, `lvTs_imp`, `lvTs_forall₂`, `kidsT_mono`: callees' trees of stronger predicates satisfy weaker ones;
  `armTsR_congr`, `armTsR_xt`, `armTsR_total`: `armTsR` at any valuation, within a bound `armXT` and its name's
  bound of words.
* `NamesOk`, `namesOk_all`, `asg_free`: the arms' callees' ids apart; `arm_argsOk`: the arm passes every callee the
  arguments `osArgsOk` asks.
-/

namespace LeanVM.Guest.Functions.Arm

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Guest.Functions LeanVM.Guest.Functions.Whir
open LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier hiding Layout
open LeanVM.Guest.Functions.Main (Layout MemL RegionL)
open Common.Parameters

@[expose] public section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ} {κ : ℕ}

theorem lrAtO_of_D {name : FnId} {cols nhs hbits : ℕ} (h : LrAtD fs cert κ name cols nhs hbits) :
    LrAtO fs cert κ name cols nhs hbits none :=
  fun q hq1 hq2 Lin P BD HS M D p fo hsv h1 h2 hF h3 ↦
    (h q hq1 (lt_of_le_of_lt hq2 (by decide)) Lin P BD HS M D p fo hsv h1 h2 hF h3).toO

theorem mkCall_f' (σ : Val) (x : Option V × FnId × List V × List V) :
    (Main.mkCall σ x).f = x.2.1 := by
  obtain ⟨cv, f, a, r⟩ := x
  cases cv <;> rfl

/-- A level's frames after its positions: `is_zero`'s, then its `level_queries`'. -/
theorem mem_lvK_B {σ : Val} {c : OsCfg} {lvl : ℕ} {lv : OsLv} {s : OsSt} {c' : Call}
    (h : c' ∈ (lvK σ c lvl lv s).B) :
    c'.f = fn_idx% «is_zero» ∨ c' = Main.mkCall σ (none, selName σ c lvl (osQueriesName c lvl),
      (osQCallOf c lvl lv (osPreQ c lvl lv s)).1, (osQCallOf c lvl lv (osPreQ c lvl lv s)).2) := by
  simp only [lvK, List.mem_append, List.mem_map, List.mem_singleton] at h
  rcases h with ⟨x, hx, rfl⟩ | h
  · left
    rw [mkCall_f']
    exact lvIzF_f hx
  · exact Or.inr h

theorem osSizesL_length {c : OsCfg} (h : c.yrLevel ≤ c.levels.length) :
    (osSizesL c).length = 19 + c.yrLevel := by
  simp [osSizesL, Nat.min_eq_left h]
  omega

theorem osSizesL_hi {c : OsCfg} (h : c.yrLevel ≤ c.levels.length) (j : ℕ) :
    (osSizesL c).getD (11 + c.yrLevel + j) 0 =
      [c.yrLen + (c.levels.getD c.yrLevel default).folds, yrLogCap, pointCap, pointCap,
        c.levels.length * ligColsCap, c.levels.length, c.levels.length, 2 * c.levels.length].getD j 0 := by
  unfold osSizesL
  dsimp only
  rw [List.getD_append_right _ _ _ _ (by simp [Nat.min_eq_left h]; omega)]
  congr 1
  simp [Nat.min_eq_left h]
  omega

/-- A level's statements are the body's. -/
theorem mem_osLevels (c : OsCfg) : ∀ (lvl : ℕ) (lvs : List OsLv) (s0 : OsSt) (i : ℕ)
    (hi : i < lvs.length) (s : Stmt),
    s ∈ (osLevel c (lvl + i) lvs[i] (osLevels c lvl (lvs.take i) s0).2).1 →
      s ∈ (osLevels c lvl lvs s0).1
  | _, [], _, _, hi, _, _ => absurd hi (by simp)
  | lvl, lv :: rest, s0, 0, _, s, h => by
    have e : (osLevels c lvl (lv :: rest) s0).1 = (osLevel c lvl lv s0).1 ++
        (osLevels c (lvl + 1) rest (osLevel c lvl lv s0).2).1 := rfl
    rw [e]
    exact List.mem_append_left _ h
  | lvl, lv :: rest, s0, i + 1, hi, s, h => by
    have e : (osLevels c lvl (lv :: rest) s0).1 = (osLevel c lvl lv s0).1 ++
        (osLevels c (lvl + 1) rest (osLevel c lvl lv s0).2).1 := rfl
    rw [e]
    refine List.mem_append_right _ (mem_osLevels c (lvl + 1) rest _ i (by simpa using hi) s ?_)
    rw [show lvl + 1 + i = lvl + (i + 1) by omega]
    exact h

theorem lvPre_sub_body {c : OsCfg} {l : ℕ} (hl : l < c.levels.length) {s : Stmt}
    (h : s ∈ lvPre c l (osLvA c l) (osLvSt c l)) : s ∈ osBodyPre c := by
  have h1 : s ∈ (osLevel c (0 + l) c.levels[l] (osLevels c 0 (c.levels.take l) (osHead c).2).2).1 := by
    rw [Nat.zero_add, levels_getElem_eq hl, osLevel_split]
    exact List.mem_append_left _ h
  have h2 := mem_osLevels c 0 c.levels (osHead c).2 l hl s h1
  unfold osBodyPre
  exact List.mem_append_left _ h2

/-- A named statement's frame names a callee of `osKindOf`. -/
theorem named_of_plain {c : OsCfg} (hB : (osBodyPre c).all bodyOkS = true) {σ : Val}
    {pre : List Stmt} (hsub : ∀ s ∈ pre, s ∈ osBodyPre c) {c' : Call}
    (hc : c' ∈ (pre.filterMap Main.Stmt.callS).map (Main.mkCall σ)) :
    ∃ K, osKindOf c'.f = some K := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
  obtain ⟨s, hs, hsx⟩ := List.mem_filterMap.mp hx
  have hok := bodyOkS_call (List.all_eq_true.mp hB s (hsub s hs)) hsx
  rw [mkCall_f']
  exact Option.isSome_iff_exists.mp hok

/-- The residual frames, each at its level: `is_zero`'s, the calls of `level_residual` and
`level_residual_slow`. -/
theorem mem_resFrames (c : OsCfg) (rts : List (List ℕ)) (tch ich bd ls la : ℕ) :
    ∀ (lvl : ℕ) (lvs : List OsLv) (mats : List OsMat) (k : ℕ) (x : Option V × FnId × List V × List V),
      x ∈ resFrames c rts tch ich bd ls la lvl lvs mats k → x.2.1 = fn_idx% «is_zero» ∨ ∃ j < lvs.length,
        x = (none, osResidualName (lvs.getD j default),
          ((osResCallsL c rts tch ich bd ls la lvl lvs mats k).getD j ([], [])).1,
          ((osResCallsL c rts tch ich bd ls la lvl lvs mats k).getD j ([], [])).2) ∨
        x = (none, osSlowName c (lvs.getD j default),
          ((osSlowCallsL c rts tch ich bd ls la lvl lvs mats k).getD j ([], [])).1,
          ((osSlowCallsL c rts tch ich bd ls la lvl lvs mats k).getD j ([], [])).2)
  | _, [], _, _, x, h => by simp [resFrames] at h
  | lvl, lv :: rest, mats, k, x, h => by
    rw [resFrames, List.mem_append] at h
    rcases h with h | h
    · unfold resFrames1 at h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl
      · exact Or.inr ⟨0, by simp, Or.inl (by simp [osResCallsL])⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨0, by simp, Or.inr (by simp [osSlowCallsL])⟩
    · rcases mem_resFrames c rts tch ich bd ls la (lvl + 1) rest _ _ x h with h | ⟨j, hj, h⟩
      · exact Or.inl h
      refine Or.inr ⟨j + 1, by simp; omega, ?_⟩
      simp only [osResCallsL, osSlowCallsL, List.getD_cons_succ] at h ⊢
      exact h

/-- **The finish's frames**: `fold_final_msg`, `is_zero`'s, then non-final level `j`'s calls of
`level_residual` and `level_residual_slow`. -/
theorem mem_finFrames {σ : Val} {c : OsCfg} {x : Option V × FnId × List V × List V}
    (h : x ∈ finFrames σ c) :
    x = (none, foldFinalMsgName c.yrLog,
        [.n (osFmsg c), .n (osTail c (osLevels c 0 c.levels (osHead c).2).2).2.2],
        [.n (osTail c (osLevels c 0 c.levels (osHead c).2).2).2.1.k]) ∨ x.2.1 = fn_idx% «is_zero» ∨
      ∃ j < (c.levels.take c.yrLevel).length, x = (none, osResidualName (osLvA c j),
        ((osLrCalls c).getD j ([], [])).1, ((osLrCalls c).getD j ([], [])).2) ∨
        x = (none, osSlowName c (osLvA c j), ((osSlowCalls c).getD j ([], [])).1,
          ((osSlowCalls c).getD j ([], [])).2) := by
  unfold finFrames at h
  dsimp only at h
  rw [osFinishA_callSF, List.mem_cons] at h
  rcases h with rfl | h
  · exact Or.inl rfl
  dsimp only at h
  rw [List.mem_append] at h
  rcases h with h | h
  · exact Or.inr (Or.inl (osBases_callSF σ c _ _ _ _ 0 _ _ x h))
  · rcases mem_resFrames c _ _ _ _ _ _ 0 _ _ _ x h with h | ⟨j, hj, h⟩
    · exact Or.inr (Or.inl h)
    · refine Or.inr (Or.inr ⟨j, hj, ?_⟩)
      have hj' : j < c.yrLevel := by simp at hj; omega
      simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hj', ↓reduceIte] at h
      exact h

theorem tl_sub_body {c : OsCfg} {s : Stmt} (h : s ∈ osTlA c) : s ∈ osBodyPre c := by
  unfold osBodyPre
  exact List.mem_append_right _ h

/-- **The body's statements are selected at the rate**: atoms, calls, the rate's dispatches and
`match`es of quiet arms, four arms each. -/
theorem selOk_body {c : OsCfg} {ri : ℕ} (hri : ri < 4)
    (hB : (osBodyA c).all (fun s ↦ bodyOkS s || isLrCall s) = true) :
    (osBodyA c).all (SelOk osRate ri 4) = true := by
  refine List.all_eq_true.mpr fun s hs ↦ ?_
  have hf := List.all_eq_true.mp (osBodyA_flat c) s hs
  have hb := List.all_eq_true.mp hB s hs
  match s, hf, hb with
  | .atom _, _, _ => rfl
  | .call .., _, _ => rfl
  | .callIf .., _, _ => rfl
  | .dispatch x fs' a r, _, hb =>
    have hb' : bodyOkS (.dispatch x fs' a r) = true := by simpa [isLrCall] using hb
    obtain ⟨rfl, h4⟩ := bodyOkS_dispatch hb'
    simp [SelOk, selIs, h4, hri]
  | .match_ x arms, _, hb =>
    have hb' : bodyOkS (.match_ x arms) = true := by simpa [isLrCall] using hb
    obtain ⟨rfl, h4, hq⟩ := bodyOkS_match hb'
    simp [SelOk, selIs, h4, hq, hri]

/-- **Callees' trees by level don't depend on the valuation**, only on how many frames each level sets up. -/
theorem lvTs_osLvKOf (TA TS TB : ℕ → Reader → Tree → Prop)
    (rd : Reader) (σ σ' : Val)
    (c : OsCfg) : ∀ (l : ℕ) (lvs : List OsLv) (st : OsSt),
      lvTs TA TS TB rd l (osLvKOf σ' c l lvs st) = lvTs TA TS TB rd l (osLvKOf σ c l lvs st)
  | _, [], _ => rfl
  | l, lv :: rest, st => by
    simp only [osLvKOf, lvTs, lvK, List.map_map, List.map_append, List.map_cons, List.map_nil, Function.comp_def]
    rw [lvTs_osLvKOf TA TS TB rd σ σ' c (l + 1) rest]

theorem filterMap_callSF_length (σ σ' : Val) (l : List Stmt) :
    (l.filterMap (Stmt.callSF σ')).length = (l.filterMap (Stmt.callSF σ)).length := by
  have h : ∀ s : Stmt, (Stmt.callSF σ' s).isSome = (Stmt.callSF σ s).isSome := fun s ↦ by cases s <;> rfl
  simp only [List.length_filterMap_eq_countP, h]

/-- **A dispatch on the rate's selector `g^ri`** enters the rate's row's callee. -/
theorem selName_rate {σ : Val} {m ri : ℕ} (hri : ri < 4)
    (hR : σ (.n osRate) = ofK (addressOfIndex ri)) (l : ℕ) (f : OsLv → FnId) :
    selName σ (osCfgR m ri) l f = f (osLvA (osCfgR m ri) l) := by
  have h4 : ri < ((osCfgR m ri).lvAt l).length := by rw [osCfgR_lvAt_length]; exact hri
  unfold selName
  rw [hR, logG_spec (by omega), List.getD_eq_getElem _ _ (by simpa using h4), List.getElem_map,
    ← List.getD_eq_getElem _ default h4, osCfgR_lvAt_getD l hri]

theorem lvTs_length (TA TS TB : ℕ → Reader → Tree → Prop)
    (rd : Reader) :
    ∀ (l : ℕ) (ks : List OsLvK), (lvTs TA TS TB rd l ks).length = (ks.flatMap OsLvK.calls).length
  | _, [] => rfl
  | l, k :: ks => by
    simp only [lvTs, List.flatMap_cons, OsLvK.calls, List.length_append, List.length_map, List.length_cons,
      lvTs_length TA TS TB rd (l + 1) ks]

/-- **Every predicate of `lvTs` implies `X`** when each of its three does. -/
theorem lvTs_imp {TA TS TB : ℕ → Reader → Tree → Prop}
    {rd : Reader} {X : Tree → Prop}
    (hA : ∀ l t, TA l rd t → X t) (hS : ∀ l t, TS l rd t → X t) (hB : ∀ l t, TB l rd t → X t) :
    ∀ (l : ℕ) (ks : List OsLvK), ∀ T ∈ lvTs TA TS TB rd l ks, ∀ t, T t → X t
  | _, [] => fun _ h' => by simp [lvTs] at h'
  | l, k :: ks => fun T hT t => by
    simp only [lvTs, List.mem_append, List.mem_map, List.mem_cons] at hT
    rcases hT with (⟨_, -, rfl⟩ | rfl | ⟨_, -, rfl⟩) | hT
    · exact hA l t
    · exact hS l t
    · exact hB l t
    · exact lvTs_imp hA hS hB (l + 1) ks T hT t

/-- **Callees' trees satisfying stronger predicates satisfy weaker ones.** -/
theorem kidsT_mono : ∀ {cs : List Call} {Ts Ts' : List (Tree → Prop)} {ks : List Tree},
    List.Forall₂ (fun T T' : Tree → Prop ↦ ∀ t, T t → T' t) Ts Ts' → KidsT cs Ts ks → KidsT cs Ts' ks
  | [], _, _, _, _, _ => trivial
  | _ :: _, _, _, [], .nil, _ => trivial
  | _ :: _, _, _, _ :: _, .nil, _ => trivial
  | _ :: _, _, _, [], .cons _ _, _ => trivial
  | _ :: _, _, _, _ :: _, .cons h hs, ⟨h1, h2⟩ => ⟨fun ht ↦ h _ (h1 ht), kidsT_mono hs h2⟩

theorem forall₂_map_same {α : Type} {R : (Tree → Prop) → (Tree → Prop) → Prop} {f g : α → Tree → Prop} :
    ∀ (l : List α), (∀ x ∈ l, R (f x) (g x)) → List.Forall₂ R (l.map f) (l.map g)
  | [], _ => .nil
  | x :: l, h => .cons (h x List.mem_cons_self) (forall₂_map_same l fun y hy ↦ h y (List.mem_cons_of_mem _ hy))

theorem forall₂_range' {α : Type} {R : (Tree → Prop) → (Tree → Prop) → Prop} {f : ℕ → Tree → Prop}
    {g : α → Tree → Prop} : ∀ (l : List α) (j0 : ℕ), (∀ j x, R (f j) (g x)) →
      List.Forall₂ R ((List.range' j0 l.length).map f) (l.map g)
  | [], _, _ => .nil
  | x :: l, j0, h => .cons (h j0 x) (forall₂_range' l (j0 + 1) h)

/-- **`lvTs` at stronger predicates is pointwise stronger.** -/
theorem lvTs_forall₂ {TA TA' TS TS' TB TB' : ℕ → Reader → Tree → Prop} {rd : Reader}
    (hA : ∀ l t, TA l rd t → TA' l rd t) (hS : ∀ l t, TS l rd t → TS' l rd t) (hB : ∀ l t, TB l rd t → TB' l rd t) :
    ∀ (l : ℕ) (ks : List OsLvK), List.Forall₂ (fun T T' : Tree → Prop ↦ ∀ t, T t → T' t)
      (lvTs TA TS TB rd l ks) (lvTs TA' TS' TB' rd l ks)
  | _, [] => .nil
  | l, k :: ks => by
    simp only [lvTs]
    exact List.rel_append (List.rel_append (forall₂_map_same _ fun _ _ ↦ hA l)
      (.cons (hS l) (forall₂_map_same _ fun _ _ ↦ hB l))) (lvTs_forall₂ hA hS hB (l + 1) ks)

/-- **`armTsR` doesn't depend on the valuation.** -/
theorem armTsR_congr {Bd : Option (FnId → ℕ)} {c : OsCfg} {args : List E} {cur tabs : E} {xs : List E}
    {tgt inn res : E} {pt pt1 : List E} (H : OsHonestA c args cur tabs xs tgt inn res pt pt1) (σ σ' : Val)
    (rd : Reader) : armTsR (fs := fs) Bd H σ' rd = armTsR (fs := fs) Bd H σ rd := by
  have e : (armRest σ' c).length = (armRest σ c).length := by
    simp only [armRest, finFrames, List.length_append, List.length_map, filterMap_callSF_length σ σ']
  unfold armTsR
  rw [lvTs_osLvKOf _ _ _ rd σ σ' c 0 c.levels (osHead c).2, e]

/-- **Within a bound, the arm's callees' trees satisfy `armXT`.** -/
theorem armTs_xt {Bk : FnId → ℕ} {c : OsCfg} {args : List E} {cur tabs : E} {xs : List E} {tgt inn res : E}
    {pt pt1 : List E} (H : OsHonestA c args cur tabs xs tgt inn res pt pt1) (σ : Val) (rd : Reader) :
    ∀ T ∈ armTsR (fs := fs) (some Bk) H σ rd, ∀ t, T t → armXT rd t := by
  intro T hT t ht
  rcases List.mem_append.mp hT with hT | hT
  · obtain ⟨_, -, rfl⟩ := List.mem_map.mp hT
    exact (ht Bk rfl).1
  rcases List.mem_append.mp hT with hT | hT
  · exact lvTs_imp (fun _ _ h ↦ (h Bk rfl).1) (fun _ _ h ↦ (h Bk rfl).1) (fun _ _ h ↦ (h Bk rfl).1.2) 0 _ T hT t ht
  · obtain ⟨_, -, rfl⟩ := List.mem_map.mp hT
    exact (ht Bk rfl).1

/-- **Within a bound, each of the arm's callees' trees has at most its name's bound of words.** -/
theorem armTs_total {Bk : FnId → ℕ} {c : OsCfg} {args : List E} {cur tabs : E} {xs : List E} {tgt inn res : E}
    {pt pt1 : List E} (H : OsHonestA c args cur tabs xs tgt inn res pt pt1) (σ : Val) (rd : Reader) :
    ∀ T ∈ armTsR (fs := fs) (some Bk) H σ rd, ∀ t, T t → t.total fs ≤ Bk t.name := by
  intro T hT t ht
  rcases List.mem_append.mp hT with hT | hT
  · obtain ⟨_, -, rfl⟩ := List.mem_map.mp hT
    exact (ht Bk rfl).2
  rcases List.mem_append.mp hT with hT | hT
  · exact lvTs_imp (X := fun t ↦ t.total fs ≤ Bk t.name) (fun _ _ h ↦ (h Bk rfl).2) (fun _ _ h ↦ (h Bk rfl).2)
      (fun _ _ h ↦ (h Bk rfl).2) 0 _ T hT t ht
  · obtain ⟨_, -, rfl⟩ := List.mem_map.mp hT
    exact (ht Bk rfl).2

/-- **Arm `m`'s callees' ids**: a `level_residual` specialization is no `level_positions` one, a
`level_residual_slow` specialization neither, and none of them is a named callee or a `level_queries` specialization. -/
def NamesOk (m : ℕ) : Prop :=
  (∀ f ∈ osResNames m, f ∉ osPosNames m) ∧
  (∀ f ∈ osSlowNames m, f ∉ osPosNames m ∧ f ∉ osResNames m) ∧
  ∀ f ∈ osPosNames m ++ osResNames m ++ osSlowNames m,
    f ∉ osKindTable.map (·.1) ∧ f ∉ lqTable.map (·.1)

/-- `f` is not among `l`, by raw comparisons and the list's recursor (`ListK.anyK`). -/
noncomputable def notInB (l : List FnId) (f : FnId) : Bool := !ListK.anyK l (Nat.beq f)

theorem notIn_of {l : List FnId} {f : FnId} (h : notInB l f = true) : f ∉ l := fun hf ↦ by
  simp only [notInB, ListK.anyK_eq, Bool.not_eq_true', List.any_eq_false] at h
  exact h f hf (Nat.beq_refl f)

/-- `NamesOk` by raw comparisons, for the kernel (`namesOk_of`). -/
noncomputable def namesOkB (m : ℕ) : Bool :=
  (osResNames m).all (notInB (osPosNames m)) &&
    (osSlowNames m).all (fun f ↦ notInB (osPosNames m) f && notInB (osResNames m) f) &&
    (osPosNames m ++ osResNames m ++ osSlowNames m).all fun f ↦
      notInB (osKindTable.map (·.1)) f && notInB (lqTable.map (·.1)) f

theorem namesOk_of {m : ℕ} (h : namesOkB m = true) : NamesOk m := by
  simp only [namesOkB, Bool.and_eq_true, List.all_eq_true] at h
  exact ⟨fun f hf ↦ notIn_of (h.1.1 f hf), fun f hf ↦ ⟨notIn_of (h.1.2 f hf).1, notIn_of (h.1.2 f hf).2⟩,
    fun f hf ↦ ⟨notIn_of (h.2 f hf).1, notIn_of (h.2 f hf).2⟩⟩

/-- `assert_small_g_power` is none of arm `m`'s `level_positions`, `level_residual` and `level_residual_slow`
specializations, by raw comparisons. -/
private noncomputable def asgFreeB (m : ℕ) : Bool :=
  notInB (osPosNames m) fn_idx% «assert_small_g_power» && notInB (osResNames m) fn_idx% «assert_small_g_power» &&
    notInB (osSlowNames m) fn_idx% «assert_small_g_power»

/-- Both checks of every arm, decided together: they read the same names. -/
private theorem arms_namesB : (List.range osArms).all (fun m ↦ namesOkB m && asgFreeB m) = true := by
  decide +kernel

private theorem arm_namesB {m : ℕ} (hm : m < osArms) : namesOkB m = true ∧ asgFreeB m = true :=
  Bool.and_eq_true_iff.mp (List.all_eq_true.mp arms_namesB m (List.mem_range.mpr hm))

theorem namesOk_all : ∀ m < osArms, NamesOk m := fun _ hm ↦ namesOk_of (arm_namesB hm).1

/-- **`assert_small_g_power` is no `level_positions`, `level_residual` or `level_residual_slow` specialization**, by
the kernel over each arm's names. -/
theorem asg_free : ∀ m < osArms, fn_idx% «assert_small_g_power» ∉ osPosNames m ∧
    fn_idx% «assert_small_g_power» ∉ osResNames m ∧ fn_idx% «assert_small_g_power» ∉ osSlowNames m := fun _ hm ↦ by
  have h := (arm_namesB hm).2
  simp only [asgFreeB, Bool.and_eq_true] at h
  exact ⟨notIn_of h.1.1, notIn_of h.1.2, notIn_of h.2⟩

/-- A named callee or a `level_queries` specialization is no `level_positions`, `level_residual` or
`level_residual_slow` one. -/
theorem NamesOk.free {m : ℕ} (h : NamesOk m) {f : FnId}
    (hk : (osKindOf f).isSome = true ∨ f ∈ lqTable.map Prod.fst) :
    f ∉ osPosNames m ∧ f ∉ osResNames m ∧ f ∉ osSlowNames m := by
  have key : f ∉ osPosNames m ++ osResNames m ++ osSlowNames m := fun hf ↦ by
    obtain ⟨h1, h2⟩ := h.2.2 f hf
    rcases hk with hk | hk
    · obtain ⟨K, hK⟩ := Option.isSome_iff_exists.mp hk
      exact h1 (List.mem_map.mpr ⟨(f, K), os_mem_of_lookup _ hK, rfl⟩)
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hk
      exact h2 (List.mem_map.mpr ⟨e, he, rfl⟩)
  simpa only [List.mem_append, not_or, and_assoc] using key

/-- `osArgsOk` at a `level_positions` specialization, a `level_residual` one, a `level_residual_slow` one, and
at any other callee. -/
theorem osArgsOk_pos {m : ℕ} {f : FnId} {a : List E} (h : f ∈ osPosNames m)
    (h' : ∃ r < ligNRates, ∃ l < osNLevels m, f = osPositionsName (osLvR m r l) ∧
      a.getD 4 0 = ofK (addressOfIndex (osLvR m r l).squeezes)) : osArgsOk m f a := by
  simp only [osArgsOk, h, ↓reduceIte]
  exact h'

theorem osArgsOk_res {m : ℕ} {f : FnId} {a : List E} (h1 : f ∉ osPosNames m) (h : f ∈ osResNames m)
    (h' : ∃ r < ligNRates, ∃ l < (osCfg m).yrLevel, f = osResidualName (osLvR m 0 l) ∧
      a.getD 4 0 = ofK (addressOfIndex ((osLvR m r l).queries / resBatch)) ∧
      a.getD 5 0 = ofK (addressOfIndex ((osLvR m r l).queries % resBatch))) : osArgsOk m f a := by
  simp only [osArgsOk, h1, h, ↓reduceIte]
  exact h'

theorem osArgsOk_slow {m : ℕ} {f : FnId} {a : List E} (h1 : f ∉ osPosNames m) (h2 : f ∉ osResNames m)
    (h : f ∈ osSlowNames m)
    (h' : ∃ r < ligNRates, ∃ l < (osCfg m).yrLevel, f = osSlowName (osCfg m) (osLvR m 0 l) ∧
      a.getD 5 0 = ofK (addressOfIndex ((osLvR m r l).queries / resBatch)) ∧
      a.getD 6 0 = ofK (addressOfIndex ((osLvR m r l).queries % resBatch))) : osArgsOk m f a := by
  simp only [osArgsOk, h1, h2, h, ↓reduceIte]
  exact h'

theorem osArgsOk_free {m : ℕ} {f : FnId} {a : List E} (h1 : f ∉ osPosNames m) (h2 : f ∉ osResNames m)
    (h3 : f ∉ osSlowNames m) : osArgsOk m f a := by
  simp only [osArgsOk, h1, h2, h3, ↓reduceIte]

/-- **The arm passes every callee the arguments `osArgsOk` asks**, at a valuation on the rate's selector with the
helpers' dispatches at their honest values: `level_positions` its squeezes, the residuals their batches. -/
theorem arm_argsOk {m ri : ℕ} (hm : m < 11) (hri : ri < 4) {σ : Val}
    (hR : σ (.n osRate) = ofK (addressOfIndex ri)) {b0 : ℕ} {tabs : E} {own : List (List E)}
    {D : ℕ → OsLvData} {z : ℕ} (hHV : OsHelperVals (osCfgR m ri) b0 tabs own D z σ) :
    ∀ c' ∈ ((osBodyA (osCfgR m ri)).filterMap (Stmt.callSF σ)).map (Main.mkCall σ),
      osArgsOk m c'.f (c'.args.map σ) := by
  intro c' hc'
  obtain ⟨-, hB, hffm, -, hyr⟩ := armBody_ok ri hm
  have hLv : ∀ l < (osCfgR m ri).levels.length, LvFacts (osCfgR m ri) l := armLv_ok hm hri
  have hN := namesOk_all m hm
  have hlen : (osCfgR m ri).levels.length = osNLevels m := osCfgR_levels_length m ri
  have hrow : ∀ l < (osCfgR m ri).levels.length, osLvA (osCfgR m ri) l = osLvR m ri l :=
    fun l hl ↦ (osLvR_eq_getD (hlen ▸ hl)).symm
  have hyrm : (osCfgR m ri).yrLevel = (osCfg m).yrLevel := rfl
  -- a callee that is no specialization of the positions or the residuals is asked nothing
  have hfree : ∀ f, (f ∉ osPosNames m ∧ f ∉ osResNames m ∧ f ∉ osSlowNames m) → ∀ a, osArgsOk m f a :=
    fun f h a ↦ osArgsOk_free h.1 h.2.1 h.2.2
  have hkind : ∀ f K, osKindOf f = some K → ∀ a, osArgsOk m f a := fun f K hK ↦
    hfree f (hN.free (Or.inl (by rw [hK]; rfl)))
  rw [osBodyA_calls] at hc'
  rcases List.mem_append.mp hc' with hc' | hc'
  · -- the head's two `assert_small_g_power`
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc'
    simp only [headFrames, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> exact hfree _ (asg_free m hm) _
  rcases List.mem_append.mp hc' with hc' | hc'
  · -- a level's frames
    obtain ⟨k, hk, hck⟩ := List.mem_flatMap.mp hc'
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hk
    have hi' : i < (osCfgR m ri).levels.length := osLvKOf_length σ (osCfgR m ri) 0 (osCfgR m ri).levels (osHead (osCfgR m ri)).2 ▸ hi
    have hk' : (osLvKOf σ (osCfgR m ri) 0 (osCfgR m ri).levels (osHead (osCfgR m ri)).2)[i] = lvK σ (osCfgR m ri) i (osLvA (osCfgR m ri) i) (osLvSt (osCfgR m ri) i) := by
      have e := osLvKOf_get σ (osCfgR m ri) 0 (osCfgR m ri).levels (osHead (osCfgR m ri)).2 i hi'
      rw [Nat.zero_add, levels_getElem_eq hi'] at e
      exact e
    rw [hk'] at hck
    rcases List.mem_append.mp hck with hA | hsB
    · obtain ⟨K, hK⟩ := named_of_plain hB (fun s hs ↦ lvPre_sub_body hi' hs) hA
      exact hkind _ K hK _
    rcases List.mem_cons.mp hsB with rfl | hBm
    · -- `level_positions`, its squeezes at argument `4`
      show osArgsOk m (selName σ (osCfgR m ri) i osPositionsName) ((osLpCallOf (osCfgR m ri) i).1.map σ)
      have hmem : osPositionsName (osLvA (osCfgR m ri) i) ∈ osPosNames m := by
        rw [hrow i hi']
        exact List.mem_flatMap.mpr ⟨ri, List.mem_range.mpr (by unfold ligNRates; omega),
          List.mem_map.mpr ⟨i, List.mem_range.mpr (hlen ▸ hi'), rfl⟩⟩
      rw [selName_rate hri hR, (hHV i hi').1]
      refine osArgsOk_pos hmem ⟨ri, by unfold ligNRates; omega, i, hlen ▸ hi', by rw [hrow i hi'], ?_⟩
      simp only [List.getD_cons_succ, List.getD_cons_zero]
      rw [← hrow i hi', gen_pow_eq_ofK]
    · rcases mem_lvK_B hBm with hiz | rfl
      · exact hkind _ .iz (by rw [hiz]; exact osKindOf_isZero) _
      · show osArgsOk m (selName σ (osCfgR m ri) i (osQueriesName (osCfgR m ri) i)) _
        rw [selName_rate hri hR]
        exact hfree _ (hN.free (Or.inr (List.mem_map.mpr ⟨_, (hLv i hi').2.1, rfl⟩))) _
  rcases List.mem_append.mp hc' with hc' | hc'
  · obtain ⟨K, hK⟩ := named_of_plain hB (fun s hs ↦ tl_sub_body hs) hc'
    exact hkind _ K hK _
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc'
  rcases mem_finFrames hx with rfl | hiz | ⟨j, hj, rfl | rfl⟩
  · obtain ⟨K, hK⟩ := Option.isSome_iff_exists.mp hffm
    exact hkind _ K hK _
  · exact hkind _ .iz (by rw [mkCall_f', hiz]; exact osKindOf_isZero) _
  · -- a residual, its batches at arguments `4` and `5`
    have hjy : j < (osCfgR m ri).yrLevel :=
      lt_of_lt_of_le hj (by rw [List.length_take]; exact min_le_left _ _)
    have hjl : j < (osCfgR m ri).levels.length := by omega
    show osArgsOk m (osResidualName (osLvA (osCfgR m ri) j)) (((osLrCalls (osCfgR m ri)).getD j ([], [])).1.map σ)
    have hmem : osResidualName (osLvA (osCfgR m ri) j) ∈ osResNames m := by
      rw [hrow j hjl, osResidualName_rate]
      exact List.mem_map.mpr ⟨j, List.mem_range.mpr (hyrm ▸ hjy), rfl⟩
    rw [((hHV j hjl).2.2.2.2 hjy).1]
    exact osArgsOk_res (hN.1 _ hmem) hmem ⟨ri, by unfold ligNRates; omega, j, hyrm ▸ hjy, by rw [hrow j hjl, osResidualName_rate],
      by rw [← hrow j hjl, ← gen_pow_eq_ofK]; rfl, by rw [← hrow j hjl, ← gen_pow_eq_ofK]; rfl⟩
  · -- a slow residual, its batches at arguments `5` and `6`
    have hjy : j < (osCfgR m ri).yrLevel :=
      lt_of_lt_of_le hj (by rw [List.length_take]; exact min_le_left _ _)
    have hjl : j < (osCfgR m ri).levels.length := by omega
    show osArgsOk m (osSlowName (osCfgR m ri) (osLvA (osCfgR m ri) j)) (((osSlowCalls (osCfgR m ri)).getD j ([], [])).1.map σ)
    have hname : osSlowName (osCfgR m ri) (osLvA (osCfgR m ri) j) = osSlowName (osCfg m) (osLvR m 0 j) := by
      rw [hrow j hjl]
      rfl
    have hmem : osSlowName (osCfgR m ri) (osLvA (osCfgR m ri) j) ∈ osSlowNames m := by
      rw [hname]
      exact List.mem_map.mpr ⟨j, List.mem_range.mpr (hyrm ▸ hjy), rfl⟩
    obtain ⟨hp, hr⟩ := hN.2.1 _ hmem
    rw [((hHV j hjl).2.2.2.2 hjy).2.2.1]
    exact osArgsOk_slow hp hr hmem ⟨ri, by unfold ligNRates; omega, j, hyrm ▸ hjy, hname,
      by rw [← hrow j hjl, ← gen_pow_eq_ofK]; rfl, by rw [← hrow j hjl, ← gen_pow_eq_ofK]; rfl⟩

end
end LeanVM.Guest.Functions.Arm
