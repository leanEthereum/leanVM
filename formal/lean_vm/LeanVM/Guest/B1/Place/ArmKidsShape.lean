/-
  LeanVM.Guest.B1.Place.ArmKidsShape

  `open_stacked`'s callees with demands against the body's calls: their predicates and their bound.
-/

module

public import LeanVM.Guest.B1.Place.ArmKidsMem
import Mathlib.Data.List.GetD

/-!
# The arm's callees against the body

* `CallOk`, `body_calls`: at a valuation on the rate's selector the body's frames are entered, of their kinds' callees,
  arguments' and returns' counts, kind by kind (`osKidKs`), part by part (`head_calls`, `levels_calls`, `tail_calls`,
  `fin_calls`).
* `arm_kidsTs`: the callees' predicates are `armTsR`'s; `arm_kidsBound`: the callees within the arm's bound.
-/

namespace LeanVM.Guest.B1.Arm

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Guest.B1 LeanVM.Guest.B1.Whir
open LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier hiding Layout
open LeanVM.Guest.B1.Main (Layout MemL RegionL)

@[expose] public section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ} {κ : ℕ}

/-! ## The body's frames by kind -/

/-- A call's returns' count. -/
def OsKidK.nr : OsKidK → ℕ
  | .asg _ => 0
  | .rnd _ _ | .om _ | .otr _ => 4
  | .lq _ => 3
  | .res _ => 2
  | _ => 1

/-- **A frame of kind `K`**: entered, of `K`'s callee, with its arguments' and returns' counts. -/
def CallOk (c : OsCfg) (c' : Call) (K : OsKidK) : Prop :=
  c'.taken = true ∧ c'.f = K.f c ∧ c'.args.length = K.sig.2 ∧ c'.rets.length = K.nr

theorem callOk_mk {c : OsCfg} {σ : Val} {f : FnId} {a r : List V} {K : OsKidK} (hf : f = K.f c)
    (ha : a.length = K.sig.2) (hr : r.length = K.nr) : CallOk c (Main.mkCall σ (none, f, a, r)) K :=
  ⟨rfl, hf, ha, hr⟩

theorem forall₂_of_all {α β : Type} {R : α → β → Prop} : ∀ {l : List α} {k : List β}, l.length = k.length →
    (∀ x ∈ l, ∀ y ∈ k, R x y) → List.Forall₂ R l k
  | [], [], _, _ => .nil
  | x :: l, y :: k, hl, h => .cons (h x List.mem_cons_self y List.mem_cons_self)
      (forall₂_of_all (by simpa using hl) fun x' hx y' hy ↦ h x' (List.mem_cons_of_mem _ hx) y' (List.mem_cons_of_mem _ hy))
  | [], _ :: _, hl, _ | _ :: _, [], hl, _ => by simp at hl

/-- **`plain_round` frames are of the kinds `Ks`**, as many. -/
theorem plainRounds_calls (σ : Val) (c : OsCfg) {xs : List (Option V × FnId × List V × List V)} {Ks : List OsKidK}
    (hl : xs.length = Ks.length) (hK : ∀ K ∈ Ks, K.f c = fn_idx% «plain_round» ∧ K.sig.2 = 3 ∧ K.nr = 4)
    (hx : ∀ x ∈ xs, x.1 = none ∧ x.2.1 = fn_idx% «plain_round» ∧ x.2.2.1.length = 3 ∧ x.2.2.2.length = 4) :
    List.Forall₂ (CallOk c) (xs.map (Main.mkCall σ)) Ks := by
  refine forall₂_of_all (by simp [hl]) fun x hx' K hK' ↦ ?_
  obtain ⟨x, hxm, rfl⟩ := List.mem_map.mp hx'
  obtain ⟨h1, h2, h3, h4⟩ := hx x hxm
  obtain ⟨hf, hs, hn⟩ := hK K hK'
  obtain ⟨cv, f, a, r⟩ := x
  simp only at h1 h2 h3 h4
  subst h1 h2
  exact callOk_mk hf.symm (h3.trans hs.symm) (h4.trans hn.symm)

theorem osRates_callS (c : OsCfg) (l : ℕ) (s : OsSt) : (osRates c l s).1.filterMap Main.Stmt.callS = [] := by
  unfold osRates
  dsimp only
  rw [List.filterMap_append, callS_atoms (osPad_atoms _ _)]
  rfl

/-- The frames before a level's positions: its rounds', then its message's. -/
theorem lvPre_callS (c : OsCfg) (l : ℕ) (lv : OsLv) (s : OsSt) :
    (lvPre c l lv s).filterMap Main.Stmt.callS =
      (osRounds c lv.foldsOff lv.folds (osRates c l s).2).1.filterMap Main.Stmt.callS ++
      (if l = c.yrLevel then (osFinalMsg c (osRounds c lv.foldsOff lv.folds (osRates c l s).2).2).1
        else (osCommit c l lv (osRounds c lv.foldsOff lv.folds (osRates c l s).2).2).1).filterMap
        Main.Stmt.callS := by
  have hq : ∀ t, (osQGrind t).1.filterMap Main.Stmt.callS = [] := fun t ↦ callS_atoms (gcInlineT_atoms _ _ _ _)
  unfold lvPre
  dsimp only
  rw [List.filterMap_append, List.filterMap_append, List.filterMap_append, osRates_callS, hq, List.nil_append,
    List.append_nil]
  split_ifs <;> rfl

theorem commit_callS (c : OsCfg) (lvl : ℕ) (lv : OsLv) (s : OsSt) : ∃ a r : List V,
    (osCommit c lvl lv s).1.filterMap Main.Stmt.callS = [(none, spfName lv.logCols, a, r)] ∧
    a.length = 3 ∧ r.length = 1 := by
  have hk : ∀ cb co tag y, (osPackTop cb co tag y).filterMap Main.Stmt.callS = [] := fun _ _ _ _ ↦ rfl
  have hs : ∀ p b, (stLoadT p b).filterMap Main.Stmt.callS = [] := fun _ _ ↦ rfl
  unfold osCommit
  dsimp only
  simp only [List.filterMap_append, callS_atoms (osStIn_atoms _ _ _), callS_atoms (osPad_atoms _ _),
    callS_atoms (osMatS_atoms _ _ _ _), hk, hs, List.nil_append]
  exact ⟨_, _, rfl, rfl, rfl⟩

theorem finalMsg_callS (c : OsCfg) (s : OsSt) : ∃ a r : List V,
    (osFinalMsg c s).1.filterMap Main.Stmt.callS = [(none, omName (c.yrLen, 1), a, r)] ∧
    a.length = 3 ∧ r.length = 4 := by
  unfold osFinalMsg
  dsimp only
  simp only [List.filterMap_append, callS_atoms (osCurS_atoms _), callS_atoms (osPtr_atoms _), List.nil_append]
  exact ⟨_, _, rfl, rfl, by simp [osRun]⟩

/-- A level's frames before its positions: its rounds' `plain_round`, then `opening_message` (final) or
`squeeze_point_from`. -/
theorem lvK_A (σ : Val) (c : OsCfg) (l : ℕ) (s : OsSt) :
    List.Forall₂ (CallOk c) (lvK σ c l (osLvA c l) s).A
      ((List.range (osLvA c l).folds).map (.rnd l) ++ if l = c.yrLevel then [.om l] else [.spf l]) := by
  obtain ⟨hn, hx⟩ := osTailRounds_callS (osFch c) (osLvA c l).folds (osLvA c l).foldsOff (osRates c l s).2
  simp only [lvK]
  rw [lvPre_callS, List.map_append, osRounds_eq]
  refine List.rel_append (plainRounds_calls σ c (by rw [hn, List.length_map, List.length_range])
    (fun K hK ↦ ?_) hx) ?_
  · obtain ⟨j, -, rfl⟩ := List.mem_map.mp hK
    exact ⟨rfl, rfl, rfl⟩
  split_ifs with h
  · obtain ⟨a, r, e, ha, hr⟩ := finalMsg_callS c (osTailRounds (osFch c) (osLvA c l).foldsOff (osLvA c l).folds
      (osRates c l s).2).2
    rw [e, List.map_cons, List.map_nil]
    exact .cons (callOk_mk rfl ha hr) .nil
  · obtain ⟨a, r, e, ha, hr⟩ := commit_callS c l (osLvA c l) (osTailRounds (osFch c) (osLvA c l).foldsOff
      (osLvA c l).folds (osRates c l s).2).2
    rw [e, List.map_cons, List.map_nil]
    exact .cons (callOk_mk rfl ha hr) .nil

theorem lvK_B_length (σ : Val) (c : OsCfg) (l : ℕ) (lv : OsLv) (s : OsSt) :
    (lvK σ c l lv s).B.length = if l = c.yrLevel then 1 else 2 := by
  simp only [lvK, List.length_append, List.length_map, List.length_singleton]
  unfold lvIzF
  split_ifs <;> rfl

/-- A level's `level_positions` frame. -/
theorem lvK_sq {σ : Val} {m ri : ℕ} (hri : ri < 4) (hR : σ (.n osRate) = ofK (addressOfIndex ri)) (l : ℕ)
    (s : OsSt) : CallOk (osCfgR m ri) (lvK σ (osCfgR m ri) l (osLvA (osCfgR m ri) l) s).sq (.lp l) := by
  simp only [lvK]
  exact callOk_mk (selName_rate hri hR l osPositionsName) (by simp [osPosCall, OsKidK.sig])
    (by simp [osPosCall, OsKidK.nr])

/-- A level's frames after its positions: at a non-final level `is_zero` of `λ`, then `level_queries`. -/
theorem lvK_B {σ : Val} {m ri : ℕ} (hri : ri < 4) (hR : σ (.n osRate) = ofK (addressOfIndex ri)) (l : ℕ)
    (s : OsSt) :
    List.Forall₂ (CallOk (osCfgR m ri)) (lvK σ (osCfgR m ri) l (osLvA (osCfgR m ri) l) s).B
      (if l = (osCfgR m ri).yrLevel then [.lq l] else [.izl l, .lq l]) := by
  have hq := callOk_mk (σ := σ) (K := .lq l) (selName_rate hri hR l (osQueriesName (osCfgR m ri) l))
    (a := (osQCallOf (osCfgR m ri) l (osLvA (osCfgR m ri) l)
      (osPreQ (osCfgR m ri) l (osLvA (osCfgR m ri) l) s)).1)
    (r := (osQCallOf (osCfgR m ri) l (osLvA (osCfgR m ri) l)
      (osPreQ (osCfgR m ri) l (osLvA (osCfgR m ri) l) s)).2)
    (by simp [osQCallOf, OsKidK.sig]) (by simp [osQCallOf, osRun, OsKidK.nr])
  simp only [lvK]
  unfold lvIzF
  split_ifs with h
  · simp only [List.map_nil, List.nil_append]
    exact .cons hq .nil
  · simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append]
    exact .cons (callOk_mk rfl rfl rfl) (.cons hq .nil)

/-- **A level's frames are its kinds'.** -/
theorem lvK_calls {σ : Val} {m ri : ℕ} (hri : ri < 4) (hR : σ (.n osRate) = ofK (addressOfIndex ri)) (l : ℕ)
    (s : OsSt) :
    List.Forall₂ (CallOk (osCfgR m ri)) (lvK σ (osCfgR m ri) l (osLvA (osCfgR m ri) l) s).calls
      (osLvKs (osCfgR m ri) l) := by
  have hA := lvK_A σ (osCfgR m ri) l s
  have hS := lvK_sq (m := m) hri hR l s
  have hB := lvK_B (m := m) hri hR l s
  have h := List.rel_append hA (.cons hS hB)
  simp only [OsLvK.calls, osLvKs]
  split_ifs at hA hB h ⊢ <;> simpa only [List.append_assoc, List.singleton_append] using h

/-- **The levels' frames are their kinds'.** -/
theorem levels_calls {σ : Val} {m ri : ℕ} (hri : ri < 4) (hR : σ (.n osRate) = ofK (addressOfIndex ri)) :
    ∀ (lvs : List OsLv) (lvl : ℕ) (s : OsSt), (∀ i (h : i < lvs.length), lvs[i] = osLvA (osCfgR m ri) (lvl + i)) →
      List.Forall₂ (CallOk (osCfgR m ri)) ((osLvKOf σ (osCfgR m ri) lvl lvs s).flatMap OsLvK.calls)
        ((List.range' lvl lvs.length).flatMap (osLvKs (osCfgR m ri)))
  | [], _, _, _ => .nil
  | lv :: rest, lvl, s, h => by
    have h0 : lv = osLvA (osCfgR m ri) lvl := by
      have := h 0 (by simp)
      rwa [List.getElem_cons_zero, Nat.add_zero] at this
    subst h0
    simp only [osLvKOf, List.flatMap_cons, List.length_cons, List.range'_succ]
    exact List.rel_append (lvK_calls hri hR lvl s) (levels_calls hri hR rest (lvl + 1) _ fun i hi ↦ by
      rw [show lvl + 1 + i = lvl + (i + 1) by omega]
      have := h (i + 1) (by simp; omega)
      rwa [List.getElem_cons_succ] at this)

theorem head_calls (σ : Val) (c : OsCfg) :
    List.Forall₂ (CallOk c) ((headFrames c).map (Main.mkCall σ)) [.asg 0, .asg 1] :=
  .cons (callOk_mk rfl rfl rfl) (.cons (callOk_mk rfl rfl rfl) .nil)

/-- **The closing rounds' frames are their kinds'.** -/
theorem tail_calls (σ : Val) (c : OsCfg) :
    List.Forall₂ (CallOk c) (((osTlA c).filterMap Main.Stmt.callS).map (Main.mkCall σ))
      ((List.range c.yrLog).map .otr) := by
  obtain ⟨hl, hx⟩ := osTlA_callS c
  refine plainRounds_calls σ c (by simp [hl]) (fun K hK ↦ ?_) hx
  obtain ⟨j, -, rfl⟩ := List.mem_map.mp hK
  exact ⟨rfl, rfl, rfl⟩

theorem bases_calls (σ : Val) (c : OsCfg) (tch bd ls la : ℕ) : ∀ lvl lvs k,
    List.Forall₂ (CallOk c) (((osBases c tch bd ls la lvl lvs k).1.filterMap (Stmt.callSF σ)).map (Main.mkCall σ))
      ((List.range' lvl lvs.length).map .izb)
  | _, [], _ => by simp [osBases]
  | lvl, lv :: rest, k => by
    have e : (osBases c tch bd ls la lvl (lv :: rest) k).1 = (osBasisLv c tch bd ls la lvl lv k).1 ++
        (osBases c tch bd ls la (lvl + 1) rest (osBasisLv c tch bd ls la lvl lv k).2).1 := rfl
    rw [e, List.filterMap_append, List.map_append, List.length_cons, List.range'_succ, List.map_cons]
    have h1 : List.Forall₂ (CallOk c) (((osBasisLv c tch bd ls la lvl lv k).1.filterMap (Stmt.callSF σ)).map
        (Main.mkCall σ)) [OsKidK.izb lvl] := by
      unfold osBasisLv
      dsimp only
      simp only [List.filterMap_cons, List.filterMap_append, Stmt.callSF, Main.Stmt.callS,
        callSF_atoms σ _ (osAfterRow_atoms _ _ _), callSF_atoms σ _ (osBasisRow_atoms _ _ _ _ _ _),
        List.filterMap_nil, List.nil_append, List.append_nil, List.cons_append, List.map_cons, List.map_nil]
      exact .cons (callOk_mk rfl rfl rfl) .nil
    exact List.rel_append h1 (bases_calls σ c tch bd ls la (lvl + 1) rest _)

theorem res_calls (σ : Val) (c : OsCfg) (rts : List (List ℕ)) (tch ich bd ls la : ℕ) : ∀ lvl lvs mats k,
    (∀ i (h : i < lvs.length), lvs[i] = osLvA c (lvl + i)) →
    List.Forall₂ (CallOk c) ((resFrames c rts tch ich bd ls la lvl lvs mats k).map (Main.mkCall σ))
      ((List.range' lvl lvs.length).flatMap fun l ↦ [OsKidK.res l, .izr l, .slow l])
  | _, [], _, _, _ => by simp [resFrames]
  | lvl, lv :: rest, mats, k, h => by
    have h0 : lv = osLvA c lvl := by
      have := h 0 (by simp)
      rwa [List.getElem_cons_zero, Nat.add_zero] at this
    subst h0
    simp only [resFrames, List.map_append, List.length_cons, List.range'_succ, List.flatMap_cons]
    have h1 : List.Forall₂ (CallOk c) ((resFrames1 c rts tch bd lvl (osLvA c lvl) mats k).map (Main.mkCall σ))
        [OsKidK.res lvl, .izr lvl, .slow lvl] := by
      unfold resFrames1
      dsimp only
      simp only [List.map_cons, List.map_nil]
      exact .cons (callOk_mk rfl rfl (by simp [osRun, OsKidK.nr])) (.cons (callOk_mk rfl rfl rfl)
        (.cons (callOk_mk rfl (by simp [osSlowCall1, OsKidK.sig]) (by simp [osSlowCall1, osRun, OsKidK.nr])) .nil))
    exact List.rel_append h1 (res_calls σ c rts tch ich bd ls la (lvl + 1) rest _ _ fun i hi ↦ by
      rw [show lvl + 1 + i = lvl + (i + 1) by omega]
      have := h (i + 1) (by simp; omega)
      rwa [List.getElem_cons_succ] at this)

theorem bases_calls' (σ : Val) (c : OsCfg) (tch bd ls la : ℕ) (lvs : List OsLv) (k n : ℕ) (hn : lvs.length = n) :
    List.Forall₂ (CallOk c) (((osBases c tch bd ls la 0 lvs k).1.filterMap (Stmt.callSF σ)).map (Main.mkCall σ))
      ((List.range n).map .izb) := by
  subst hn
  rw [List.range_eq_range']
  exact bases_calls σ c tch bd ls la 0 lvs k

theorem res_calls' (σ : Val) (c : OsCfg) (rts : List (List ℕ)) (tch ich bd ls la : ℕ) (lvs : List OsLv)
    (mats : List OsMat) (k n : ℕ) (h : ∀ i (h : i < lvs.length), lvs[i] = osLvA c (0 + i)) (hn : lvs.length = n) :
    List.Forall₂ (CallOk c) ((resFrames c rts tch ich bd ls la 0 lvs mats k).map (Main.mkCall σ))
      ((List.range n).flatMap fun l ↦ [OsKidK.res l, .izr l, .slow l]) := by
  subst hn
  rw [List.range_eq_range']
  exact res_calls σ c rts tch ich bd ls la 0 lvs mats k h

/-- **The finish's frames are their kinds'**: `fold_final_msg`, the basis rows' `is_zero`, the residuals'. -/
theorem fin_calls (σ : Val) {c : OsCfg} (hyr : c.yrLevel ≤ c.levels.length) :
    List.Forall₂ (CallOk c) ((finFrames σ c).map (Main.mkCall σ))
      (.ffm :: ((List.range c.yrLevel).map .izb ++
        (List.range c.yrLevel).flatMap fun l ↦ [OsKidK.res l, .izr l, .slow l])) := by
  have hlen : (c.levels.take c.yrLevel).length = c.yrLevel := by simp [hyr]
  have hget : ∀ i (h : i < (c.levels.take c.yrLevel).length), (c.levels.take c.yrLevel)[i] = osLvA c (0 + i) :=
    fun i h ↦ by
      rw [List.getElem_take, Nat.zero_add]
      exact levels_getElem_eq (by simp at h; omega)
  unfold finFrames
  dsimp only
  rw [osFinishA_callSF]
  dsimp only
  rw [List.map_cons, List.map_append]
  exact .cons (callOk_mk rfl rfl rfl) (List.rel_append (bases_calls' σ c _ _ _ _ _ _ _ hlen)
    (res_calls' σ c _ _ _ _ _ _ _ _ _ _ hget hlen))

/-- An index past a list's end reads the default. -/
theorem listElementOrDefault_of_le {α : Type} : ∀ (l : List α) (n : ℕ) (d : α), l.length ≤ n →
    listElementOrDefault l n d = d
  | [], _, _, _ => rfl
  | _ :: _, 0, _, h => by simp at h
  | _ :: l, n + 1, d, h => listElementOrDefault_of_le l n d (by simpa using h)

/-- **Every arm's final level is within its levels**, past the deployed sizes too. -/
theorem yrLevel_le (m ri : ℕ) : (osCfgR m ri).yrLevel ≤ (osCfgR m ri).levels.length := by
  rw [osCfgR_levels_length]
  change lig Data.arr_LIG_YR_LEVEL m ≤ lig Data.arr_LIG_N_LEVELS m
  by_cases h : m < Data.arr_LIG_YR_LEVEL.length
  · have key : ∀ i < Data.arr_LIG_YR_LEVEL.length, lig Data.arr_LIG_YR_LEVEL i ≤ lig Data.arr_LIG_N_LEVELS i := by
      decide +kernel
    exact key m h
  · have e : lig Data.arr_LIG_YR_LEVEL m = 0 := by
      unfold lig
      rw [elemR_eq, listElementOrDefault_of_le _ _ _ (by omega)]
    rw [e]
    exact Nat.zero_le _

/-- The calls' kinds, the head's, the levels', the closing rounds' and the finish's. -/
theorem osKidKs_eq (c : OsCfg) : osKidKs c = [.asg 0, .asg 1] ++ ((List.range c.levels.length).flatMap (osLvKs c) ++
      ((List.range c.yrLog).map OsKidK.otr ++ (OsKidK.ffm :: ((List.range c.yrLevel).map OsKidK.izb ++
        (List.range c.yrLevel).flatMap fun l ↦ [OsKidK.res l, .izr l, .slow l])))) := by
  simp only [osKidKs, List.append_assoc, List.singleton_append]
  rfl

/-- The body's dispatches are on the rate's selector, four arms each. -/
theorem body_dispOk {σ : Val} {m ri : ℕ} (hm : m < 11) (hri : ri < 4)
    (hR : σ (.n osRate) = ofK (addressOfIndex ri)) : ∀ s ∈ osBodyA (osCfgR m ri), DispOk σ s := by
  obtain ⟨hBall, -⟩ := armBody_ok ri hm
  intro s hs
  match s, hs with
  | .dispatch x fs' a r, hs =>
    have hb' : bodyOkS (.dispatch x fs' a r) = true := by
      simpa [isLrCall] using List.all_eq_true.mp hBall _ hs
    obtain ⟨hx, hl4⟩ := bodyOkS_dispatch hb'
    subst hx
    exact ⟨ri, by omega, by omega, hR⟩
  | .atom _, _ => trivial
  | .call .., _ => trivial
  | .callIf .., _ => trivial
  | .ite .., _ => trivial
  | .match_ .., _ => trivial
  | .ret _, _ => trivial

/-- **The body's frames are its calls' kinds'**, at a valuation on the rate's selector. -/
theorem body_calls {σ : Val} {m ri : ℕ} (hm : m < 11) (hri : ri < 4)
    (hR : σ (.n osRate) = ofK (addressOfIndex ri)) :
    List.Forall₂ (CallOk (osCfgR m ri)) (((osBodyA (osCfgR m ri)).filterMap (Stmt.callSF σ)).map (Main.mkCall σ))
      (osKidKs (osCfgR m ri)) := by
  have hyr := arm_yr m hm ri
  have hlv := levels_calls hri hR (osCfgR m ri).levels 0 (osHead (osCfgR m ri)).2
    (fun i h ↦ by rw [Nat.zero_add]; exact levels_getElem_eq h)
  rw [← List.range_eq_range'] at hlv
  rw [osBodyA_calls, osKidKs_eq]
  exact List.rel_append (head_calls σ _) (List.rel_append hlv
    (List.rel_append (tail_calls σ _) (fin_calls σ (by omega))))

theorem forall₂_mem_right {α β : Type} {R : α → β → Prop} : ∀ {l : List α} {k : List β}, List.Forall₂ R l k →
    ∀ y ∈ k, ∃ x ∈ l, R x y
  | _, _, .nil, _, hy => absurd hy List.not_mem_nil
  | _, _, .cons h hs, y, hy => by
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨_, List.mem_cons_self, h⟩
    · obtain ⟨x, hx, hr⟩ := forall₂_mem_right hs y hy
      exact ⟨x, List.mem_cons_of_mem _ hx, hr⟩

/-- **A call kind's callee is the arm's.** -/
theorem kind_name_mem {m ri : ℕ} (hm : m < 11) (hri : ri < 4) {K : OsKidK} (hK : K ∈ osKidKs (osCfgR m ri)) :
    K.f (osCfgR m ri) ∈ osCalleeNames (osCfgR m ri) := by
  obtain ⟨c', hc', hok⟩ := forall₂_mem_right (body_calls (σ := σRate ri) hm hri rfl) K hK
  rw [← hok.2.1]
  exact osKids_names (dispOk_rate hm hri) c' hc'

theorem mem_osKidKs_asg {c : OsCfg} {i : ℕ} (hi : i < 2) : OsKidK.asg i ∈ osKidKs c := by
  unfold osKidKs
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ ?_))))
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  all_goals simp

theorem mem_osKidKs_ffm {c : OsCfg} : OsKidK.ffm ∈ osKidKs c := by
  unfold osKidKs
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _)))

theorem mem_osKidKs_izb {c : OsCfg} {l : ℕ} (hl : l < c.yrLevel) : OsKidK.izb l ∈ osKidKs c := by
  unfold osKidKs
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨l, List.mem_range.mpr hl, rfl⟩))

/-- A non-final level's residuals' kinds are the body's. -/
theorem mem_osKidKs_res {c : OsCfg} {l : ℕ} (hl : l < c.yrLevel) {K : OsKidK}
    (hK : K ∈ [OsKidK.res l, .izr l, .slow l]) : K ∈ osKidKs c := by
  unfold osKidKs
  exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨l, List.mem_range.mpr hl, hK⟩)

/-! ## The levels' calls' values -/

theorem tailCV_len : ∀ (pairs : List (E × E)) (S : KeccakState) (sp cl cur : E) (ts : List E),
    (tailCV pairs S sp cl cur ts).length = pairs.length
  | [], _, _, _, _, _ => rfl
  | _ :: rest, _, _, _, _, _ => by simp only [tailCV, List.length_cons, tailCV_len rest]

/-- The entries past a level's rounds' values. -/
theorem tailCV_append_getD {pairs : List (E × E)} {n i : ℕ} (hn : pairs.length = n) (S : KeccakState)
    (sp cl cur : E) (ts : List E) (rest : List (List E)) :
    (tailCV pairs S sp cl cur ts ++ rest).getD (n + i) [] = rest.getD i [] := by
  rw [List.getD_append_right _ _ _ _ (by rw [tailCV_len]; omega), tailCV_len, hn, Nat.add_sub_cancel_left]

theorem tailCV_append_getD_len {pairs : List (E × E)} {n : ℕ} (hn : pairs.length = n) (S : KeccakState)
    (sp cl cur : E) (ts : List E) (rest : List (List E)) :
    (tailCV pairs S sp cl cur ts ++ rest).getD n [] = rest.getD 0 [] :=
  tailCV_append_getD (i := 0) hn S sp cl cur ts rest

/-- A pointer then the ones a list maps from `0`. -/
theorem getD_cons_range_map (a : E) (g : ℕ → E) {n j : ℕ} (hj : j ≤ n) :
    (a :: (List.range n).map g).getD j 0 = if j = 0 then a else g (j - 1) := by
  cases j with
  | zero => rfl
  | succ j =>
    rw [List.getD_cons_succ, List.getD_eq_getElem _ _ (by simp; omega)]
    simp

/-- After its rounds a level's state is its rounds' fold, whatever the claim. -/
theorem rndSt_all : ∀ (pairs : List (E × E)) (S : KeccakState) (cl : E),
    (tailRun pairs S cl).2.2 = osRndStA pairs S pairs.length
  | [], _, _ => rfl
  | (c0, c2) :: rest, S, cl => by
    rw [show osRndStA ((c0, c2) :: rest) S ((c0, c2) :: rest).length = osRndStA rest (tailState S (c0, c2))
      rest.length by simp [osRndStA]]
    exact rndSt_all rest _ _

theorem midS1_cl (W : MidW) (S : KeccakState) (cl : E) : W.S1 S cl = W.S1 S 0 := by
  rw [MidW.S1, MidW.S1, rndSt_all, rndSt_all]

theorem finS1_cl (W : FinWD) (S : KeccakState) (cl : E) : W.S1 S cl = W.S1 S 0 := by
  rw [FinWD.S1, FinWD.S1, rndSt_all, rndSt_all]

theorem midS2_cl (W : MidW) (lv : OsLv) (S : KeccakState) (cl : E) : W.S2 lv S cl = W.S2 lv S 0 := by
  rw [MidW.S2, MidW.S2, MidW.S2s, MidW.S2s, midS1_cl W S cl]

theorem finS2_cl (W : FinWD) (S : KeccakState) (cl : E) : W.S2 S cl = W.S2 S 0 := by
  rw [FinWD.S2, FinWD.S2, finS1_cl W S cl]

/-- A level's helpers' data but its pointers do not read the sponge's pointers. -/
theorem osLvDA_withP (c : OsCfg) (Sp : OsSpD) (P : OsPtrs) (l : ℕ) :
    (osLvDA c (Sp.withP P) l).w0 = (osLvDA c Sp l).w0 ∧ (osLvDA c (Sp.withP P) l).S = (osLvDA c Sp l).S ∧
      (osLvDA c (Sp.withP P) l).mu = (osLvDA c Sp l).mu ∧ (osLvDA c (Sp.withP P) l).lam = (osLvDA c Sp l).lam := by
  unfold osLvDA
  simp only [osLvStA_withP]
  split_ifs <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-! ## The callees' predicates -/

theorem forall₂_self {l : List (Tree → Prop)} : List.Forall₂ (fun T T' : Tree → Prop ↦ ∀ t, T t → T' t) l l :=
  List.forall₂_same.mpr fun _ _ _ h ↦ h

/-- **The levels' callees' predicates are `lvTs`'s.** -/
theorem levels_Ts {Bk : FnId → ℕ} {c : OsCfg} {args : List E} {cur tabs : E} {xs : List E} {tgt inn res : E}
    {pt pt1 : List E} (H : OsHonestA c args cur tabs xs tgt inn res pt pt1) (σ : Val) (rd : Reader) :
    ∀ (lvs : List OsLv) (lvl : ℕ) (s : OsSt), (∀ i (h : i < lvs.length), lvs[i] = osLvA c (lvl + i)) →
      ((List.range' lvl lvs.length).flatMap (osLvKs c)).map
        (fun K ↦ K.T fs Bk H rd) =
      lvTs (lvTB fs (some Bk) fun _ ↦ armXT) (lvTB fs (some Bk) fun _ ↦ armXT)
        (lvTB fs (some Bk) fun l rd t ↦ (t.name ≠ fn_idx% «is_zero» → t.pops coreProgram rd = osLvPops H l) ∧
          armXT rd t) rd lvl (osLvKOf σ c lvl lvs s)
  | [], _, _, _ => rfl
  | lv :: rest, lvl, s, h => by
    have h0 : lv = osLvA c lvl := by
      have := h 0 (by simp)
      rwa [List.getElem_cons_zero, Nat.add_zero] at this
    subst h0
    have hA := (lvK_A σ c lvl s).length_eq
    have hB := lvK_B_length σ c lvl (osLvA c lvl) s
    simp only [osLvKOf, lvTs, List.flatMap_cons, List.length_cons, List.range'_succ, List.map_append]
    rw [levels_Ts H σ rd rest (lvl + 1) _ fun i hi ↦ by
      rw [show lvl + 1 + i = lvl + (i + 1) by omega]
      have := h (i + 1) (by simp; omega)
      rwa [List.getElem_cons_succ] at this]
    rw [List.map_const', List.map_const', hA, hB]
    congr 1
    have hr : ((List.range (osLvA c lvl).folds).map (OsKidK.rnd lvl)).map (fun K ↦ K.T fs Bk H rd) =
        List.replicate (osLvA c lvl).folds (lvTB fs (some Bk) (fun _ ↦ armXT) lvl rd) := by
      rw [List.map_map, List.eq_replicate_iff]
      exact ⟨by simp, fun b hb ↦ by obtain ⟨j, -, rfl⟩ := List.mem_map.mp hb; rfl⟩
    rw [osLvKs, List.map_append, hr, List.length_append, List.length_map, List.length_range, List.replicate_add,
      List.append_assoc]
    split_ifs <;> rfl

/-- The closing rounds' and the finish's frames, as many as their kinds. -/
theorem armRest_length (σ : Val) {c : OsCfg} (hyr : c.yrLevel ≤ c.levels.length) :
    (armRest σ c).length = ((List.range c.yrLog).map OsKidK.otr ++ (OsKidK.ffm ::
      ((List.range c.yrLevel).map OsKidK.izb ++
        (List.range c.yrLevel).flatMap fun l ↦ [OsKidK.res l, .izr l, .slow l]))).length := by
  rw [armRest, List.length_append, List.length_append, (tail_calls σ c).length_eq, (fin_calls σ hyr).length_eq]

theorem arm_kidsTs {Bk : FnId → ℕ} {m ri : ℕ} {args : List E} {cur tabs : E} {xs : List E} {tgt inn res : E}
    {pt pt1 : List E} (H : OsHonestA (osCfgR m ri) args cur tabs xs tgt inn res pt pt1) (σ : Val) (rd : Reader) :
    List.Forall₂ (fun T T' : Tree → Prop ↦ ∀ t, T t → T' t) ((osKidTs fs Bk H).map (· rd))
      (armTsR (fs := fs) (some Bk) H σ rd) := by
  have hyr := yrLevel_le m ri
  have hlv := levels_Ts (fs := fs) (Bk := Bk) H σ rd (osCfgR m ri).levels 0 (osHead (osCfgR m ri)).2
    (fun i h ↦ by rw [Nat.zero_add]; exact levels_getElem_eq h)
  rw [← List.range_eq_range'] at hlv
  have hrest : ((List.range (osCfgR m ri).yrLog).map OsKidK.otr ++ (OsKidK.ffm ::
      ((List.range (osCfgR m ri).yrLevel).map OsKidK.izb ++
        (List.range (osCfgR m ri).yrLevel).flatMap fun l ↦ [OsKidK.res l, .izr l, .slow l]))).map
      (fun K : OsKidK ↦ K.T fs Bk H rd) = (List.range' 0 (armRest σ (osCfgR m ri)).length).map
        fun _ ↦ bdT fs (some Bk) armXT rd := by
    rw [List.map_const', List.length_range', armRest_length σ hyr, ← List.map_const']
    refine List.map_congr_left fun K hK ↦ ?_
    simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.mem_flatMap,
      List.not_mem_nil, or_false] at hK
    rcases hK with ⟨j, -, rfl⟩ | rfl | ⟨l, -, rfl⟩ | ⟨l, -, rfl | rfl | rfl⟩ <;> rfl
  rw [osKidTs, List.map_map, osKidKs_eq, List.map_append, List.map_append]
  simp only [Function.comp_def]
  rw [hlv, hrest]
  exact List.rel_append forall₂_self (List.rel_append forall₂_self forall₂_self)

/-! ## The callees' bound -/

theorem kidsDBound_map {α : Type} (D : α → KidDem) (B : α → ℕ) (hD : ∀ x, (D x).taken = true) :
    ∀ l : List α, kidsDBound fs (l.map D) (l.map B) = (l.map B).sum
  | [] => rfl
  | x :: l => by simp [kidsDBound, hD, kidsDBound_map D B hD l]

theorem sum_forall₂ {α β : Type} {R : α → β → Prop} {F : α → ℕ} {G : β → ℕ} (hFG : ∀ a b, R a b → F a = G b) :
    ∀ {l : List α} {k : List β}, List.Forall₂ R l k → (l.map F).sum = (k.map G).sum
  | _, _, .nil => rfl
  | _, _, .cons h hs => by simp [hFG _ _ h, sum_forall₂ hFG hs]

/-- **The callees within the arm's bound.** -/
theorem arm_kidsBound {Bk : FnId → ℕ} {m ri : ℕ} (hm : m < 11) (hri : ri < 4) {name : FnId}
    {args : List E} {cur tabs : E} {xs : List E} {tgt inn res : E} {pt pt1 : List E}
    (H : OsHonestA (osCfgR m ri) args cur tabs xs tgt inn res pt pt1) (Lin : Layout) (fp : ℕ) :
    fs name + (osSizesL (osCfgR m ri)).sum +
        kidsDBound fs (osKidDs fs cert H name Lin fp) (osKidBs fs (osCfgR m ri) Bk) ≤
      osBos fs Bk name (osCfgR m ri) := by
  have hR : (fun _ : V ↦ ofK (addressOfIndex ri)) (.n osRate) = ofK (addressOfIndex ri) := rfl
  have hb := osKids_bound fs Bk (body_dispOk (σ := fun _ ↦ ofK (addressOfIndex ri)) hm hri hR)
  have hs := sum_forall₂ (F := fun c' : Call ↦ max (fs c'.f) (Bk c'.f))
    (G := fun K ↦ max (fs (K.f (osCfgR m ri))) (Bk (K.f (osCfgR m ri)))) (fun a b h ↦ by rw [h.2.1])
    (body_calls (σ := fun _ ↦ ofK (addressOfIndex ri)) hm hri hR)
  unfold osBos
  rw [osKidDs, osKidBs, kidsDBound_map _ _ (fun _ ↦ rfl)]
  omega

end
end LeanVM.Guest.B1.Arm
