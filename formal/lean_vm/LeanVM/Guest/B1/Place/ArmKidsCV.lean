/-
  LeanVM.Guest.B1.Place.ArmKidsCV

  `open_stacked`'s body's calls at their honest values are its callees with demands.
-/

module

public import LeanVM.Guest.B1.Place.ArmKidsShape
import Mathlib.Data.List.GetD

/-!
# The arm's calls' values

* `callVars_pair`: a call statement's values are its selector, its arguments and its returns.
* `osCVA_kinds`, `osCVA_lenOk`: the body's calls' values are `osKV`'s, kind by kind, of their kinds' counts.
* `osKVAt_causal`: a call's values read the pointers of the calls up to it, its arguments those before it.
* `arm_kidsMatch`: at a valuation running the body at the callees' pointers, the body's calls are the callees with
  demands (`CallsMatch`), their values `osCVA`'s.
-/

namespace LeanVM.Guest.B1.Arm

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Guest.B1 LeanVM.Guest.B1.Whir
open LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier hiding Layout
open LeanVM.Guest.B1.Main (Layout MemL RegionL)

@[expose] public section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ} {κ : ℕ}

/-! ## Lists -/

theorem map_getD_eq {α β : Type} (L : List β) (d : β) (idx : α → ℕ) (F : α → β) (Ks : List α)
    (hF : ∀ K ∈ Ks, F K = L.getD (idx K) d) (hidx : Ks.map idx = List.range L.length) : Ks.map F = L := by
  rw [List.map_congr_left hF]
  show Ks.map ((fun i ↦ L.getD i d) ∘ idx) = L
  rw [← List.map_map, hidx]
  refine List.ext_getElem (by simp) fun i h1 h2 ↦ ?_
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

theorem forall₂_map_same' {α β γ : Type} {R : β → γ → Prop} {f : α → β} {g : α → γ} :
    ∀ l : List α, (∀ x ∈ l, R (f x) (g x)) → List.Forall₂ R (l.map f) (l.map g)
  | [], _ => .nil
  | x :: l, h => .cons (h x List.mem_cons_self) (forall₂_map_same' l fun y hy ↦ h y (List.mem_cons_of_mem _ hy))

theorem forall₂_flatMap {α β γ : Type} {R : β → γ → Prop} {f : α → List β} {g : α → List γ} :
    ∀ l : List α, (∀ x ∈ l, List.Forall₂ R (f x) (g x)) → List.Forall₂ R (l.flatMap f) (l.flatMap g)
  | [], _ => .nil
  | x :: l, h => List.rel_append (h x List.mem_cons_self)
      (forall₂_flatMap l fun y hy ↦ h y (List.mem_cons_of_mem _ hy))

theorem flatMap_length3 {α : Type} (f : ℕ → List α) (hf : ∀ l, (f l).length = 3) :
    ∀ y, ((List.range y).flatMap f).length = 3 * y
  | 0 => rfl
  | y + 1 => by
    rw [List.range_succ, List.flatMap_append, List.length_append, flatMap_length3 f hf y]
    simp [hf]
    ring

theorem getD_take_lt {l : List ℕ} {i j : ℕ} (h : j < i) : (l.take i).getD j 0 = l.getD j 0 := by
  simp [List.getD_eq_getElem?_getD, h]

theorem getD_tail_E (l : List E) (i : ℕ) : l.tail.getD i 0 = l.getD (i + 1) 0 := by
  cases l <;> simp

/-- A list of values `sel ++ a ++ r` split at the selector's and the arguments' counts. -/
theorem slice_of {α β : Type} (g : α → β) {sel a r : List α} {L : List β} (h : (sel ++ a ++ r).map g = L)
    {p q : ℕ} (hs : sel.length = p) (ha : a.length = q) : a.map g = (L.drop p).take q ∧ r.map g = L.drop (p + q) := by
  subst h
  simp only [List.map_append]
  refine ⟨?_, ?_⟩
  · rw [List.append_assoc, List.drop_left' (by simp [hs]), List.take_left' (by simp [ha])]
  · rw [List.drop_left' (by simp [hs, ha])]

/-! ## The body's call statements' values -/

/-- **A call statement's values are its selector, its arguments and its returns.** -/
theorem callVars_pair (σ : Val) : ∀ ss : List Stmt,
    List.Forall₂ (fun (vs : List V) (c' : Call) ↦ ∃ sel : List V, vs = sel ++ c'.args ++ c'.rets)
      (ss.filterMap Stmt.callVarsS) ((ss.filterMap (Stmt.callSF σ)).map (Main.mkCall σ))
  | [] => .nil
  | s :: ss => by
    have ih := callVars_pair σ ss
    cases s with
    | atom _ =>
      simp only [List.filterMap_cons, Stmt.callVarsS, Stmt.callSF, Main.Stmt.callS]
      exact ih
    | ite _ _ _ =>
      simp only [List.filterMap_cons, Stmt.callVarsS, Stmt.callSF, Main.Stmt.callS]
      exact ih
    | match_ _ _ =>
      simp only [List.filterMap_cons, Stmt.callVarsS, Stmt.callSF, Main.Stmt.callS]
      exact ih
    | ret _ =>
      simp only [List.filterMap_cons, Stmt.callVarsS, Stmt.callSF, Main.Stmt.callS]
      exact ih
    | call f a r =>
      simp only [List.filterMap_cons, Stmt.callVarsS, Stmt.callSF, Main.Stmt.callS, List.map_cons]
      exact .cons ⟨[], by simp [Main.mkCall]⟩ ih
    | callIf cv f a =>
      simp only [List.filterMap_cons, Stmt.callVarsS, Stmt.callSF, Main.Stmt.callS, List.map_cons]
      exact .cons ⟨[cv], by simp [Main.mkCall]⟩ ih
    | dispatch x fs' a r =>
      simp only [List.filterMap_cons, Stmt.callVarsS, Stmt.callSF, List.map_cons]
      exact .cons ⟨[x], by simp [Main.mkCall]⟩ ih

/-! ## The calls' values by kind -/

/-- The levels' calls' kinds. -/
def lvKs (c : OsCfg) : List OsKidK := (List.range c.levels.length).flatMap (osLvKs c)

/-- The finish's calls' kinds. -/
def finKs (c : OsCfg) : List OsKidK :=
  OsKidK.ffm :: ((List.range c.yrLevel).map OsKidK.izb ++
    (List.range c.yrLevel).flatMap fun l ↦ [OsKidK.res l, .izr l, .slow l])

theorem osKidKs_parts (c : OsCfg) :
    osKidKs c = [.asg 0, .asg 1] ++ (lvKs c ++ ((List.range c.yrLog).map OsKidK.otr ++ finKs c)) :=
  osKidKs_eq c

theorem osCVA_parts (c : OsCfg) (args : List E) (b : ℕ) (cur tabs : E) (own : List (List E)) (z e1 e2 : ℕ)
    (Sp : OsSpD) (lcl : ℕ → E) (tcl res : E) :
    osCVA c args b cur tabs own z e1 e2 Sp lcl tcl res = [[gen ^ e1, args.getD 8 0], [gen ^ e2, args.getD 8 0]] ++
      ((List.range c.levels.length).flatMap (osLvCV c args b cur tabs own z Sp lcl) ++
        (osTlCV c cur Sp tcl ++ osFinCVA c b own (osLvDA c Sp) res)) := by
  unfold osCVA
  simp only [List.append_assoc]
  rfl

theorem tailCV_length : ∀ (tw : List (E × E)) (S : KeccakState) (sp cl cur : E) (ts : List E),
    (tailCV tw S sp cl cur ts).length = tw.length
  | [], _, _, _, _, _ => rfl
  | _ :: rest, _, _, _, _, _ => by simp [tailCV, tailCV_length rest]

/-- Level `l`'s calls' values: its rounds', then three more at the final level, four at another. -/
theorem osLvCV_length (c : OsCfg) (args : List E) (b : ℕ) (cur tabs : E) (own : List (List E)) (z : ℕ)
    (Sp : OsSpD) (lcl : ℕ → E) (l : ℕ) :
    (osLvCV c args b cur tabs own z Sp lcl l).length =
      (osPairsA c Sp l).length + if l = c.yrLevel then 3 else 4 := by
  unfold osLvCV osPairsA
  split_ifs <;> simp [cvFin, cvMid, commitCV, tailCV_length, osFinWA, osMidWA]

theorem osFinCVA_length (c : OsCfg) (b : ℕ) (own : List (List E)) (D : ℕ → OsLvData) (res : E) :
    (osFinCVA c b own D res).length = 1 + c.yrLevel + 3 * c.yrLevel := by
  unfold osFinCVA
  rw [List.length_append, List.length_cons, List.length_map, List.length_range, flatMap_length3]
  · omega
  · intro _; rfl

theorem fin_ix_res (y : ℕ) : ∀ k, ((List.range k).flatMap fun l ↦ [1 + y + 3 * l, 1 + y + 3 * l + 1,
    1 + y + 3 * l + 2]) = List.range' (1 + y) (3 * k)
  | 0 => rfl
  | k + 1 => by
    rw [List.range_succ, List.flatMap_append, fin_ix_res y k, show 3 * (k + 1) = 3 * k + 3 by ring,
      ← List.range'_append_1]
    simp [List.range'_succ, Nat.add_assoc]

/-- A finish's call's index among the finish's values. -/
def finIx (c : OsCfg) : OsKidK → ℕ
  | .izb l => 1 + l
  | .res l => 1 + c.yrLevel + 3 * l
  | .izr l => 1 + c.yrLevel + 3 * l + 1
  | .slow l => 1 + c.yrLevel + 3 * l + 2
  | _ => 0

section Parts

variable (c : OsCfg) (args : List E) (b : ℕ) (cur tabs : E) (own : List (List E)) (z e1 e2 : ℕ) (Sp : OsSpD)
  (lcl : ℕ → E) (tcl res : E)

theorem kv_head : [OsKidK.asg 0, .asg 1].map (osKV c args b cur tabs own z e1 e2 Sp lcl tcl res) =
    [[gen ^ e1, args.getD 8 0], [gen ^ e2, args.getD 8 0]] := by
  simp [osKV]

theorem kv_level (l : ℕ) (hpl : (osPairsA c Sp l).length = (osLvA c l).folds) :
    (osLvKs c l).map (osKV c args b cur tabs own z e1 e2 Sp lcl tcl res) = osLvCV c args b cur tabs own z Sp lcl l := by
  refine map_getD_eq _ [] (fun K ↦ K.ix c - osLvIx c l) _ _ (fun K hK ↦ ?_) ?_
  · simp only [osLvKs, List.mem_append, List.mem_map, List.mem_range] at hK
    rcases hK with ⟨j, -, rfl⟩ | hK
    · simp [osKV, OsKidK.ix]
    · split_ifs at hK with hy <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hK <;>
        rcases hK with rfl | rfl | rfl | rfl <;>
        simp [osKV, OsKidK.ix, osMsgIx, osLpIx, hy, Nat.add_assoc]
  · rw [show ((osLvKs c l).map fun K ↦ K.ix c - osLvIx c l) =
        ((osLvKs c l).map (OsKidK.ix c)).map (· - osLvIx c l) from by rw [List.map_map]; rfl,
      osLvKs_ix, osLvCV_length, hpl, List.range'_eq_map_range, List.map_map]
    refine List.ext_getElem (by simp) fun i h1 h2 ↦ ?_
    simp

theorem kv_levels (hpl : ∀ l < c.levels.length, (osPairsA c Sp l).length = (osLvA c l).folds) :
    (lvKs c).map (osKV c args b cur tabs own z e1 e2 Sp lcl tcl res) =
      (List.range c.levels.length).flatMap (osLvCV c args b cur tabs own z Sp lcl) := by
  rw [lvKs, List.map_flatMap]
  refine List.flatMap_congr fun l hl ↦ ?_
  exact kv_level c args b cur tabs own z e1 e2 Sp lcl tcl res l (hpl l (List.mem_range.mp hl))

theorem kv_tail (htw : Sp.tw.length = c.yrLog) :
    ((List.range c.yrLog).map OsKidK.otr).map (osKV c args b cur tabs own z e1 e2 Sp lcl tcl res) =
      osTlCV c cur Sp tcl := by
  refine map_getD_eq _ [] (fun K ↦ match K with | .otr j => j | _ => 0) _ _ (fun K hK ↦ ?_) ?_
  · obtain ⟨j, -, rfl⟩ := List.mem_map.mp hK
    rfl
  · rw [osTlCV, tailCV_length, htw, List.map_map]
    exact List.map_id _

theorem kv_fin : (finKs c).map (osKV c args b cur tabs own z e1 e2 Sp lcl tcl res) =
    osFinCVA c b own (osLvDA c Sp) res := by
  refine map_getD_eq _ [] (finIx c) _ _ (fun K hK ↦ ?_) ?_
  · simp only [finKs, List.mem_cons, List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap,
      List.not_mem_nil, or_false] at hK
    rcases hK with rfl | ⟨l, -, rfl⟩ | ⟨l, -, rfl | rfl | rfl⟩ <;> rfl
  · rw [osFinCVA_length]
    simp only [finKs, List.map_cons, List.map_append, List.map_map, List.map_flatMap, List.map_cons,
      List.map_nil, Function.comp_def, finIx, fin_ix_res]
    rw [show (List.range c.yrLevel).map (fun l ↦ 1 + l) = List.range' 1 c.yrLevel by
      rw [List.range'_eq_map_range]]
    rw [show 0 :: (List.range' 1 c.yrLevel ++ List.range' (1 + c.yrLevel) (3 * c.yrLevel)) =
      List.range' 0 1 ++ (List.range' 1 c.yrLevel ++ List.range' (1 + c.yrLevel) (3 * c.yrLevel)) from rfl,
      List.range'_append_1, List.range'_append_1, List.range_eq_range']
    congr 1
    omega

/-- **The body's calls' values by kind.** -/
theorem osCVA_kinds (hpl : ∀ l < c.levels.length, (osPairsA c Sp l).length = (osLvA c l).folds)
    (htw : Sp.tw.length = c.yrLog) :
    osCVA c args b cur tabs own z e1 e2 Sp lcl tcl res = (osKidKs c).map (osKV c args b cur tabs own z e1 e2 Sp lcl tcl res) := by
  rw [osCVA_parts, osKidKs_parts, List.map_append, List.map_append, List.map_append, kv_head,
    kv_levels c args b cur tabs own z e1 e2 Sp lcl tcl res hpl, kv_tail c args b cur tabs own z e1 e2 Sp lcl tcl res htw,
    kv_fin]

/-- The calls' values' counts: the selector's, the arguments' and the returns'. -/
def LenOk (v : List E) (K : OsKidK) : Prop := v.length = K.sig.1 + K.sig.2 + K.nr

/-- A run of `plain_round` calls' values have their kinds' counts. -/
theorem tail_lenOk (Kf : ℕ → OsKidK) (hK : ∀ j, (Kf j).sig = (0, 3) ∧ (Kf j).nr = 4) :
    ∀ (tw : List (E × E)) (S : KeccakState) (sp cl cur : E) (ts : List E) (j0 : ℕ),
    List.Forall₂ LenOk (tailCV tw S sp cl cur ts) ((List.range' j0 tw.length).map Kf)
  | [], _, _, _, _, _, _ => .nil
  | _ :: rest, _, _, _, _, _, j0 => by
    simp only [tailCV, List.length_cons, List.range'_succ, List.map_cons]
    exact .cons (by simp [LenOk, tailRets, (hK j0).1, (hK j0).2])
      (tail_lenOk Kf hK rest _ _ _ _ _ (j0 + 1))

/-- **The body's calls' values have their kinds' counts.** -/
theorem osCVA_lenOk (hpl : ∀ l < c.levels.length, (osPairsA c Sp l).length = (osLvA c l).folds)
    (htw : Sp.tw.length = c.yrLog) :
    List.Forall₂ LenOk (osCVA c args b cur tabs own z e1 e2 Sp lcl tcl res) (osKidKs c) := by
  rw [osCVA_parts, osKidKs_parts]
  have h1 : List.Forall₂ LenOk [[gen ^ e1, args.getD 8 0], [gen ^ e2, args.getD 8 0]] [.asg 0, .asg 1] :=
    .cons (by simp [LenOk, OsKidK.sig, OsKidK.nr]) (.cons (by simp [LenOk, OsKidK.sig, OsKidK.nr]) .nil)
  have h2 : List.Forall₂ LenOk ((List.range c.levels.length).flatMap (osLvCV c args b cur tabs own z Sp lcl))
      (lvKs c) := by
    refine forall₂_flatMap _ fun l hl ↦ ?_
    have hp := hpl l (List.mem_range.mp hl)
    have hr := tail_lenOk (OsKidK.rnd l) (fun _ ↦ ⟨rfl, rfl⟩)
    by_cases hy : l = c.yrLevel
    · subst hy
      simp only [osPairsA, ↓reduceIte] at hp
      simp only [osLvCV, osLvKs, ↓reduceIte, cvFin]
      refine List.rel_append ?_ ?_
      · have h := hr Sp.fin.pairs (osLvStA c Sp c.yrLevel) Sp.fin.aR (lcl c.yrLevel) (cur * gen ^ osCurOffA c c.yrLevel)
          Sp.fin.ts 0
        rwa [hp, ← List.range_eq_range'] at h
      · exact .cons (by simp [LenOk, omRets, OsKidK.sig, OsKidK.nr])
          (.cons (by simp [LenOk, OsKidK.sig, OsKidK.nr]) (.cons (by simp [LenOk, OsKidK.sig, OsKidK.nr]) .nil))
    · simp only [osPairsA, hy, ↓reduceIte] at hp
      simp only [osLvCV, osLvKs, hy, ↓reduceIte, cvMid, commitCV, List.append_assoc, List.cons_append,
        List.nil_append]
      refine List.rel_append ?_ ?_
      · have h := hr (Sp.mid l).pairs (osLvStA c Sp l) (Sp.mid l).aR (lcl l) (cur * gen ^ osCurOffA c l)
          (Sp.mid l).ts 0
        rwa [hp, ← List.range_eq_range'] at h
      · exact .cons (by simp [LenOk, OsKidK.sig, OsKidK.nr])
          (.cons (by simp [LenOk, OsKidK.sig, OsKidK.nr]) (.cons (by simp [LenOk, OsKidK.sig, OsKidK.nr])
            (.cons (by simp [LenOk, OsKidK.sig, OsKidK.nr]) .nil)))
  have h3 : List.Forall₂ LenOk (osTlCV c cur Sp tcl) ((List.range c.yrLog).map OsKidK.otr) := by
    have h := tail_lenOk OsKidK.otr (fun _ ↦ ⟨rfl, rfl⟩) Sp.tw
      (Sp.fin.S3 (osLvA c c.yrLevel) (osLvStA c Sp c.yrLevel) 0) Sp.fin.tq tcl
      (cur * gen ^ osCurOffA c c.levels.length) Sp.ts 0
    rwa [htw, ← List.range_eq_range'] at h
  have h4 : List.Forall₂ LenOk (osFinCVA c b own (osLvDA c Sp) res) (finKs c) := by
    refine .cons (by simp [LenOk, OsKidK.sig, OsKidK.nr]) (List.rel_append ?_ ?_)
    · exact forall₂_map_same' _ fun _ _ ↦ by simp [LenOk, OsKidK.sig, OsKidK.nr]
    · exact forall₂_flatMap _ fun _ _ ↦ .cons (by simp [LenOk, OsKidK.sig, OsKidK.nr])
        (.cons (by simp [LenOk, OsKidK.sig, OsKidK.nr]) (.cons (by simp [LenOk, OsKidK.sig, OsKidK.nr]) .nil))
  exact List.rel_append h1 (List.rel_append h2 (List.rel_append h3 h4))

end Parts

/-! ## The calls' values read the pointers of the calls before them -/

theorem tailCV_congr : ∀ (tw : List (E × E)) (S : KeccakState) (sp sp' cl cur : E) (ts ts' : List E)
    (j : ℕ), (j = 0 → sp = sp') → (∀ i < j, ts.getD i 0 = ts'.getD i 0) →
    ((tailCV tw S sp cl cur ts).getD j []).take 3 = ((tailCV tw S sp' cl cur ts').getD j []).take 3 ∧
    ((ts.getD j 0 = ts'.getD j 0) →
      (tailCV tw S sp cl cur ts).getD j [] = (tailCV tw S sp' cl cur ts').getD j [])
  | [], _, _, _, _, _, _, _, _, _, _ => ⟨rfl, fun _ ↦ rfl⟩
  | _ :: _, _, _, _, _, _, _, _, 0, h0, _ => by
    simp only [tailCV, List.getD_cons_zero, h0 rfl]
    exact ⟨rfl, fun h ↦ by rw [h]⟩
  | p :: rest, S, _, _, cl, cur, ts, ts', j + 1, _, hts => by
    simp only [tailCV, List.getD_cons_succ]
    rw [hts 0 (by omega)]
    have hts' : ∀ i < j, ts.tail.getD i 0 = ts'.tail.getD i 0 := fun i hi ↦ by
      rw [getD_tail_E, getD_tail_E]; exact hts (i + 1) (by omega)
    have := tailCV_congr rest (tailState S p) (ts'.getD 0 0) (ts'.getD 0 0)
      ((tailRets S cur cl p (ts'.getD 0 0)).getD 2 0) (cur * gen ^ 2) ts.tail ts'.tail j (fun _ ↦ rfl) hts'
    exact ⟨this.1, fun h ↦ this.2 (by rw [getD_tail_E, getD_tail_E]; exact h)⟩

theorem getD_map_range (n i : ℕ) (F : ℕ → E) : ((List.range n).map F).getD i 0 = if i < n then F i else 0 := by
  split_ifs with h <;> simp [List.getD_eq_getElem?_getD, h]

theorem osLvDA_mu_withP (c : OsCfg) (Sp : OsSpD) (P : OsPtrs) (l : ℕ) :
    (osLvDA c (Sp.withP P) l).mu = (osLvDA c Sp l).mu := by
  unfold osLvDA
  simp only [osLvStA_withP]
  split_ifs <;> rfl

theorem osLvDA_lam_withP (c : OsCfg) (Sp : OsSpD) (P : OsPtrs) (l : ℕ) :
    (osLvDA c (Sp.withP P) l).lam = (osLvDA c Sp l).lam := by
  unfold osLvDA
  simp only [osLvStA_withP]
  split_ifs <;> rfl

theorem osFinCVA_withP (c : OsCfg) (b : ℕ) (own : List (List E)) (Sp : OsSpD) (P : OsPtrs) (res : E) :
    osFinCVA c b own (osLvDA c (Sp.withP P)) res = osFinCVA c b own (osLvDA c Sp) res := by
  unfold osFinCVA
  simp only [osLvDA_mu_withP, osLvDA_lam_withP]

theorem osPairsA_withP (c : OsCfg) (Sp : OsSpD) (P : OsPtrs) (l : ℕ) :
    osPairsA c (Sp.withP P) l = osPairsA c Sp l := by
  unfold osPairsA
  split_ifs <;> rfl

/-- The body's calls' kinds, by part. -/
theorem kinds_cases {c : OsCfg} {K : OsKidK} (h : K ∈ osKidKs c) :
    (∃ i < 2, K = .asg i) ∨
      (∃ l < c.levels.length, (∃ j < (osLvA c l).folds, K = .rnd l j) ∨ K = .lp l ∨ K = .lq l ∨
        (l = c.yrLevel ∧ K = .om l) ∨ (l ≠ c.yrLevel ∧ (K = .spf l ∨ K = .izl l))) ∨
      (∃ j < c.yrLog, K = .otr j) ∨ K ∈ finKs c := by
  rw [osKidKs_parts] at h
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, lvKs, List.mem_flatMap,
    List.mem_range, List.mem_map, osLvKs] at h
  rcases h with (rfl | rfl) | ⟨l, hl, ⟨j, hj, rfl⟩ | hK⟩ | ⟨j, hj, rfl⟩ | h
  · exact Or.inl ⟨0, by omega, rfl⟩
  · exact Or.inl ⟨1, by omega, rfl⟩
  · exact Or.inr (Or.inl ⟨l, hl, Or.inl ⟨j, hj, rfl⟩⟩)
  · refine Or.inr (Or.inl ⟨l, hl, ?_⟩)
    split_ifs at hK with hy
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hK
      rcases hK with rfl | rfl | rfl <;> simp [hy]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hK
      rcases hK with rfl | rfl | rfl | rfl <;> simp [hy]
  · exact Or.inr (Or.inr (Or.inl ⟨j, hj, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr h))

section Causal

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ} {c : OsCfg} {args : List E} {cur tabs : E} {xs : List E}
  {tgt inn res : E} {pt pt1 : List E} (H : OsHonestA c args cur tabs xs tgt inn res pt pt1) (name : FnId) (fp : ℕ)

theorem osLvIx_mono (c : OsCfg) : ∀ {l l'}, l ≤ l' → osLvIx c l ≤ osLvIx c l'
  | l, l', h => by
    induction l' with
    | zero => rw [Nat.le_zero.mp h]
    | succ n ih =>
      rcases Nat.lt_or_ge l (n + 1) with h' | h'
      · have := ih (by omega); simp only [osLvIx]; split <;> omega
      · rw [show l = n + 1 by omega]

/-- The sponge's data at the callees' pointers `f`. -/
abbrev spAt (fs' : FnId → ℕ) (cert' : FnId → V → ℕ) (H' : OsHonestA c args cur tabs xs tgt inn res pt pt1)
    (name' : FnId) (fp' : ℕ) (f : List ℕ) : OsSpD :=
  H'.Sp.withP (osPtrsOf cert' c name' fp' (osPkOf fs' cert' c name' fp' f))

/-- A level's round `j`'s values: entry `j` of its rounds'. -/
theorem lvCV_rnd {Sp : OsSpD} {l j : ℕ} (hp : (osPairsA c Sp l).length = (osLvA c l).folds)
    (hj : j < (osLvA c l).folds) (b : ℕ) (own : List (List E)) (z : ℕ) (lcl : ℕ → E) :
    (osLvCV c args b cur tabs own z Sp lcl l).getD j [] =
      (tailCV (osPairsA c Sp l) (osLvStA c Sp l) (osARA c Sp l) (lcl l) (cur * gen ^ osCurOffA c l)
        (osTsA c Sp l)).getD j [] := by
  unfold osLvCV osPairsA osARA osTsA at *
  split_ifs at * <;> simp only [cvFin, cvMid, osFinWA, osMidWA, List.append_assoc] <;>
    exact List.getD_append _ _ _ _ (by rw [tailCV_length]; omega)

theorem pk_mid_ts (f : List ℕ) (l i : ℕ) : ((osPkOf fs cert c name fp f).mid l).1.getD i 0 =
    if i < (osLvA c l).folds then (OsKidK.rnd l i).ptrAt cert c (f.getD (osLvIx c l + i) 0) else 0 :=
  getD_map_range _ _ _

theorem pk_fin_ts (f : List ℕ) (i : ℕ) : (osPkOf fs cert c name fp f).fin.1.getD i 0 =
    if i < (osLvA c c.yrLevel).folds then
      (OsKidK.rnd c.yrLevel i).ptrAt cert c (f.getD (osLvIx c c.yrLevel + i) 0) else 0 :=
  getD_map_range _ _ _

/-- **A call's values read the pointers of the calls up to it, its arguments those before it.** -/
theorem osKVAt_causal (hyr : c.yrLevel < c.levels.length) {K : OsKidK} (hK : K ∈ osKidKs c) (f g : List ℕ) :
    ((∀ j < K.ix c, f.getD j 0 = g.getD j 0) →
      ((osKVAt fs cert H name fp f K).drop K.sig.1).take K.sig.2 =
        ((osKVAt fs cert H name fp g K).drop K.sig.1).take K.sig.2) ∧
    ((∀ j ≤ K.ix c, f.getD j 0 = g.getD j 0) → osKVAt fs cert H name fp f K = osKVAt fs cert H name fp g K) := by
  rcases kinds_cases hK with ⟨i, -, rfl⟩ | ⟨l, hl, hk⟩ | ⟨j, hj, rfl⟩ | hk
  · exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
  · have hp := H.pairs_len l hl
    have hpf : ∀ f', (osPairsA c (spAt fs cert H name fp f') l).length = (osLvA c l).folds := fun f' ↦ by
      rw [osPairsA_withP]; exact hp
    -- the level's rounds' pointers, from the pointers before `n`
    have hts : ∀ n, (∀ i < n, f.getD (osLvIx c l + i) 0 = g.getD (osLvIx c l + i) 0) → ∀ i < n,
        (osTsA c (spAt fs cert H name fp f) l).getD i 0 = (osTsA c (spAt fs cert H name fp g) l).getD i 0 := by
      intro n hn i hi
      unfold osTsA
      split_ifs with hy
      · subst hy
        show (osPkOf fs cert c name fp f).fin.1.getD i 0 = (osPkOf fs cert c name fp g).fin.1.getD i 0
        rw [pk_fin_ts, pk_fin_ts, hn i hi]
      · show ((osPkOf fs cert c name fp f).mid l).1.getD i 0 = ((osPkOf fs cert c name fp g).mid l).1.getD i 0
        rw [pk_mid_ts, pk_mid_ts, hn i hi]
    have hix : ∀ i < (osLvA c l).folds, osLvIx c l + i < osMsgIx c l := fun i hi ↦ by
      simp only [osMsgIx]; omega
    -- past the rounds: the level's pointers of `osPkOf`, entries `folds + k` of its values
    have hlm : osMsgIx c l < osLpIx c l := by simp only [osLpIx]; omega
    have hdrop : ∀ (f' : List ℕ) (k : ℕ), (osLvCV c args (fp + fs name) cur tabs H.own H.z (spAt fs cert H name fp f')
        H.lcl l).getD ((osLvA c l).folds + k) [] =
        ((osLvCV c args (fp + fs name) cur tabs H.own H.z (spAt fs cert H name fp f') H.lcl l).drop
          (osLvA c l).folds).getD k [] := fun f' k ↦ by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]
    have hlv : ∀ f' : List ℕ, osLvCV c args (fp + fs name) cur tabs H.own H.z (spAt fs cert H name fp f') H.lcl l =
        osLvCV c args (fp + fs name) cur tabs H.own H.z (H.Sp.withP (osPtrsOf cert c name fp
          (osPkOf fs cert c name fp f'))) H.lcl l := fun _ ↦ rfl
    have hall : (∀ i ≤ osLpIx c l, f.getD i 0 = g.getD i 0) →
        osLvCV c args (fp + fs name) cur tabs H.own H.z (spAt fs cert H name fp f) H.lcl l =
          osLvCV c args (fp + fs name) cur tabs H.own H.z (spAt fs cert H name fp g) H.lcl l := fun h ↦ by
      have hr : ∀ j < (osLvA c l).folds, f.getD (osLvIx c l + j) 0 = g.getD (osLvIx c l + j) 0 :=
        fun j hj ↦ h _ (by have := hix j hj; omega)
      have hm := h _ hlm.le
      have hq := h _ le_rfl
      unfold osLvCV
      rw [osLvStA_withP, osLvStA_withP]
      split_ifs with hy
      · have e : (osPkOf fs cert c name fp f).fin = (osPkOf fs cert c name fp g).fin := by
          subst hy
          simp only [osPkOf, hm, hq]
          rw [List.map_congr_left fun j hj ↦ by rw [hr j (List.mem_range.mp hj)]]
        simp only [osFinWA, spAt, OsSpD.withP, osPtrsOf, e]
      · have e : (osPkOf fs cert c name fp f).mid l = (osPkOf fs cert c name fp g).mid l := by
          simp only [osPkOf, hm, hq]
          rw [List.map_congr_left fun j hj ↦ by rw [hr j (List.mem_range.mp hj)]]
        simp only [osMidWA, spAt, OsSpD.withP, osPtrsOf, e]
    rcases hk with ⟨j, hj, rfl⟩ | rfl | rfl | ⟨hy, rfl⟩ | ⟨hy, rfl | rfl⟩
    · -- round `j`
      have hA : osARA c (spAt fs cert H name fp f) l = osARA c (spAt fs cert H name fp g) l := by
        unfold osARA; split_ifs <;> rfl
      simp only [osKVAt, osKV, OsKidK.sig, List.drop_zero]
      rw [lvCV_rnd (hpf f) hj, lvCV_rnd (hpf g) hj, osPairsA_withP, osPairsA_withP, osLvStA_withP, osLvStA_withP]
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · exact (tailCV_congr _ _ _ _ _ _ _ _ j (fun _ ↦ hA)
          (hts j (fun i hi ↦ h _ (by simp only [OsKidK.ix]; omega)))).1
      · exact (tailCV_congr _ _ _ _ _ _ _ _ j (fun _ ↦ hA)
          (hts j (fun i hi ↦ h _ (by simp only [OsKidK.ix]; omega)))).2
          (hts (j + 1) (fun i hi ↦ h _ (by simp only [OsKidK.ix]; omega)) j (by omega))
    · -- `level_positions`
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · simp only [osKVAt, osKV, OsKidK.sig]
        rw [hdrop f 1, hdrop g 1]
        unfold osLvCV
        split_ifs with hy
        · subst hy
          have hpF : (H.Sp.fin.pairs).length = (osLvA c c.yrLevel).folds := by simpa [osPairsA] using hp
          have e2 : (osPkOf fs cert c name fp f).fin.2.1 = (osPkOf fs cert c name fp g).fin.2.1 := by
            simp only [osPkOf]; rw [h _ (by simp only [OsKidK.ix, osLpIx]; omega)]
          simp only [cvFin]
          rw [List.drop_left' (by rw [tailCV_length]; exact hpF), List.drop_left' (by rw [tailCV_length]; exact hpF),
            osLvStA_withP, osLvStA_withP]
          simp only [List.getD_cons_succ, List.getD_cons_zero, List.cons_append, List.nil_append, List.drop_succ_cons,
              List.drop_zero, List.take_succ_cons, List.take_zero, osFinWA, spAt, OsSpD.withP, osPtrsOf, FinWD.S2,
              FinWD.S1, e2]
        · have hpM : ((H.Sp.mid l).pairs).length = (osLvA c l).folds := by simpa [osPairsA, hy] using hp
          simp only [cvMid, List.append_assoc]
          rw [List.drop_left' (by rw [tailCV_length]; exact hpM), List.drop_left' (by rw [tailCV_length]; exact hpM),
            osLvStA_withP, osLvStA_withP]
          simp only [List.getD_cons_succ, List.getD_cons_zero, List.cons_append, List.nil_append, List.drop_succ_cons,
              List.drop_zero, List.take_succ_cons, List.take_zero, commitCV, osMidWA, spAt, OsSpD.withP, osPtrsOf,
              MidW.S2, MidW.S2s, MidW.S1]
      · simp only [osKVAt, osKV]
        rw [hall fun i hi ↦ h i (by simpa [OsKidK.ix] using hi)]
    · -- `level_queries`
      have hq : osLpIx c l < (OsKidK.lq l).ix c := by
        simp only [OsKidK.ix, osLpIx]; split_ifs <;> omega
      exact ⟨fun h ↦ by simp only [osKVAt, osKV]; rw [hall fun i hi ↦ h i (by omega)],
        fun h ↦ by simp only [osKVAt, osKV]; rw [hall fun i hi ↦ h i (by omega)]⟩
    · -- `opening_message`
      subst hy
      have hpF : (H.Sp.fin.pairs).length = (osLvA c c.yrLevel).folds := by simpa [osPairsA] using hp
      have e1 : (∀ i < osMsgIx c c.yrLevel, f.getD i 0 = g.getD i 0) →
          (osPkOf fs cert c name fp f).fin.1 = (osPkOf fs cert c name fp g).fin.1 := fun h ↦ by
        simp only [osPkOf]
        exact List.map_congr_left fun j hj ↦ by rw [h _ (hix j (List.mem_range.mp hj))]
      simp only [osKVAt, osKV, OsKidK.sig, List.drop_zero]
      rw [← Nat.add_zero (osLvA c c.yrLevel).folds, hdrop f 0, hdrop g 0]
      unfold osLvCV
      simp only [↓reduceIte, cvFin]
      rw [List.drop_left' (by rw [tailCV_length]; exact hpF), List.drop_left' (by rw [tailCV_length]; exact hpF),
        osLvStA_withP, osLvStA_withP]
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · have e := e1 fun i hi ↦ h i (by simpa [OsKidK.ix] using hi)
        simp only [List.getD_cons_zero, List.cons_append, List.nil_append, List.take_succ_cons, List.take_zero,
            osFinWA, spAt, OsSpD.withP, osPtrsOf, FinWD.S1, e]
      · have e := e1 fun i hi ↦ h i (by simp only [OsKidK.ix]; omega)
        have e2 : (osPkOf fs cert c name fp f).fin.2.1 = (osPkOf fs cert c name fp g).fin.2.1 := by
          simp only [osPkOf]; rw [h _ (by simp only [OsKidK.ix, le_refl])]
        simp only [List.getD_cons_zero, List.cons_append, List.nil_append, osFinWA, spAt, OsSpD.withP, osPtrsOf,
            FinWD.S1, e, e2]
    · -- `squeeze_point_from`
      have hpM : ((H.Sp.mid l).pairs).length = (osLvA c l).folds := by simpa [osPairsA, hy] using hp
      simp only [osKVAt, osKV, OsKidK.sig, List.drop_zero]
      rw [← Nat.add_zero (osLvA c l).folds, hdrop f 0, hdrop g 0]
      unfold osLvCV
      simp only [hy, ↓reduceIte, cvMid, List.append_assoc]
      rw [List.drop_left' (by rw [tailCV_length]; exact hpM), List.drop_left' (by rw [tailCV_length]; exact hpM),
        osLvStA_withP, osLvStA_withP]
      refine ⟨fun _ ↦ ?_, fun h ↦ ?_⟩
      · simp only [List.getD_cons_zero, List.cons_append, List.nil_append, List.take_succ_cons, List.take_zero, commitCV, osMidWA, spAt, OsSpD.withP, osPtrsOf, MidW.P1, MidW.S1]
      have e2 : ((osPkOf fs cert c name fp f).mid l).2.1 = ((osPkOf fs cert c name fp g).mid l).2.1 := by
        simp only [osPkOf]; rw [h _ (by simp only [OsKidK.ix, le_refl])]
      simp only [List.getD_cons_zero, List.cons_append, List.nil_append, commitCV, osMidWA, spAt, OsSpD.withP,
          osPtrsOf, MidW.P1, MidW.S1, e2]
    · -- `is_zero` of `λ`
      have hq : osLpIx c l < (OsKidK.izl l).ix c := by simp only [OsKidK.ix, osLpIx]; omega
      exact ⟨fun h ↦ by simp only [osKVAt, osKV]; rw [hall fun i hi ↦ h i (by omega)],
        fun h ↦ by simp only [osKVAt, osKV]; rw [hall fun i hi ↦ h i (by omega)]⟩
  · -- closing round `j`
    have hT : osLpIx c c.yrLevel < osTlIx c := by
      have h1 := osLvIx_mono c (show c.yrLevel + 1 ≤ c.levels.length by omega)
      simp only [osLvIx, ↓reduceIte] at h1
      simp only [osLpIx, osMsgIx, osTlIx]
      omega
    have hS : ((spAt fs cert H name fp f).fin.S3 (osLvA c c.yrLevel) (osLvStA c (spAt fs cert H name fp f) c.yrLevel) 0) =
        ((spAt fs cert H name fp g).fin.S3 (osLvA c c.yrLevel) (osLvStA c (spAt fs cert H name fp g) c.yrLevel) 0) := by
      rw [osLvStA_withP, osLvStA_withP]; rfl
    have hq : (∀ i < osTlIx c, f.getD i 0 = g.getD i 0) → (spAt fs cert H name fp f).fin.tq = (spAt fs cert H name fp g).fin.tq :=
      fun h ↦ by
        show (osPkOf fs cert c name fp f).fin.2.2 = (osPkOf fs cert c name fp g).fin.2.2
        simp only [osPkOf]
        rw [h _ hT, h _ (by simp only [osLpIx] at hT; omega)]
    have hts : ∀ i < c.yrLog, ((∀ i' < osTlIx c + i + 1, f.getD i' 0 = g.getD i' 0) →
        (spAt fs cert H name fp f).ts.getD i 0 = (spAt fs cert H name fp g).ts.getD i 0) := fun i hi h ↦ by
      show ((List.range c.yrLog).map _).getD i 0 = ((List.range c.yrLog).map _).getD i 0
      rw [getD_map_range, getD_map_range, h _ (by omega)]
    simp only [osKVAt, osKV, osTlCV, OsKidK.sig, List.drop_zero]
    rw [hS]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · exact (tailCV_congr _ _ _ _ _ _ _ _ j (fun _ ↦ hq fun i hi ↦ h _ (by simp only [OsKidK.ix]; omega))
        fun i hi ↦ hts i (by omega) fun i' hi' ↦ h _ (by simp only [OsKidK.ix]; omega)).1
    · exact (tailCV_congr _ _ _ _ _ _ _ _ j (fun _ ↦ hq fun i hi ↦ h _ (by simp only [OsKidK.ix]; omega))
        fun i hi ↦ hts i (by omega) fun i' hi' ↦ h _ (by simp only [OsKidK.ix]; omega)).2
        (hts j hj fun i' hi' ↦ h _ (by simp only [OsKidK.ix]; omega))
  · -- the finish's: no pointer
    have e : ∀ h : List ℕ, osKVAt fs cert H name fp h K = osKV c args (fp + fs name) cur tabs H.own H.z H.e1 H.e2
        H.Sp H.lcl H.tcl res K := fun h ↦ by
      simp only [finKs, List.mem_cons, List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap,
        List.not_mem_nil, or_false] at hk
      rcases hk with rfl | ⟨l, -, rfl⟩ | ⟨l, -, rfl | rfl | rfl⟩ <;>
        simp only [osKVAt, osKV, osFinCVA_withP]
    exact ⟨fun _ ↦ by rw [e f, e g], fun _ ↦ by rw [e f, e g]⟩

end Causal

/-! ## The calls matched -/

theorem callsMatch_of {σ : Val} (D : OsKidK → KidDem) : ∀ (cs : List Call) (Ks : List OsKidK) (pre fps : List ℕ)
    (dems : List Layout) (outs : List (List E × Layout)),
    cs.length = Ks.length → fps.length = Ks.length → dems.length = Ks.length →
    OutsOk (atAllD pre (Ks.map D) fps dems) outs →
    (∀ i (h1 : i < cs.length) (h2 : i < Ks.length), cs[i].f = (D Ks[i]).f ∧ cs[i].taken = (D Ks[i]).taken ∧
      ((D Ks[i]).taken = true → cs[i].args.map σ = (D Ks[i]).args (pre ++ fps.take i) ∧
        ∀ rets Lout, (D Ks[i]).Out (pre ++ fps.take i ++ [fps.getD i 0]) rets Lout (dems.getD i []) →
          cs[i].rets.map σ = rets)) →
    CallsMatch σ cs (atAllD pre (Ks.map D) fps dems) outs
  | [], [], _, [], [], [], _, _, _, _, _ => trivial
  | [], [], _, [], [], _ :: _, _, _, _, ho, _ => by simp [atAllD, OutsOk] at ho
  | c :: cs, K :: Ks, pre, p :: ps, d :: ds, o :: os, hl1, hl2, hl3, ⟨ho1, ho⟩, h => by
    obtain ⟨h1, h2, h3⟩ := h 0 (by simp) (by simp)
    simp only [List.getElem_cons_zero, List.take_zero, List.append_nil, List.getD_cons_zero] at h1 h2 h3
    refine ⟨h1, h2, fun ht ↦ ⟨(h3 ht).1, (h3 ht).2 o.1 o.2 (ho1 ht)⟩, callsMatch_of D cs Ks (pre ++ [p]) ps ds os
      (by simpa using hl1) (by simpa using hl2) (by simpa using hl3) ho fun i h1' h2' ↦ ?_⟩
    have := h (i + 1) (by simp; omega) (by simp; omega)
    simpa [List.take_succ_cons, List.append_assoc] using this
  | [], _ :: _, _, _, _, _, hl1, _, _, _, _ | _ :: _, [], _, _, _, _, hl1, _, _, _, _ => by simp at hl1
  | _ :: _, _ :: _, _, [], _, _, _, hl2, _, _, _ => by simp at hl2
  | _ :: _, _ :: _, _, _ :: _, [], _, _, _, hl3, _, _ => by simp at hl3
  | _ :: _, _ :: _, _, _ :: _, _ :: _, [], _, _, _, ho, _ => by simp [atAllD, OutsOk] at ho
  | [], [], _, _ :: _, _, _, _, hl2, _, _, _ => by simp at hl2
  | [], [], _, [], _ :: _, _, _, _, hl3, _, _ => by simp at hl3

/-- **The body's calls are the callees'**: at a valuation running the body at the callees' pointers, its calls'
values `osCVA`'s. -/
theorem arm_kidsMatch {m ri : ℕ} (hm : m < 11) (hri : ri < 4) {name : FnId}
    {args : List E} {cur tabs : E} {xs : List E} {tgt inn res : E} {pt pt1 : List E}
    (H : OsHonestA (osCfgR m ri) args cur tabs xs tgt inn res pt pt1) (Lin : Layout) (fp : ℕ)
    (fps : List ℕ) (outs : List (List E × Layout)) (dems : List Layout)
    (hfl : fps.length = (osKidDs fs cert H name Lin fp).length)
    (hdl : dems.length = (osKidDs fs cert H name Lin fp).length)
    (ho : OutsOk (atAllD [] (osKidDs fs cert H name Lin fp) fps dems) outs) (σ : Val)
    (hR : σ (.n osRate) = ofK (addressOfIndex ri)) (_hdo : ∀ s ∈ osBodyA (osCfgR m ri), DispOk σ s)
    (hcv : ((osBodyA (osCfgR m ri)).filterMap Stmt.callVarsS).map (·.map σ) =
      osCVA (osCfgR m ri) args (fp + fs name) cur tabs H.own H.z H.e1 H.e2
        (H.Sp.withP (osPtrsOf cert (osCfgR m ri) name fp (osPkOf fs cert (osCfgR m ri) name fp fps))) H.lcl H.tcl res) :
    CallsMatch σ (((osBodyA (osCfgR m ri)).filterMap (Stmt.callSF σ)).map (Main.mkCall σ))
      (atAllD [] (osKidDs fs cert H name Lin fp) fps dems) outs := by
  have hyr := arm_yr m hm ri
  have hk := body_calls hm hri hR
  have hp := callVars_pair σ (osBodyA (osCfgR m ri))
  have hKl : (osKidDs fs cert H name Lin fp).length = (osKidKs (osCfgR m ri)).length := by simp [osKidDs]
  have htw : H.Sp.tw.length = (osCfgR m ri).yrLog := H.tw_len
  have hpl : ∀ l < (osCfgR m ri).levels.length, (osPairsA (osCfgR m ri)
      (H.Sp.withP (osPtrsOf cert (osCfgR m ri) name fp (osPkOf fs cert (osCfgR m ri) name fp fps))) l).length =
      (osLvA (osCfgR m ri) l).folds := fun l hl ↦ by
    rw [osPairsA_withP]; exact H.pairs_len l hl
  have hlen := osCVA_lenOk (osCfgR m ri) args (fp + fs name) cur tabs H.own H.z H.e1 H.e2
    (H.Sp.withP (osPtrsOf cert (osCfgR m ri) name fp (osPkOf fs cert (osCfgR m ri) name fp fps))) H.lcl H.tcl res hpl htw
  have hdec := osCVA_kinds (osCfgR m ri) args (fp + fs name) cur tabs H.own H.z H.e1 H.e2
    (H.Sp.withP (osPtrsOf cert (osCfgR m ri) name fp (osPkOf fs cert (osCfgR m ri) name fp fps))) H.lcl H.tcl res hpl htw
  have hix := osKidKs_ix (osCfgR m ri)
  rw [osKidDs] at hfl hdl ho ⊢
  rw [List.length_map] at hfl hdl
  refine callsMatch_of _ _ _ [] fps dems outs (hk.length_eq) hfl hdl ho fun i h1 h2 ↦ ?_
  have hki := hk.get h1 h2
  simp only [List.get_eq_getElem] at hki
  obtain ⟨hT, hf, ha, hr⟩ := hki
  have hvl : i < ((osBodyA (osCfgR m ri)).filterMap Stmt.callVarsS).length := by rw [hp.length_eq]; exact h1
  obtain ⟨sel, hsel⟩ := hp.get hvl h1
  simp only [List.get_eq_getElem] at hsel
  have hv := List.getElem_of_eq hcv (by simpa using hvl)
  have hl := hlen.get (by rw [← hcv]; simpa using hvl) h2
  simp only [List.get_eq_getElem] at hl
  rw [List.getElem_map] at hv
  have hcvK : (osCVA (osCfgR m ri) args (fp + fs name) cur tabs H.own H.z H.e1 H.e2
      (H.Sp.withP (osPtrsOf cert (osCfgR m ri) name fp (osPkOf fs cert (osCfgR m ri) name fp fps))) H.lcl H.tcl res)[i]'
        (by rw [← hcv]; simpa using hvl) = osKVAt fs cert H name fp fps (osKidKs (osCfgR m ri))[i] := by
    have := List.getElem_of_eq hdec (by rw [← hcv]; simpa using hvl)
    rw [this, List.getElem_map]
    rfl
  rw [hcvK] at hv hl
  rw [hsel] at hv
  have hsl : sel.length = ((osKidKs (osCfgR m ri))[i]).sig.1 := by
    have := congrArg List.length hv
    simp only [List.length_map, List.length_append] at this
    unfold LenOk at hl
    omega
  obtain ⟨hA, hRt⟩ := slice_of σ hv hsl ha
  have hixi : ((osKidKs (osCfgR m ri))[i]).ix (osCfgR m ri) = i := by
    have := List.getElem_of_eq hix (by simpa using h2)
    simpa using this
  have hmem : (osKidKs (osCfgR m ri))[i] ∈ osKidKs (osCfgR m ri) := List.getElem_mem h2
  have hcs := osKVAt_causal (fs := fs) (cert := cert) H name fp (by omega) hmem
  refine ⟨hf, hT, fun _ ↦ ⟨?_, fun rets Lout hO ↦ ?_⟩⟩
  · rw [hA, List.nil_append, osKidD_args, hixi]
    exact ((hcs _ _).1 fun j hj ↦ by rw [hixi] at hj; rw [fixK_getD hj, getD_take_lt hj]).symm
  · rw [List.nil_append, osKidD_Out] at hO
    rw [hRt, hO.1, hixi]
    refine congrArg _ ((hcs _ _).2 fun j hj ↦ ?_).symm
    rw [hixi] at hj
    rcases Nat.lt_or_ge j i with hj' | hj'
    · rw [fixK_getD hj', getD_take_lt hj']
    · rw [show j = i by omega, fixK_getD_self]

end
end LeanVM.Guest.B1.Arm
