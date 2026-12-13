/-
  LeanVM.Guest.B1.Place.ArmKidsMem

  `open_stacked`'s callees with demands: their returned runs and their words, held.
-/

module

public import LeanVM.Guest.B1.Place.ArmKids
import Mathlib.Data.List.GetD

/-!
# The arm's callees' runs and words

`arm_kidRuns`: the callees' returned runs, held where their returned layouts and the frame runs are; `arm_kidLins`:
the callees' words held and in the caller's regions or the earlier callees', the queries' cells with the windows'
pointers.
-/

namespace LeanVM.Guest.B1.Arm

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Guest.B1 LeanVM.Guest.B1.Whir
open LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier hiding Layout
open LeanVM.Guest.B1.Main (Layout MemL RegionL)

@[expose] public section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ} {κ : ℕ}

/-! ## Callees with demands, placed -/

/-- **A placed call's results**: call `k` placed at `fps`'s `k`-th pointer after the earlier ones, with its demand,
its results `outs`' `k`-th. -/
theorem atAllD_out : ∀ (pre : List ℕ) (ks : List KidDem) (fps : List ℕ) (dems : List Layout)
    (outs : List (List E × Layout)), fps.length = ks.length → dems.length = ks.length →
    OutsOk (atAllD pre ks fps dems) outs → ∀ k (hk : k < ks.length), ks[k].taken = true →
      ks[k].Out (pre ++ fps.take k ++ [fps.getD k 0]) (outs.getD k ([], [])).1 (outs.getD k ([], [])).2
        (dems.getD k [])
  | _, [], _, _, _, _, _, _, _, hk, _ => absurd hk (by simp)
  | _, _ :: _, [], _, _, hl, _, _, _, _, _ => by simp at hl
  | _, _ :: _, _ :: _, [], _, _, hd, _, _, _, _ => by simp at hd
  | _, _ :: _, _ :: _, _ :: _, [], _, _, h, _, _, _ => by simp [atAllD, OutsOk] at h
  | pre, K :: ks, p :: ps, d :: ds, o :: os, hl, hd, h, k, hk, ht => by
    simp only [atAllD, OutsOk] at h
    cases k with
    | zero => simpa [KidDem.at] using h.1 ht
    | succ k =>
      have := atAllD_out (pre ++ [p]) ks ps ds os (by simpa using hl) (by simpa using hd) h.2 k
        (by simpa using hk) ht
      simpa using this

/-- **A placed call's returned layout is among the entered calls'.** -/
theorem atAllD_takenOuts : ∀ (pre : List ℕ) (ks : List KidDem) (fps : List ℕ) (dems : List Layout)
    (outs : List (List E × Layout)), fps.length = ks.length → dems.length = ks.length →
    ∀ k (hk : k < ks.length), ks[k].taken = true →
      ∀ q ∈ (outs.getD k ([], [])).2, q ∈ takenOuts (atAllD pre ks fps dems) outs
  | _, [], _, _, _, _, _, _, hk, _ => absurd hk (by simp)
  | _, _ :: _, [], _, _, hl, _, _, _, _ => by simp at hl
  | _, _ :: _, _ :: _, [], _, _, hd, _, _, _ => by simp at hd
  | _, _ :: _, _ :: _, _ :: _, [], _, _, _, _, _ => by simp
  | pre, K :: ks, p :: ps, d :: ds, o :: os, hl, hd, k, hk, ht => by
    intro q hq
    simp only [atAllD, takenOuts, List.mem_append]
    cases k with
    | zero =>
      left
      simp only [List.getElem_cons_zero] at ht
      simpa [KidDem.at, ht] using hq
    | succ k =>
      exact Or.inr (atAllD_takenOuts (pre ++ [p]) ks ps ds os (by simpa using hl) (by simpa using hd) k
        (by simpa using hk) ht q (by simpa using hq))

/-- **The placed calls' words held**, each call's. -/
theorem atAllD_lins {rd : Reader} : ∀ (pre : List ℕ) (ks : List KidDem) (fps : List ℕ) (dems : List Layout),
    fps.length = ks.length → dems.length = ks.length →
    (∀ k (hk : k < ks.length), MemL rd (ks[k].Lin (pre ++ fps.take k ++ [fps.getD k 0]) ++ dems.getD k [])) →
      MemL rd (Kid.lins (atAllD pre ks fps dems))
  | _, [], _, _, _, _, _ => by simp [atAllD, Kid.lins, MemL]
  | _, _ :: _, [], _, hl, _, _ => by simp at hl
  | _, _ :: _, _ :: _, [], _, hd, _ => by simp at hd
  | pre, K :: ks, p :: ps, d :: ds, hl, hd, h => by
    simp only [atAllD, Kid.lins, List.flatMap_cons] at h ⊢
    have h0 := h 0 (by simp)
    simp only [List.getElem_cons_zero] at h0
    refine Main.memL_append.mpr ⟨?_, ?_⟩
    · cases hK : K.taken
      · simpa [KidDem.at, hK] using (Main.memL_append.mp h0).1
      · simpa [KidDem.at, hK] using h0
    exact atAllD_lins (pre ++ [p]) ks ps ds (by simpa using hl) (by simpa using hd) fun k hk ↦ by
      have h1 := h (k + 1) (by simpa using hk)
      simp only [List.getElem_cons_succ] at h1
      simpa using h1

/-- **The placed calls' words in the caller's regions or the earlier entered calls'.** -/
theorem atAllD_regionsOk {R : ℕ → Prop} : ∀ (pre : List ℕ) (ks : List KidDem) (fps : List ℕ) (dems : List Layout)
    (outs : List (List E × Layout)) (Dacc : ℕ → Prop), fps.length = ks.length → dems.length = ks.length →
    (∀ k (hk : k < ks.length), ks[k].taken = true → ∀ i,
      RegionL (ks[k].Lin (pre ++ fps.take k ++ [fps.getD k 0]) ++ dems.getD k []) i →
        R i ∨ Dacc i ∨ ∃ j, ∃ hj : j < k, ks[j].taken = true ∧ RegionL (outs.getD j ([], [])).2 i) →
      RegionsOk R Dacc (atAllD pre ks fps dems) outs
  | _, [], _, _, _, _, _, _, _ => by simp [atAllD, RegionsOk]
  | _, _ :: _, [], _, _, _, hl, _, _ => by simp at hl
  | _, _ :: _, _ :: _, [], _, _, _, hd, _ => by simp at hd
  | _, _ :: _, _ :: _, _ :: _, [], _, _, _, _ => by simp [atAllD, RegionsOk]
  | pre, K :: ks, p :: ps, d :: ds, o :: os, Dacc, hl, hd, h => by
    simp only [atAllD, RegionsOk]
    refine ⟨fun ht i hi ↦ ?_, atAllD_regionsOk (pre ++ [p]) ks ps ds os _ (by simpa using hl) (by simpa using hd)
      fun k hk ht i hi ↦ ?_⟩
    · rcases h 0 (by simp) ht i (by simp only [KidDem.at] at ht; simpa [KidDem.at, ht] using hi)
        with h | h | ⟨j, hj, -⟩
      · exact Or.inl h
      · exact Or.inr h
      · omega
    · rcases h (k + 1) (by simpa using hk) ht i (by simpa using hi) with h | h | ⟨j, hj, hjt, hjr⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl (Or.inl h))
      · cases j with
        | zero => exact Or.inr (Or.inl (Or.inr ⟨hjt, by simpa using hjr⟩))
        | succ j => exact Or.inr (Or.inr ⟨j, by omega, by simpa using hjt, by simpa using hjr⟩)

/-! ## The arm's calls, placed -/

theorem osKidKs_ix_get (c : OsCfg) {k : ℕ} (hk : k < (osKidKs c).length) : ((osKidKs c)[k]).ix c = k := by
  have e := congrArg (·[k]?) (osKidKs_ix c)
  simp only [List.getElem?_map, List.getElem?_eq_getElem hk, List.getElem?_range hk, Option.map_some,
    Option.some.injEq] at e
  exact e

theorem osKidKs_get_of_mem {c : OsCfg} {K : OsKidK} (hK : K ∈ osKidKs c) :
    ∃ h : K.ix c < (osKidKs c).length, (osKidKs c)[K.ix c] = K := by
  obtain ⟨hlt, hget⟩ := osKidKs_getD_ix hK
  exact ⟨hlt, by rw [← List.getD_eq_getElem _ (.asg 0) hlt]; exact hget⟩

theorem mem_osKidKs_lv {c : OsCfg} {l : ℕ} (hl : l < c.levels.length) {K : OsKidK} (hK : K ∈ osLvKs c l) :
    K ∈ osKidKs c := by
  unfold osKidKs
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ (List.mem_flatMap.mpr ⟨l, List.mem_range.mpr hl, hK⟩)))))

theorem mem_osKidKs_rnd {c : OsCfg} {l j : ℕ} (hl : l < c.levels.length) (hj : j < (osLvA c l).folds) :
    OsKidK.rnd l j ∈ osKidKs c :=
  mem_osKidKs_lv hl (List.mem_append_left _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩))

theorem mem_osKidKs_om {c : OsCfg} {l : ℕ} (hl : l < c.levels.length) (hy : l = c.yrLevel) :
    OsKidK.om l ∈ osKidKs c :=
  mem_osKidKs_lv hl (by simp [osLvKs, hy])

theorem mem_osKidKs_lp {c : OsCfg} {l : ℕ} (hl : l < c.levels.length) : OsKidK.lp l ∈ osKidKs c :=
  mem_osKidKs_lv hl (by unfold osLvKs; split_ifs <;> simp)

theorem mem_osKidKs_spf {c : OsCfg} {l : ℕ} (hl : l < c.levels.length) (hy : l ≠ c.yrLevel) :
    OsKidK.spf l ∈ osKidKs c :=
  mem_osKidKs_lv hl (by simp [osLvKs, hy])

theorem mem_osKidKs_otr {c : OsCfg} {j : ℕ} (hj : j < c.yrLog) : OsKidK.otr j ∈ osKidKs c := by
  unfold osKidKs
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩))))

/-- A level's `level_positions` call is its own. -/
theorem lp_mem_osLvKs {c : OsCfg} {l l' : ℕ} (h : OsKidK.lp l ∈ osLvKs c l') : l = l' := by
  unfold osLvKs at h
  split_ifs at h <;> simpa using h

/-- A `level_positions` call is of a level. -/
theorem lt_of_mem_osKidKs_lp {c : OsCfg} {l : ℕ} (h : OsKidK.lp l ∈ osKidKs c) : l < c.levels.length := by
  simp only [osKidKs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap,
    List.mem_range, List.mem_map] at h
  rcases h with ((((h | ⟨l', hl', hK⟩) | ⟨_, _, h⟩) | h) | ⟨_, _, h⟩) | ⟨_, _, h⟩
  · rcases h with h | h <;> cases h
  · exact lp_mem_osLvKs hK ▸ hl'
  · cases h
  · cases h
  · cases h
  · rcases h with h | h | h <;> cases h

section Kids

variable {c : OsCfg} {args : List E} {cur tabs : E} {xs : List E} {tgt inn res : E} {pt pt1 : List E}

/-- **Call `k`'s results and demand**: its kind's returned runs and demand at its frame pointer. -/
theorem kid_out (H : OsHonestA c args cur tabs xs tgt inn res pt pt1) {name : FnId} {Lin : Layout} {fp : ℕ}
    {fps : List ℕ} {dems : List Layout} {outs : List (List E × Layout)}
    (hfl : fps.length = (osKidDs fs cert H name Lin fp).length)
    (hdl : dems.length = (osKidDs fs cert H name Lin fp).length)
    (ho : OutsOk (atAllD [] (osKidDs fs cert H name Lin fp) fps dems) outs) {k : ℕ} (hk : k < (osKidKs c).length) :
    (outs.getD k ([], [])).2 = ((osKidKs c)[k]).lout fs cert H (fps.getD k 0) ∧
      dems.getD k [] = ((osKidKs c)[k]).dem fs cert c (fp + fs name) (fps.getD k 0) := by
  have hk' : k < (osKidDs fs cert H name Lin fp).length := by rw [osKidDs, List.length_map]; exact hk
  have h := atAllD_out [] _ fps dems outs hfl hdl ho k hk' (by simp [osKidDs, osKidD])
  simp only [osKidDs, List.getElem_map, List.nil_append] at h
  rw [osKidD_Out] at h
  exact ⟨h.2.1, h.2.2⟩

/-- **A call's returned runs are among the entered calls'.** -/
theorem kid_lout_mem (H : OsHonestA c args cur tabs xs tgt inn res pt pt1) {name : FnId} {Lin : Layout} {fp : ℕ}
    {fps : List ℕ} {dems : List Layout} {outs : List (List E × Layout)}
    (hfl : fps.length = (osKidDs fs cert H name Lin fp).length)
    (hdl : dems.length = (osKidDs fs cert H name Lin fp).length)
    (ho : OutsOk (atAllD [] (osKidDs fs cert H name Lin fp) fps dems) outs) {K : OsKidK} (hK : K ∈ osKidKs c) :
    ∀ q ∈ K.lout fs cert H (fps.getD (K.ix c) 0), q ∈ takenOuts (atAllD [] (osKidDs fs cert H name Lin fp) fps dems)
      outs := by
  obtain ⟨hlt, hK'⟩ := osKidKs_get_of_mem hK
  intro q hq
  have h := (kid_out H hfl hdl ho hlt).1
  rw [hK'] at h
  refine atAllD_takenOuts [] _ fps dems outs hfl hdl (K.ix c) (by simpa [osKidDs] using hlt)
    (by simp [osKidDs, osKidD]) q ?_
  rw [h]
  exact hq

end Kids

/-! ## The returned runs' states -/

theorem osMsgOutA_withP (c : OsCfg) (Sp : OsSpD) (P : OsPtrs) :
    osMsgOutA c (Sp.withP P) = osMsgOutA c Sp := by
  unfold osMsgOutA
  rw [osLvStA_withP]
  rfl

theorem osTailStA_withP (c : OsCfg) (Sp : OsSpD) (P : OsPtrs) (j : ℕ) :
    osTailStA c (Sp.withP P) j = osTailStA c Sp j := by
  unfold osTailStA
  rw [osLvStA_withP]
  rfl

private theorem sqStates_succ' : ∀ (n : ℕ) (S : KeccakState), sqStates S (n + 1) = sqStates (⟨S, []⟩ : Fs).perm n
  | 0, S => (sqStates.eq_2 S 0).trans (by rw [sqStates.eq_1, sqStates.eq_1])
  | n + 1, S => by
    rw [sqStates.eq_2 S (n + 1), sqStates_succ' n S, sqStates.eq_2 _ n]

/-- The squeezes' states, the loop's. -/
theorem sqStateD_eq : ∀ (n : ℕ) (S : KeccakState), sqStateD S n = sqStates S n
  | 0, S => by rw [sqStates.eq_1]; rfl
  | n + 1, S => by
    rw [sqStates_succ', ← sqStateD_eq n]
    simp only [sqStateD, Fs.squeezeN_succ, Fs.squeeze]

/-- **`level_positions`' last row, of two squeezes or more, is the loop's last output run.** -/
theorem lpLast_run {name loop : FnId} {S d cd : ℕ} {S0 : KeccakState} {w : ℕ → E} {p : ℕ} {t0 : E} (hS : 2 ≤ S) :
    ∃ i, lpLast fs cert name loop S d cd p t0 = ofK (addressOfIndex i) ∧
      (i, cellsList (sqStateD S0 (S - 1))) ∈ lpRuns fs cert name loop S d cd S0 w p := by
  obtain ⟨s, rfl⟩ : ∃ s, S = s + 2 := ⟨S - 2, by omega⟩
  refine ⟨sqRunT fs cert loop (lpLoopAt fs name (s + 2) d cd p) s, rfl, ?_⟩
  rw [sqStateD_eq]
  unfold lpRuns sqGroupRuns sqLoopRuns sqStRuns
  refine List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr ⟨s, List.mem_range.mpr (by omega), ?_⟩))
  simp only [Nat.zero_add, show s + 2 - 1 = s + 1 by omega]
  rfl

theorem lpLast_one {name loop : FnId} {d cd p : ℕ} {t0 : E} : lpLast fs cert name loop 1 d cd p t0 = t0 := rfl

/-- **The callees' returned runs, held**, at the pointers they give, the final level among the levels and every
level squeezing. -/
theorem osKidRuns {c : OsCfg} {name : FnId} {args : List E} {cur tabs : E} {xs : List E} {tgt inn res : E}
    {pt pt1 : List E} (H : OsHonestA c args cur tabs xs tgt inn res pt pt1) (hyl : c.yrLevel < c.levels.length)
    (hsq : ∀ l < c.levels.length, 1 ≤ (osLvA c l).squeezes) (Lin : Layout) (fp : ℕ)
    (fps : List ℕ) (outs : List (List E × Layout)) (dems : List Layout)
    (hfl : fps.length = (osKidDs fs cert H name Lin fp).length)
    (hdl : dems.length = (osKidDs fs cert H name Lin fp).length)
    (ho : OutsOk (atAllD [] (osKidDs fs cert H name Lin fp) fps dems) outs) (rd : Reader)
    (hfr : MemL rd (osFrL cert c name H.Sp fp))
    (hto : MemL rd (takenOuts (atAllD [] (osKidDs fs cert H name Lin fp) fps dems) outs)) :
    OsKidRunsA rd c (H.Sp.withP (osPtrsOf cert c name fp (osPkOf fs cert c name fp fps))) := by
  have hM : ∀ K ∈ osKidKs c, MemL rd (K.lout fs cert H (fps.getD (K.ix c) 0)) :=
    fun K hK q hq ↦ hto q (kid_lout_mem H hfl hdl ho hK q hq)
  have hfrm : ∀ j < 3 * c.yrLevel,
      RunHeld rd (ofK (addressOfIndex (osFrI cert c name fp j))) (osFrW c H.Sp j) :=
    fun j hj ↦ runHeld_of_memL hfr (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)
  -- level `l`'s round `j`'s returned run
  have hrnd : ∀ l < c.levels.length, ∀ j < (osPairsA c H.Sp l).length,
      RunHeld rd (((List.range (osLvA c l).folds).map
          (fun j ↦ (OsKidK.rnd l j).ptrAt cert c (fps.getD (osLvIx c l + j) 0))).getD j 0)
        (osRndStA (osPairsA c H.Sp l) (osLvStA c H.Sp l) (j + 1)) := by
    intro l hl j hj
    have hjf : j < (osLvA c l).folds := by rw [← H.pairs_len l hl]; exact hj
    rw [List.getD_eq_getElem _ _ (by simpa using hjf), List.getElem_map, List.getElem_range]
    exact runHeld_of_memL (hM (.rnd l j) (mem_osKidKs_rnd hl hjf)) (List.mem_singleton_self _)
  refine ⟨fun l hl ↦ ⟨fun j hj ↦ ?_, ?_, ?_⟩, fun j hj ↦ ?_, ?_, ?_, fun j hj ↦ ?_⟩
  · have hne : l ≠ c.yrLevel := by omega
    have h := hrnd l (by omega) j (by rw [osPairsA, ite_eq_right hne]; exact hj)
    rw [osPairsA, ite_eq_right hne] at h
    rw [osLvStA_withP]
    exact h
  · have hne : l ≠ c.yrLevel := by omega
    have h := runHeld_of_memL (hM (.spf l) (mem_osKidKs_spf (by omega) hne)) (List.mem_singleton_self _)
    rw [osLvStA_withP]
    exact h
  · have hne : l ≠ c.yrLevel := by omega
    have hS1 := hsq l (by omega)
    show PtrAt rd (lpLast fs cert (osPositionsName (osLvA c l)) (lpLoopA c l) (osLvA c l).squeezes
      (osLvA c l).depth (osLvA c l).capDepth (fps.getD (osLpIx c l) 0) (osFrP cert c name fp (3 * l + 1)))
      (sqStateD ((H.Sp.mid l).S2 (osLvA c l) (osLvStA c (H.Sp.withP _) l) 0) ((osLvA c l).squeezes - 1))
    rw [osLvStA_withP]
    rcases Nat.lt_or_ge (osLvA c l).squeezes 2 with h2 | h2
    · have e1 : (osLvA c l).squeezes = 1 := by omega
      rw [e1, lpLast_one]
      have h := hfrm (3 * l + 1) (by omega)
      rw [osFrW, ite_eq_right (by omega), ite_eq_left (by omega), show (3 * l + 1) / 3 = l by omega] at h
      exact h.ptrAt
    · obtain ⟨i, hi, hmem⟩ := lpLast_run (fs := fs) (cert := cert) (name := osPositionsName (osLvA c l))
        (loop := lpLoopA c l) (d := (osLvA c l).depth) (cd := (osLvA c l).capDepth) (S0 := (osLvDA c H.Sp l).S)
        (w := sqSample (osLvDA c H.Sp l).w0 (osLvDA c H.Sp l).S) (p := fps.getD (osLpIx c l) 0)
        (t0 := osFrP cert c name fp (3 * l + 1)) h2
      rw [hi]
      have h := runHeld_of_memL (hM (.lp l) (mem_osKidKs_lp (by omega))) hmem
      simp only [osLvDA, ite_eq_right hne] at h
      exact h.ptrAt
  · have h := hrnd c.yrLevel hyl j (by rw [osPairsA, ite_eq_left rfl]; exact hj)
    rw [osPairsA, ite_eq_left rfl] at h
    rw [osLvStA_withP]
    exact h
  · have h := runHeld_of_memL (hM (.om c.yrLevel) (mem_osKidKs_om hyl rfl)) (List.mem_singleton_self _)
    rw [osMsgOutA_withP]
    exact h
  · have hS1 := hsq _ hyl
    show PtrAt rd (lpLast fs cert (osPositionsName (osLvA c c.yrLevel)) (lpLoopA c c.yrLevel)
      (osLvA c c.yrLevel).squeezes (osLvA c c.yrLevel).depth (osLvA c c.yrLevel).capDepth
      (fps.getD (osLpIx c c.yrLevel) 0)
      ((OsKidK.om c.yrLevel).ptrAt cert c (fps.getD (osMsgIx c c.yrLevel) 0)))
      (sqStateD (H.Sp.fin.S2 (osLvStA c (H.Sp.withP _) c.yrLevel) 0) ((osLvA c c.yrLevel).squeezes - 1))
    rw [osLvStA_withP]
    have hom := runHeld_of_memL (hM (.om c.yrLevel) (mem_osKidKs_om hyl rfl)) (List.mem_singleton_self _)
    rcases Nat.lt_or_ge (osLvA c c.yrLevel).squeezes 2 with h2 | h2
    · have e1 : (osLvA c c.yrLevel).squeezes = 1 := by omega
      rw [e1, lpLast_one]
      exact hom.ptrAt
    · obtain ⟨i, hi, hmem⟩ := lpLast_run (fs := fs) (cert := cert)
        (name := osPositionsName (osLvA c c.yrLevel)) (loop := lpLoopA c c.yrLevel)
        (d := (osLvA c c.yrLevel).depth) (cd := (osLvA c c.yrLevel).capDepth)
        (S0 := (osLvDA c H.Sp c.yrLevel).S)
        (w := sqSample (osLvDA c H.Sp c.yrLevel).w0 (osLvDA c H.Sp c.yrLevel).S)
        (p := fps.getD (osLpIx c c.yrLevel) 0)
        (t0 := (OsKidK.om c.yrLevel).ptrAt cert c (fps.getD (osMsgIx c c.yrLevel) 0)) h2
      rw [hi]
      have h := runHeld_of_memL (hM (.lp _) (mem_osKidKs_lp hyl)) hmem
      simp only [osLvDA] at h
      exact h.ptrAt
  · have h := runHeld_of_memL (hM (.otr j) (mem_osKidKs_otr hj)) (List.mem_singleton_self _)
    rw [osTailStA_withP]
    have e : (H.Sp.withP (osPtrsOf cert c name fp (osPkOf fs cert c name fp fps))).ts.getD j 0 =
        (OsKidK.otr j).ptrAt cert c (fps.getD (osTlIx c + j) 0) := by
      show ((List.range c.yrLog).map _).getD j 0 = _
      rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map, List.getElem_range]
    rw [e]
    exact h

/-- **An arm's callees' returned runs, held**, at the pointers they give. -/
theorem arm_kidRuns {m ri : ℕ} (hm : m < 11) (hri : ri < 4) {name : FnId}
    {args : List E} {cur tabs : E} {xs : List E} {tgt inn res : E} {pt pt1 : List E}
    (H : OsHonestA (osCfgR m ri) args cur tabs xs tgt inn res pt pt1) (Lin : Layout) (fp : ℕ)
    (fps : List ℕ) (outs : List (List E × Layout)) (dems : List Layout)
    (hfl : fps.length = (osKidDs fs cert H name Lin fp).length)
    (hdl : dems.length = (osKidDs fs cert H name Lin fp).length)
    (ho : OutsOk (atAllD [] (osKidDs fs cert H name Lin fp) fps dems) outs) (rd : Reader)
    (hfr : MemL rd (osFrL cert (osCfgR m ri) name H.Sp fp))
    (hto : MemL rd (takenOuts (atAllD [] (osKidDs fs cert H name Lin fp) fps dems) outs)) :
    OsKidRunsA rd (osCfgR m ri) (H.Sp.withP (osPtrsOf cert (osCfgR m ri) name fp
      (osPkOf fs cert (osCfgR m ri) name fp fps))) :=
  osKidRuns H (armBody_ok ri hm).2.2.2.2 (fun l hl ↦ (armLv_ok hm hri l hl).2.2.2.2.2.2.1) Lin fp fps outs dems
    hfl hdl ho rd hfr hto

/-- **The callees' words held and in the caller's regions or the earlier callees'**, the queries' cells with the
windows' pointers where the callees put `level_positions`. -/
theorem arm_kidLins {m ri : ℕ} (hm : m < 11) (hri : ri < 4) (_hκ : 11 ≤ κ) {name : FnId}
    {args : List E} {cur tabs : E} {xs : List E} {tgt inn res : E} {pt pt1 : List E}
    (H : OsHonestA (osCfgR m ri) args cur tabs xs tgt inn res pt pt1) {Lin : Layout}
    (_hLin : ∀ rd, LowDef κ rd → MemL rd Lin →
      ReadsAt rd cur xs ∧ WinTabs rd tabs ∧ PtrAt rd H.Sp.fs0 H.Sp.S0) (fp : ℕ)
    (fps : List ℕ) (outs : List (List E × Layout)) (dems : List Layout)
    (hfl : fps.length = (osKidDs fs cert H name Lin fp).length)
    (hdl : dems.length = (osKidDs fs cert H name Lin fp).length)
    (_hge : ∀ p ∈ fps, fp + fs name + (osSizesL (osCfgR m ri)).sum ≤ p)
    (ho : OutsOk (atAllD [] (osKidDs fs cert H name Lin fp) fps dems) outs) (rd : Reader) (_hl : LowDef κ rd)
    (hfr : MemL rd (osFrL cert (osCfgR m ri) name H.Sp fp))
    (hb : MemL rd (bufL (fp + fs name) (osSizesL (osCfgR m ri))
      (H.own.set osIxQposA (osOwnQ fs cert (osCfgR m ri) H.own fps))))
    (hL : MemL rd Lin) (ht : MemL rd (takenOuts (atAllD [] (osKidDs fs cert H name Lin fp) fps dems) outs)) :
    MemL rd (Kid.lins (atAllD [] (osKidDs fs cert H name Lin fp) fps dems)) ∧
      RegionsOk (fun i ↦ RegionL Lin i ∨ RegionL (osFrL cert (osCfgR m ri) name H.Sp fp) i ∨
          RegionL (bufL (fp + fs name) (osSizesL (osCfgR m ri))
            (H.own.set osIxQposA (osOwnQ fs cert (osCfgR m ri) H.own fps))) i)
        (fun _ ↦ False) (atAllD [] (osKidDs fs cert H name Lin fp) fps dems) outs := by
  have hyl := (armBody_ok ri hm).2.2.2.2
  have hLv := armLv_ok hm hri
  have hl' : H.own.length = (osSizesL (osCfgR m ri)).length := H.own_len.length_eq
  have hSL := osSizesL_length (osCfgR m ri)
  have h10 : osIxQposA < (osSizesL (osCfgR m ri)).length := by simp only [osIxQposA]; omega
  have hW := osOwnQ_lenW H.own_len
  have hQl := osOwnQ_length (fs := fs) (cert := cert) hm hri H.own_len fps
  have hF : qWins ≤ qFold := by decide
  have hlk : MemL rd (osLkA (osCfgR m ri) (fp + fs name) H.own Lin) :=
    memL_osLkA hl' h10 (osOwnQ_take hm hri H.own_len fps) (osOwnQ_drop hm hri H.own_len fps) hb hL
  have hQmem := bufL_set_mem (b := fp + fs name) hl' h10 (osOwnQ fs cert (osCfgR m ri) H.own fps)
  have hQr : ReadsAt rd (ofK (addressOfIndex (baseA (osCfgR m ri) (fp + fs name) osIxQposA)))
      (osOwnQ fs cert (osCfgR m ri) H.own fps) := hb _ hQmem
  -- the windows' pointers in the queries' cells
  have hwin : ∀ l < (osCfgR m ri).levels.length,
      MemL rd (winW fs cert (osCfgR m ri) (fp + fs name) l (fps.getD (osLpIx (osCfgR m ri) l) 0)) ∧
        ∀ p i, RegionL (winW fs cert (osCfgR m ri) (fp + fs name) l p) i →
          RegionL (bufL (fp + fs name) (osSizesL (osCfgR m ri))
            (H.own.set osIxQposA (osOwnQ fs cert (osCfgR m ri) H.own fps))) i := by
    intro l hl
    have hpo := (hLv l hl).2.2.2.1
    refine ⟨?_, fun p i hi ↦ ?_⟩
    · have hA : ((H.own.getD osIxQposA []).take qWins).length = qWins := by
        rw [List.length_take]; omega
      have h1 := (Main.readsAt_append'.mp (Main.readsAt_append'.mp (by unfold osOwnQ at hQr; exact hQr)).1).2
      rw [hA, ofK_addr_mul_gen_pow] at h1
      have h2 := memL_qbp_slice h1 hl (by rw [winPtrsA_length])
      rw [← hpo] at h2
      exact h2
    · obtain ⟨q, hq, h1, h2⟩ := hi
      simp only [winW, List.mem_singleton] at hq
      subst hq
      simp only [winPtrsA_length] at h1 h2
      have := osPos_take_add_le hl
      simp only [osPosN] at this
      refine ⟨_, hQmem, ?_, ?_⟩
      · show baseA (osCfgR m ri) (fp + fs name) osIxQposA ≤ i
        omega
      · show i < baseA (osCfgR m ri) (fp + fs name) osIxQposA + (osOwnQ fs cert (osCfgR m ri) H.own fps).length
        rw [hQl, hW]
        omega
  -- a call's demand
  have hdem : ∀ K ∈ osKidKs (osCfgR m ri),
      MemL rd (K.dem fs cert (osCfgR m ri) (fp + fs name) (fps.getD (K.ix (osCfgR m ri)) 0)) ∧
        ∀ i, RegionL (K.dem fs cert (osCfgR m ri) (fp + fs name) (fps.getD (K.ix (osCfgR m ri)) 0)) i →
          RegionL (bufL (fp + fs name) (osSizesL (osCfgR m ri))
            (H.own.set osIxQposA (osOwnQ fs cert (osCfgR m ri) H.own fps))) i := by
    intro K hK
    cases K with
    | lp l =>
      have hl := lt_of_mem_osKidKs_lp hK
      exact ⟨(hwin l hl).1, (hwin l hl).2 _⟩
    | _ => exact ⟨fun _ h ↦ by simp [OsKidK.dem] at h, fun _ ⟨_, h, _⟩ ↦ by simp [OsKidK.dem] at h⟩
  -- the calls before call `k`
  have hprev : ∀ k ≤ (osKidKs (osCfgR m ri)).length,
      MemL rd (osPrevL fs cert H (fp + fs name) (fps.take k) k) ∧
        ∀ i, RegionL (osPrevL fs cert H (fp + fs name) (fps.take k) k) i →
          RegionL (bufL (fp + fs name) (osSizesL (osCfgR m ri))
            (H.own.set osIxQposA (osOwnQ fs cert (osCfgR m ri) H.own fps))) i ∨
          ∃ j < k, RegionL (outs.getD j ([], [])).2 i := by
    intro k hk
    have hj : ∀ j < k, ∃ hjl : j < (osKidKs (osCfgR m ri)).length,
        (osKidKs (osCfgR m ri)).getD j (.asg 0) = (osKidKs (osCfgR m ri))[j] ∧
        (fps.take k).getD j 0 = fps.getD j 0 ∧ ((osKidKs (osCfgR m ri))[j]).ix (osCfgR m ri) = j := fun j hj ↦
      ⟨by omega, List.getD_eq_getElem _ _ _, by simp [List.getD_eq_getElem?_getD, hj], osKidKs_ix_get _ _⟩
    refine ⟨fun q hq ↦ ?_, fun i ⟨q, hq, h1, h2⟩ ↦ ?_⟩
    · obtain ⟨j, hj', hq⟩ := List.mem_flatMap.mp hq
      rw [List.mem_range] at hj'
      obtain ⟨hjl, e1, e2, e3⟩ := hj j hj'
      rw [e1, e2] at hq
      have hK := List.getElem_mem hjl
      rcases List.mem_append.mp hq with hq | hq
      · have hm' := kid_lout_mem H hfl hdl ho hK
        rw [e3] at hm'
        exact ht q (hm' q hq)
      · have := (hdem _ hK).1
        rw [e3] at this
        exact this q hq
    · obtain ⟨j, hj', hq⟩ := List.mem_flatMap.mp hq
      rw [List.mem_range] at hj'
      obtain ⟨hjl, e1, e2, e3⟩ := hj j hj'
      rw [e1, e2] at hq
      have hK := List.getElem_mem hjl
      rcases List.mem_append.mp hq with hq | hq
      · have ho' := (kid_out H hfl hdl ho hjl).1
        exact Or.inr ⟨j, hj', q, by rw [ho']; exact hq, h1, h2⟩
      · have := (hdem _ hK).2 i
        rw [e3] at this
        exact Or.inl (this ⟨q, hq, h1, h2⟩)
  -- call `k`'s words
  have hLinK : ∀ k (hk : k < (osKidDs fs cert H name Lin fp).length),
      (osKidDs fs cert H name Lin fp)[k].Lin ([] ++ fps.take k ++ [fps.getD k 0]) ++ dems.getD k [] =
        osLkA (osCfgR m ri) (fp + fs name) H.own Lin ++ osFrL cert (osCfgR m ri) name H.Sp fp ++
          osPrevL fs cert H (fp + fs name) (fps.take k) k ++
          ((osKidKs (osCfgR m ri))[k]'(by simpa [osKidDs] using hk)).dem fs cert (osCfgR m ri) (fp + fs name)
            (fps.getD k 0) := by
    intro k hk
    have hk' : k < (osKidKs (osCfgR m ri)).length := by simpa [osKidDs] using hk
    rw [(kid_out H hfl hdl ho hk').2]
    simp only [osKidDs, List.getElem_map, List.nil_append]
    rw [osKidD_Lin, osKidKs_ix_get _ hk']
  refine ⟨atAllD_lins [] _ fps dems hfl hdl fun k hk ↦ ?_,
    atAllD_regionsOk [] _ fps dems outs _ hfl hdl fun k hk _ i hi ↦ ?_⟩
  · have hk' : k < (osKidKs (osCfgR m ri)).length := by simpa [osKidDs] using hk
    rw [hLinK k hk]
    have hd := (hdem _ (List.getElem_mem hk')).1
    rw [osKidKs_ix_get _ hk'] at hd
    exact Main.memL_append.mpr ⟨Main.memL_append.mpr ⟨Main.memL_append.mpr ⟨hlk, hfr⟩,
      (hprev k hk'.le).1⟩, hd⟩
  · have hk' : k < (osKidKs (osCfgR m ri)).length := by simpa [osKidDs] using hk
    rw [hLinK k hk] at hi
    rcases os_regionL_append hi with hi | hi
    · rcases os_regionL_append hi with hi | hi
      · rcases os_regionL_append hi with hi | hi
        · rcases regionL_osLkA hl' h10 hQl hi with hi | hi
          · exact Or.inl (Or.inl hi)
          · exact Or.inl (Or.inr (Or.inr hi))
        · exact Or.inl (Or.inr (Or.inl hi))
      · rcases (hprev k hk'.le).2 i hi with hi | ⟨j, hj, hi⟩
        · exact Or.inl (Or.inr (Or.inr hi))
        · exact Or.inr (Or.inr ⟨j, hj, by simp [osKidDs, osKidD], hi⟩)
    · have hd := (hdem _ (List.getElem_mem hk')).2 i
      rw [osKidKs_ix_get _ hk'] at hd
      exact Or.inl (Or.inr (Or.inr (hd hi)))

end
end LeanVM.Guest.B1.Arm
