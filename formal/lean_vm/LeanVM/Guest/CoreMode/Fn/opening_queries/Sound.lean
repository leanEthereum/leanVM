/-
  LeanVM.Guest.CoreMode.Fn.opening_queries.Sound

  `opening_queries`'s own routing facts and families, sound (`CoreMode/FnReg.lean`): its exponent facts, carried down
  from its callers (`EndExec.expOk_of_carry`); its window family on the level its loops are handed (`oqQ_all`), its
  parity family on its own path; its, its loops' and the level-0 rows' functions' semantic contracts' obligations, from
  the level's marks at their instances (`oqM_all`).
-/

module

import LeanVM.Guest.CoreMode.Fam.ResExpC
public import LeanVM.Guest.CoreMode.Fn.opening_queries.Data
public import LeanVM.Guest.CoreMode.Fn.opening_queries.Fam
public import LeanVM.Guest.CoreMode.Fn.opening_queries.ResWin
import LeanVM.Guest.CoreMode.Fn.opening_queries.OqQ
import LeanVM.Guest.CoreMode.Fn.opening_queries.OqM
public import LeanVM.Guest.CoreMode.Fn.opening_queries.SemAt
import LeanVM.Guest.CoreMode.Fam.SemReg
public import LeanVM.Guest.EndExecCoreFn
import LeanVM.Guest.CoreMode.Fn.opening_queries.SemL0
import LeanVM.Guest.CoreMode.Fam.MonoChain
import LeanVM.Guest.EndExecW
import LeanVM.Guest.CoreMode.Fam.RefAll
import LeanVM.Guest.B1.Opening.QueriesMain
import LeanVM.Guest.B1.Opening.QueriesSound
import LeanVM.Guest.B1.Bits.QueryWindowsHonest
import LeanVM.Guest.B1.Opening.QueriesFns
import Clean.Circuit.Explicit

namespace LeanVM.Guest.CoreMode.Own.opening_queries

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.EndExec
open LeanVM.Guest.B1
open LeanVM.Protocol.Verifier (gen)

public section

theorem expFacts_eq : expFacts = expCarry.map fun c ↦ (c.1, c.2.1, none, c.2.2.2) := by
  simp [expFacts, expCarry, List.map_append, List.map_map, Function.comp_def]

/-- **Its exponent facts** (`expOk_of_carry`). -/
theorem expFacts_ok : ∀ c ∈ expFacts, ExpOk c := by
  intro c hc
  rw [expFacts_eq] at hc
  obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
  exact expOk_of_carry (FnReg.expCarry_of_opening_queries _ hc')

/-! ## The run before -/

/-- Nothing is read through `0`. -/
theorem runWins_zero {κ : ℕ} {L : MemoryImage κ} {rd : Reader} (hrd : rd.read = L.read) (pd : ℕ) :
    RunWins rd pd 0 :=
  fun _ _ _ hv ↦ absurd rfl (load_ne_zero hrd hv)

/-- **A path's run holds path windows.** -/
theorem runWins_of_runHolds {rd : Reader} {p : E} {pd cd : ℕ} {w : QW} (h : RunHolds rd p pd cd w) :
    RunWins rd pd p := by
  intro i hi v hv
  have hv' := (h.2 _ _ hv).2.2 i (by unfold pwN at hi; omega) rfl
  rw [qwVal_path (by rw [qwNp_add]; exact hi) w.1] at hv'
  exact ⟨_, Nat.mod_lt _ (by norm_num), hv'⟩

/-- **The word at a link cell holds path windows**, `0` or a path's run. -/
theorem runWins_of_prevRun {κ : ℕ} {L : MemoryImage κ} {rd : Reader} (hrd : rd.read = L.read) {pd cd : ℕ}
    {link v : E} (h : PrevRun rd pd cd link) (hv : LoadHolds rd link 0 v) : RunWins rd pd v := by
  rcases h v hv with rfl | ⟨w, -, hw⟩
  · exact runWins_zero hrd pd
  · exact runWins_of_runHolds hw

/-- A loop's first ghost word is its first walk's previous run. -/
theorem loop_prev : ∀ p ∈ openingQueriesLoops, V.n (prevOf vgLoops p.2.1) =
    if p.2.2.2.base = 1 then oqPv p.2.2.2.oq oqAa else oqPv p.2.2.2.oq (oqA0 p.2.2.2.oq) := by
  decide +kernel

/-- **A loop iteration reads the run before from its link cell**, `links·x^paths`. -/
theorem loop_prev_load {p : FnId × FnId × FnId × OqShape} (hp : p ∈ openingQueriesLoops) {rd : Reader}
    {C : CallRel} {fn : Fn} (hf : coreProgram.find? p.2.1 = some fn) {σ : Val} {rets : List E}
    (hb : Stmt.HoldsList C rd σ fn.body False (· = rets)) :
    LoadHolds rd (σ (.n oqLinks) * σ (.n oqX) ^ oqPaths p.2.2.2) 0 (σ (.n (prevOf vgLoops p.2.1))) := by
  obtain ⟨-, fl, -, -, -, hfl, -, htail⟩ := oqFns_all p hp
  obtain rfl : fn = fl := Option.some.inj (hf.symm.trans hfl)
  obtain ⟨-, hb01, -⟩ := oqSide_all p hp
  rw [loop_prev p hp]
  unfold OqTail at htail
  rcases hb01 with hb0 | hb1
  · rw [hb0] at htail
    have hbl : fn.body = oqLoop0A p.2.2.2.oq ++ oqNextT (oqEnd p.2.2.2.oq (oqA0 p.2.2.2.oq) true) p.2.1 := htail
    rw [hbl, holdsList_append, holdsList_flatC (flatC_of_flat (oqLoop0A_flat _))] at hb
    have hA := hb.1
    have h10 : σ (.n 10) = σ (.n oqLinks) * σ (.n oqX) :=
      hA.atom (a := .mul (.n 10) (.n oqLinks) (.n oqX)) (by unfold oqLoop0A; simp)
    simp only [oqPaths, hb0, Nat.zero_ne_one, ↓reduceIte, pow_one]
    rw [← h10]
    exact hA.atom (oqLoop0A_mem_walk oqWalkT_mem_prev)
  · rw [hb1] at htail
    obtain ⟨htail, -⟩ := htail
    have hbl : fn.body = oqLoop1A p.2.2.2.oq level0RowsFns ++
        oqNextT (oqEnd p.2.2.2.oq (oqAbt p.2.2.2.oq) false) p.2.1 := htail
    rw [hbl, holdsList_append, holdsList_flatC (oqLoop1A_flatC _ _)] at hb
    have hA := hb.1
    have h10 : σ (.n 10) = σ (.n oqLinks) * σ (.n oqX) :=
      hA.atom (a := .mul (.n 10) (.n oqLinks) (.n oqX)) (by unfold oqLoop1A; simp)
    have h11 : σ (.n 11) = σ (.n 10) * σ (.n oqX) :=
      hA.atom (a := .mul (.n 11) (.n 10) (.n oqX)) (by unfold oqLoop1A; simp)
    have hw : Stmt.atom (.load (oqPv p.2.2.2.oq oqAa) (.n 11) 0) ∈
        oqWalkT p.2.2.2.oq (.n 17) (.n 11) (oqPv p.2.2.2.oq oqAa) (.n 13) (.n oqTabs) (.n oqCap) (.n oqFlags)
          true 0 26 (oqBd p.2.2.2.oq oqAa + 4) oqAa true := oqWalkT_mem_prev
    simp only [oqPaths, hb1, ↓reduceIte]
    rw [pow_two, ← mul_assoc, ← h10, ← h11]
    exact hA.atom (by unfold oqLoop1A; simp only [List.mem_append]; tauto)

/-! ## The families -/

/-- **Its families**: a loop's windows read through the run before, on the level it is handed (`oqQ_all`); a level-0
specialization's parity on its own path. -/
theorem fams_ok : ∀ c ∈ fams, OwnOk c := by
  intro c hc r hr I hI σ bufs kids ht fn hf x hx
  have hκ : r.κ ≤ 32 := le_trans (logMemorySize_le_28 (e := r.exec) hr.size) (by norm_num)
  obtain ⟨args, rets, hv⟩ := hr.instValidT hI ht
  obtain ⟨-, hb⟩ := Res.holds_of_valid Res.fs_pos hv hf
  obtain ⟨fn', hfn', -, es, vs, hw, -, hh, -⟩ := hv
  obtain rfl : fn = fn' := Option.some.inj (hf.symm.trans hfn')
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hc
    obtain ⟨n, cd, ⟨hn1, hn11, -, -, hnl, -, hwin, -⟩, hprev⟩ :=
      (oqQ_all hr I hI _ σ bufs kids ht p hp).2.1 rfl
    exact winFam_holds hκ r.img rfl hw hh hnl (by omega) hwin
      (runWins_of_prevRun (L := r.img) rfl hprev (loop_prev_load hp hf hb)) hx
  · obtain ⟨p, -, rfl⟩ := List.mem_map.mp hc
    exact oddFam_holds hw hh hx

/-! ## The semantic contracts -/

/-- A row's contracts in the registry: the specialization's, the loop's. -/
theorem sems_main {p : FnId × FnId × FnId × OqShape} (hp : p ∈ openingQueriesLoops) :
    FnReg.semOf p.1 = some oqSem ∧ FnReg.semOf p.2.1 = some (oqLoopSem p.2.2.2.base p.2.2.2.pd) :=
  ⟨semOf_of_mem (FnReg.sems_of_opening_queries _ (by
      simp only [sems, List.mem_append, List.mem_map]; exact .inl (.inl (.inl ⟨p, hp, rfl⟩)))),
    semOf_of_mem (FnReg.sems_of_opening_queries _ (by
      simp only [sems, List.mem_append, List.mem_map]; exact .inl (.inl (.inr ⟨p, hp, rfl⟩))))⟩

/-- The rows' functions' contracts in the registry. -/
theorem sems_rows : (∀ f ∈ level0RowFns, FnReg.semOf f = some l0RowSem) ∧
    ∀ f ∈ level0RowsFns, FnReg.semOf f = some l0RowsSem :=
  ⟨fun f hf ↦ semOf_of_mem (FnReg.sems_of_opening_queries _ (by
      simp only [sems, List.mem_append, List.mem_map]; exact .inl (.inr ⟨f, hf, rfl⟩))),
    fun f hf ↦ semOf_of_mem (FnReg.sems_of_opening_queries _ (by
      simp only [sems, List.mem_append, List.mem_map]; exact .inr ⟨f, hf, rfl⟩))⟩

/-- `opening_first`'s contract in the registry, at level 0. -/
theorem sems_first {p : FnId × FnId × FnId × OqShape} (hp : p ∈ openingQueriesLoops) (hb1 : p.2.2.2.base = 1) :
    FnReg.semOf p.2.2.1 = some (oqFirstSem p.2.2.2.pd) :=
  semOf_of_mem (FnReg.sems_of_opening_first _ (List.mem_map.mpr
    ⟨p, List.mem_filter.mpr ⟨hp, by simp [hb1]⟩, rfl⟩))

/-- The loops' ghost words in the registry (`vgLoops`): the run before's pointer, the tie. -/
theorem vg_loops : ∀ p ∈ openingQueriesLoops, FnReg.vgLoops.lookup p.2.1 = some (oqLoopVg p) := by
  decide +kernel

/-- **Its semantic contracts' obligations** (`oqMain_semAt`, `oqLoop_semAt`, `l0Row_semAt`, `l0Rows_semAt`), with
the level's marks at its instances (`oqM_all`, `oqQ_all`). -/
theorem semFns_ok : ∀ c ∈ semFns, SemFnOk c := by
  intro c hc
  simp only [semFns, List.mem_append, List.mem_map] at hc
  rcases hc with (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩) | ⟨f, hf, rfl⟩
  · intro r hr I hI σ bufs kids hIt Cf hfind hsm hxpre hxpost _ _ _ σ' hag _ hB
    exact oqMain_semAt (oqM_all hr I hI) hp hIt hfind (by rw [hsm]; exact (sems_main hp).1)
      (by rw [hsm]; exact (sems_main hp).2) (fun hb1 ↦ by rw [hsm]; exact sems_first hp hb1) hxpre hxpost hag hB
  · intro r hr I hI σ bufs kids hIt Cf hfind hsm hxpre hxpost _ _ hwo σ' hag hvg hB
    exact oqLoop_semAt hr hI (oqM_all hr I hI) (oqQ_all hr I hI) hp hIt hfind
      (by rw [hsm]; exact (sems_main hp).2)
      (fun f hf ↦ by rw [hsm]; exact sems_rows.2 f hf) (by rw [vgK, Program.id_of_find? hfind]; exact vg_loops p hp)
      hxpre hxpost (hwo (FnReg.semWo_of_opening_queries _
        (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hp))))) hag hvg hB
  · intro r hr I hI σ bufs kids hIt Cf hfind hsm hxpre hxpost _ _ hwo σ' hag _ hB
    have hw := hwo (FnReg.semWo_of_opening_queries _ (by simp only [semWo, List.mem_append] at hf ⊢; tauto))
    rcases hf with hf | hf
    · obtain ⟨z, hz, rfl⟩ := level0RowFns_idx f hf
      exact l0Row_semAt hz hfind (by rw [hsm]; exact sems_rows.1 _ hf) hxpre hxpost hw
    · obtain ⟨z, hz, rfl⟩ := level0RowsFns_idx f hf
      exact l0Rows_semAt hz hfind (by rw [hsm]; exact sems_rows.2 _ hf) hxpre hxpost hw

end

end LeanVM.Guest.CoreMode.Own.opening_queries
