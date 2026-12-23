/-
  LeanVM.Guest.CoreMode.Fn.opening_first.Sound

  `opening_first`'s own routing facts and family, sound (`CoreMode/FnReg.lean`): its exponent facts,
  carried down from its callers (`EndExec.expOk_of_carry`); its window family, the links starting
  with `0` (`oqQ_all`); its semantic contract's obligations (`oqFirst_semAt`).
-/

module

import LeanVM.Guest.CoreMode.Fam.ResExpC
public import LeanVM.Guest.CoreMode.Fn.opening_first.Data
public import LeanVM.Guest.CoreMode.Fn.opening_first.Fam
import LeanVM.Guest.CoreMode.Fn.opening_queries.Sound
import LeanVM.Guest.CoreMode.Fn.opening_first.SemAt
public import LeanVM.Guest.EndExecCoreFn
import LeanVM.Guest.CoreMode.Fn.opening_queries.OqM
import LeanVM.Guest.CoreMode.Fn.opening_queries.OqQ
import LeanVM.Guest.CoreMode.Fam.MonoChain
import LeanVM.Guest.EndExecW
import LeanVM.Guest.CoreMode.Fam.RefAll
import LeanVM.Guest.B1.Opening.QueriesMain
import LeanVM.Guest.B1.Opening.QueriesFns
import Clean.Circuit.Basic

namespace LeanVM.Guest.CoreMode.Own.opening_first

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory
    LeanVM.Guest.EndExec
open LeanVM.Guest.B1
open LeanVM.Guest.CoreMode.Own.opening_queries (winFam_holds runWins_zero)

public section

theorem expFacts_eq : expFacts = expCarry.map fun c ↦ (c.1, c.2.1, none, c.2.2.2) := by
  simp [expFacts, expCarry, List.map_map, Function.comp_def]

/-- **Its exponent facts** (`expOk_of_carry`). -/
theorem expFacts_ok : ∀ c ∈ expFacts, ExpOk c := by
  intro c hc
  rw [expFacts_eq] at hc
  obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
  exact expOk_of_carry (FnReg.expCarry_of_opening_first _ hc')

/-- Its first ghost word is its walk's previous run. -/
theorem first_prev : ∀ p ∈ openingQueriesLoops, p.2.2.2.base = 1 →
    V.n (CoreMode.Own.opening_queries.prevOf vgLoops p.2.2.1) = oqPv p.2.2.2.oq oqAf := by
  decide +kernel

/-- **`opening_first` reads the run before from `links[0]`.** -/
theorem first_prev_load {p : FnId × FnId × FnId × OqShape} (hp : p ∈ openingQueriesLoops)
    (hb1 : p.2.2.2.base = 1) {rd : Reader} {C : CallRel} {fn : Fn}
    (hf : coreProgram.find? p.2.2.1 = some fn) {σ : Val} {rets : List E}
    (hb : Stmt.HoldsList C rd σ fn.body False (· = rets)) :
    LoadHolds rd (σ (.n oqFLinks)) 0
    (σ (.n (CoreMode.Own.opening_queries.prevOf vgLoops p.2.2.1))) := by
  obtain ⟨-, fl, -, -, -, -, -, htail⟩ := oqFns_all p hp
  unfold OqTail at htail
  rw [hb1] at htail
  obtain ⟨-, ff, hff, -, hbf⟩ := htail
  obtain rfl : fn = ff := Option.some.inj (hf.symm.trans hff)
  rw [hbf, oqFirstT_eq, holdsList_append, holdsList_flatC (oqFirstA_flatC _ _)] at hb
  rw [first_prev p hp hb1]
  have hw : Stmt.atom (.load (oqPv p.2.2.2.oq oqAf) (.n oqFLinks) 0) ∈
      oqWalkT p.2.2.2.oq (.n 13) (.n oqFLinks) (oqPv p.2.2.2.oq oqAf) (.n 9) (.n oqFTabs)
          (.n oqFCap) (.n oqFFlags)
        true 0 15 (oqBd p.2.2.2.oq oqAf + 4) oqAf true := oqWalkT_mem_prev
  exact hb.1.atom (by unfold oqFirstA; simp only [List.mem_append]; tauto)

/-- **Its family**: its windows read through the run before, which is `0`, the links starting with
`0`. -/
theorem fams_ok : ∀ c ∈ fams, OwnOk c := by
  intro c hc r hr I hI σ bufs kids ht fn hf x hx
  have hκ : r.κ ≤ 32 := le_trans (logMemorySize_le_28 (e := r.exec) hr.size) (by norm_num)
  obtain ⟨args, rets, hv⟩ := hr.instValid hI ht
  obtain ⟨-, hb⟩ := Res.holds_of_valid Res.fs_pos hv hf
  obtain ⟨fn', hfn', -, es, vs, hw, -, hh, -⟩ := hv
  obtain rfl : fn = fn' := Option.some.inj (hf.symm.trans hfn')
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hc
  obtain ⟨hp, hb1⟩ := List.mem_filter.mp hp
  have hb1 : p.2.2.2.base = 1 := by simpa using hb1
  obtain ⟨n, cd, ⟨hn1, hn11, -, -, hnl, -, hwin, -⟩, hl0⟩ :=
    (oqQ_all hr I hI _ σ bufs kids ht p hp).2.2 rfl hb1
  have h0 := loadHolds_unique (first_prev_load hp hb1 hf hb) hl0
  exact winFam_holds hκ r.img rfl hw hh hnl (by omega) hwin
      (by rw [h0]; exact runWins_zero (L := r.img) rfl _) hx

/-! ## The semantic contract -/

/-- Its ghost words in the registry (`vgLoops`): the run before's pointer, the tie. -/
theorem vg_first : ∀ p ∈ openingQueriesLoops, p.2.2.2.base = 1 →
    FnReg.vgLoops.lookup p.2.2.1 = some [oqWp p.2.2.2.oq oqAf + 2, 9] := by
  decide +kernel

/-- **Its semantic contract's obligations** (`oqFirst_semAt`), with the level's marks at its
instances (`oqM_all`). -/
theorem semFns_ok : ∀ c ∈ semFns, SemFnOk c := by
  intro c hc
  obtain ⟨p, hp', rfl⟩ := List.mem_map.mp hc
  obtain ⟨hp, hb⟩ := List.mem_filter.mp hp'
  have hb1 : p.2.2.2.base = 1 := by simpa using hb
  intro r hr I hI σ bufs kids hIt Cf hfind hsm hxpre hxpost hfa _ _ σ' hag hvg hB
  exact oqFirst_semAt hr (oqM_all hr I hI) hp hb1 hIt hfind
    (by rw [hsm]; exact CoreMode.Own.opening_queries.sems_first hp hb1)
    (fun f hf ↦ by rw [hsm]; exact CoreMode.Own.opening_queries.sems_rows.1 f hf)
    (by rw [CoreMode.vgK, Program.id_of_find? hfind]; exact vg_first p hp hb1)
        hxpre hxpost hfa hag hvg hB

end

end LeanVM.Guest.CoreMode.Own.opening_first
