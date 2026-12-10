/-
  LeanVM.Guest.CoreMode.Fn.opening_first.SemAt

  `opening_first`'s semantic contract's obligations at its honest instances, from the level's marks there (`OqM`).
-/

module

import LeanVM.Guest.CoreMode.Fn.opening_first.Sem
import LeanVM.Guest.CoreMode.Fn.opening_queries.SemAt
public import LeanVM.Guest.CoreMode.Fn.verify_bus_gkr.ResGkrS
import LeanVM.Guest.Bridge.JumpCellsSound
import LeanVM.Guest.StmtsAppend
public import LeanVM.Guest.CoreMode.Fn.opening_queries.OqMDefs
public import LeanVM.Guest.CoreMode.CoreRes
import LeanVM.Guest.CoreMode.Fn.opening_queries.Count
import LeanVM.Guest.CoreMode.Fn.opening_queries.SemWalk
import LeanVM.Guest.EndExecDefs
import LeanVM.Guest.B1.Opening.QueriesSound
import LeanVM.Guest.B1.Opening.QueriesFns
import Clean.Circuit.Explicit

/-!
# `opening_first` at its honest instances

`oqFirst_semAt`: the obligations (`oqFirst_semF`) at an honest instance. The marked query with none below it is its
own: none lies below its own (`OqM`), and two marked queries at one position are one (`MarkUniq`). Its frame run
cells are guaranteed at return (`faNeed`): its contract may name them (`faTail`) and it is no loop.
-/

namespace LeanVM.Guest.CoreMode.Own.opening_first

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.B1
open LeanVM.Guest.EndExec
open LeanVM.Guest.CoreMode.Own.opening_queries
open LeanVM.Protocol.Verifier (gen)

public section

/-- `opening_first` is no loop, and none of its rows' functions. -/
theorem first_notLoopB : ∀ p ∈ openingQueriesLoops, p.2.2.2.base = 1 →
    notLoopB p.2.2.1 = true ∧ p.2.2.1 ∉ level0RowFns := by
  decide +kernel

/-- **A query below a marked one** counts among those below it. -/
theorem ltCnt_pos {rd : Reader} {Q : E} {n s j : ℕ} (hs : s < n) (hm : Mk rd Q s)
    (hlt : posOf rd Q s < posOf rd Q j) : 1 ≤ ltCnt rd Q n j := by
  classical
  unfold ltCnt
  exact Finset.card_pos.mpr ⟨s, Finset.mem_filter.mpr ⟨mem_marked.mpr ⟨hs, hm⟩, hlt⟩⟩

/-- **`opening_first`'s obligations at an honest instance**, for core data of the deployed function with the
registry's contracts, its exempt runs those its entry allows, its ghost words the run before's pointer and the tie. -/
theorem oqFirst_semAt {r : Ref} (hr : r.Ok) {I : Inst} (hM : OqM r I) {p : FnId × FnId × FnId × OqShape}
    (hp : p ∈ openingQueriesLoops) (hb1 : p.2.2.2.base = 1) {σ : Val} {bufs : List ℕ} {kids : List Tree}
    (hIt : I.t = .node p.2.2.1 σ bufs kids) {Cf : CFun} (hfind : coreProgram.find? p.2.2.1 = some Cf.fn)
    (hsm : Cf.sm p.2.2.1 = some (oqFirstSem p.2.2.2.pd)) (hsmR : ∀ f ∈ level0RowFns, Cf.sm f = some l0RowSem)
    (hvk : vgK Cf.fn = some [oqWp p.2.2.2.oq oqAf + 1, 9])
    (hxpre : ∀ q ∈ Cf.xpre, oqXpre 8 p.2.2.2.pd q = true) (hxpost : ∀ q ∈ Cf.xpost, false = true)
    (hfa : (Cf.fn.loop || !faTail Cf || faNeed Cf) = true)
    {σ' : Val} (hag : ∀ v : V, v.idx < GB → σ' v = σ v)
    (hvg : ∀ vs, vgK Cf.fn = some vs → Cf.H.sig.ghosts = vs.length ∧
      ∀ j v, vs[j]? = some v → σ' (.n (GB + j)) = σ (.n v))
    (hB : HonB r.img Cf I.fp σ') : SemF Cf r.img.read σ' := by
  obtain ⟨n, hn1, hn11, hnl, hU, hmin⟩ := (hM _ σ bufs kids hIt p hp).2.2 rfl hb1
  have hκ : r.κ ≤ 28 := logMemorySize_le_28 (e := r.exec) hr.size
  obtain ⟨-, -, -, -, hpd24⟩ := oqSide_all p hp
  obtain ⟨-, -, -, -, hvb⟩ := oq_rows p hp
  obtain ⟨hnlb, hnrow⟩ := first_notLoopB p hp hb1
  obtain ⟨fm, fl, -, -, -, -, -, htail⟩ := oqFns_all p hp
  have htail' := htail
  unfold OqTail at htail'
  rw [hb1] at htail'
  obtain ⟨-, ff, hff, hpf, hbf⟩ := htail'
  obtain rfl : ff = Cf.fn := Option.some.inj (hff.symm.trans hfind)
  have hid : Cf.fn.id = p.2.2.1 := Program.id_of_find? hfind
  obtain ⟨hgh, hσg⟩ := hvg _ hvk
  have hxpost' : Cf.xpost = [] := List.eq_nil_iff_forall_not_mem.mpr fun q hq ↦ Bool.false_ne_true (hxpost q hq)
  obtain ⟨es0, vs0, -, hw0, -⟩ := hB.path
  have hag' : ∀ k, k ≤ 24 → σ' (.n k) = σ (.n k) := fun k hk ↦ hag (.n k) (by show k < GB; unfold GB; omega)
  have hnl' : σ' (.n oqFNLast) = gen ^ (n - 1) := (hag' _ (by decide)).trans hnl
  have hQ' : σ' (.n oqFQueries) = σ (.n oqFQueries) := hag' _ (by decide)
  have hg0 : σ' (.n GB) = σ' (oqPv p.2.2.2.oq oqAf) := (hσg 0 _ rfl).trans (hag (.n _) hvb).symm
  have hg1 : σ' (.n (GB + 1)) = σ' (.n 9) := (hσg 1 _ rfl).trans (hag' 9 (by decide)).symm
  -- its frame run cells are guaranteed at return
  have hloop : Cf.fn.loop = false := not_loop_of hnlb hfind
  have hfaT : faTail Cf = true := by
    have hfa : Stmt.atom (.frameAddr (.n oqAf) (oqRun p.2.2.2.oq oqAf 15)) ∈ Cf.fn.body := by
      rw [hbf, oqFirstT_eq]
      exact List.mem_append_left _ (oqFirstA_mem_walk (by simp [oqWalkT]))
    have hno : noFA Cf.fn.body = false := by
      unfold noFA
      rw [stmtsAll_eq]
      exact List.all_eq_false.mpr ⟨_, Bridge.mem_stmtsOf hfa, by simp⟩
    unfold faTail
    rw [hid, hsm, hno]
    rfl
  have hfa' : faNeed Cf = true := by simpa [hloop, hfaT] using hfa
  -- the marked query with none below it is its own
  have hF : ∀ j < n, Mk r.img.read (σ' (.n oqFQueries)) j → ltCnt r.img.read (σ' (.n oqFQueries)) n j = 0 →
      σ' (.n 13) = σ' (.n oqFQueries) * gen ^ j := by
    intro j hj hm hlt
    obtain ⟨hA, -⟩ := first_walk (hbf ▸ hw0)
    have hAC : BlockOkC (fun _ _ _ ↦ True) r.img.read σ' (oqFirstA p.2.2.2.oq level0RowFns) :=
      blockOkC_of_walk (oqFirstA_flatC _ _) hA (hB.holds _ _ hw0) fun _ _ _ ↦ trivial
    obtain ⟨s, hs, h13, hms⟩ := oqSlot_sound (L := r.img) (k := 8) (by omega) rfl hn1 (by omega)
      (fun a ha ↦ hAC.atom (by unfold oqFirstA; simp only [List.mem_append]; tauto)) hnl'
    rw [hQ'] at hm hlt hms h13 ⊢
    have hle := hmin s hs (by rw [← hag' 13 (by decide)]; exact h13) j hj hm
    have hge : posOf r.img.read (σ (.n oqFQueries)) j ≤ posOf r.img.read (σ (.n oqFQueries)) s := by
      by_contra h
      have := ltCnt_pos hs hms (not_le.mp h)
      omega
    obtain rfl := hU j hj s hs hm hms (le_antisymm hge hle)
    exact h13
  exact oqFirst_semF r.img rfl hpd24 hbf hpf (by rw [hid]; exact hsm) hsmR (by rw [hid]; exact hnrow) hxpre hxpost'
    hfa' (by rw [hgh]; rfl) hg0 hg1 ⟨es0, vs0, hw0⟩ hB.holds (by omega) hn1 hnl' hF

end

end LeanVM.Guest.CoreMode.Own.opening_first
