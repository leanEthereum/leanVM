/-
  LeanVM.Guest.CoreMode.Fn.lean_pcs_queries.Sound

  `lean_pcs_queries`' own families, exponent facts and semantic contracts, sound (`CoreMode/FnReg.lean`),
  from the level at the honest instances (`PqQAll`), and its caller `lean_pcs_tree`'s obligations.
-/

module

public import LeanVM.Guest.CoreMode.Fn.lean_pcs_queries.Data
public import LeanVM.Guest.CoreMode.Fn.lean_pcs_queries.Fam
public import LeanVM.Guest.CoreMode.Fn.lean_pcs_queries.PqQDefs
public import LeanVM.Guest.EndExecCoreFn
import LeanVM.Guest.CoreMode.Fn.lean_pcs_queries.SemLoop
import LeanVM.Guest.CoreMode.Fn.lean_pcs_queries.SemMain
import LeanVM.Guest.CoreMode.Fn.lean_pcs_queries.SemTree
public import LeanVM.Guest.B1.LeanPcs.Tree
import LeanVM.Guest.CoreMode.Fn.lean_pcs_queries.ResTie
import LeanVM.Guest.CoreMode.Fn.lean_pcs_queries.PqAt
import LeanVM.Guest.CoreMode.Fn.lean_pcs_path.Data
import LeanVM.Guest.CoreMode.Fam.SemReg
import LeanVM.Guest.CoreMode.Fn.lean_pcs_queries.PqCallers

namespace LeanVM.Guest.CoreMode.Own.lean_pcs_queries

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Core LeanVM.Core.Memory
    LeanVM.Guest.EndExec
open LeanVM.Guest.B1.LeanPcs
open LeanVM.Protocol.Verifier (gen)

public section

/-- A row's function and loop are those of its base and window count. -/
theorem rows_spec :
    ∀ p ∈ rows, p.2.2.1 ≤ 1 ∧ 1 ≤ p.2.2.2 ∧ p.2.2.2 ≤ 4 ∧ p.1 = pqName p.2.2.1 p.2.2.2 ∧
    p.2.1 = pqLoopName p.2.2.1 p.2.2.2 := by
  decide +kernel

/-- A row's contracts in the registry: the specialisation's, the loop's. -/
theorem sems_main {p : FnId × FnId × ℕ × ℕ} (hp : p ∈ rows) :
    FnReg.semOf p.1 = some (pqSem p.2.2.2) ∧ FnReg.semOf p.2.1 = some (pqLoopSem p.2.2.2) :=
  ⟨semOf_of_mem (FnReg.sems_of_lean_pcs_queries _
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨p, hp, rfl⟩)))),
    semOf_of_mem (FnReg.sems_of_lean_pcs_queries _
      (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨p, hp, rfl⟩))))⟩

/-- A loop's paths are `lean_pcs_path`'s specialisations of its window count. -/
theorem path_rows :
    ∀ v < 4, ∀ g ∈ pqPathNames (v + 1), ∃ p ∈ Own.lean_pcs_path.rows, p.1 = g ∧ p.2.2 = v + 1 := by
  decide +kernel

/-- A loop's paths' contracts in the registry. -/
theorem sems_paths {w : ℕ} (hw1 : 1 ≤ w) (hw4 : w ≤ 4) :
    ∀ g ∈ pqPathNames w, FnReg.semOf g = some (leanPcsPathSem w) := by
  intro g hg
  obtain ⟨v, rfl⟩ : ∃ v, w = v + 1 := ⟨w - 1, by omega⟩
  obtain ⟨p, hp, rfl, hpw⟩ := path_rows v (by omega) g hg
  refine semOf_of_mem (FnReg.sems_of_lean_pcs_path _ ?_)
  rw [← hpw]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨p, hp, rfl⟩))

/-- The leaves have no contract. -/
theorem sems_leaf : ∀ base ≤ 1, FnReg.semOf (pqLeafName base) = none := by
  decide +kernel

/-- A loop's callee guarantees in the registry: its leaf's cells. -/
theorem semPost_loop {p : FnId × FnId × ℕ × ℕ} (hp : p ∈ rows) :
    (pqLeafName p.2.2.1, leafCells, [], []) ∈ FnReg.semPostOf p.2.1 := by
  have h : FnReg.semPosts.lookup p.2.1 = some [(pqLeafName p.2.2.1, leafCells, [], [])] :=
    lookup_of_mem semPosts_nodup
        (FnReg.semPosts_of_lean_pcs_queries _ (List.mem_map.mpr ⟨p, hp, rfl⟩))
  rw [FnReg.semPostOf, h]
  exact List.mem_singleton_self _

/-- **Its families**: under a tie other than the first's, a loop's counter is past `1` (`pq_tied`);
the count of a level's queries and the last query's word, in a loop and in the function
(`pq_loop_count`, `pq_main_count`); the last query's bound below the count's, in the function
(`pq_main_last`). -/
theorem fams_ok_of (hQ : PqQAll) : ∀ c ∈ fams, OwnOk c := by
  intro c hc r hr I hI σ bufs kids ht fn hf x hx
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hc
    obtain ⟨hb, hw1, hw4, -, hl⟩ := rows_spec p hp
    obtain ⟨-, fl, hfl, -, hbl⟩ := leanPcsQueries_shape hb hw1 hw4
    change I.t = .node p.2.1 σ bufs kids at ht
    change coreProgram.find? p.2.1 = some fn at hf
    rw [hl] at ht hf
    obtain rfl : fn = fl := Option.some.inj (hf.symm.trans hfl)
    have hid : fn.id = pqLoopName p.2.2.1 p.2.2.2 := Program.id_of_find? hf
    change (tieFam fn x || countFam pqBound.idx pqNLast.idx x) = true at hx
    rcases Bool.or_eq_true_iff.mp hx with hx | hx
    · exact tieFam_holds (by rw [hid]; exact hbl) (pq_tied hr hI (hQ hr I hI) hb hw1 hw4 ht) hx
    · obtain ⟨n, hn1, hn, hN, hnl⟩ := pq_loop_count (hQ hr I hI) hb hw1 hw4 ht
      exact countFam_holds hn1 hn hN hnl hx
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hc
    obtain ⟨hb, hw1, hw4, hm, -⟩ := rows_spec p hp
    change I.t = .node p.1 σ bufs kids at ht
    rw [hm] at ht
    obtain ⟨n, hn1, hn, hN, hnl⟩ := pq_main_count hr hI (hQ hr I hI) hb hw1 hw4 ht
    change (countFam pqmN.idx pqmNLast.idx x || lastFam pqmN.idx (pqmT + 7) x) = true at hx
    rcases Bool.or_eq_true_iff.mp hx with hx | hx
    · exact countFam_holds hn1 hn hN hnl hx
    · exact lastFam_holds hn1 hn hN ((pq_main_last hr hI hb hw1 hw4 ht).symm.trans hnl) hx

/-- Its loops are its rows'. -/
theorem loops_eq : loops = rows.map (·.2.1) := by
  decide +kernel

/-- **Its exponent facts**: at a loop's honest instance the last query's word is `g^(n - 1)`,
`n < countCap` (`pq_loop_count`, `pqQ_honest`). -/
theorem expFacts_ok : ∀ c ∈ expFacts, ExpOk c := by
  intro c hc r hr J hJ σ bufs kids ht fn hf v hv
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hc
  rw [loops_eq] at hk
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hk
  obtain ⟨hb, hw1, hw4, -, hl⟩ := rows_spec p hp
  obtain ⟨-, fl, hfl, hpl, -⟩ := leanPcsQueries_shape hb hw1 hw4
  change J.t = .node p.2.1 σ bufs kids at ht
  change coreProgram.find? p.2.1 = some fn at hf
  rw [hl] at ht hf
  obtain rfl : fn = fl := Option.some.inj (hf.symm.trans hfl)
  change fn.params[4]? = some v at hv
  rw [hpl] at hv
  obtain rfl : pqNLast = v := Option.some.inj hv
  obtain ⟨n, -, hn, -, hnl⟩ := pq_loop_count (pqQ_honest hr J hJ) hb hw1 hw4 ht
  show ∃ e < countCap, σ pqNLast = gen ^ e
  exact ⟨n - 1, by omega, hnl⟩

/-- `lean_pcs_tree`'s specialisations are its template's. -/
theorem treeFns_eq : treeFns = leanPcsTreeNames.map (·.1) := rfl

/-- `lean_pcs_tree`'s contracts in the registry. -/
theorem sems_tree : ∀ f ∈ treeFns, FnReg.semOf f = some leanPcsTreeSem := fun f hf ↦
  semOf_of_mem
  (FnReg.sems_of_lean_pcs_queries _ (List.mem_append_right _ (List.mem_map.mpr ⟨f, hf, rfl⟩)))

/-- `lean_pcs_cap_hints`' specialisations have no contract. -/
theorem sems_cap : ∀ g ∈ capHintsFns, FnReg.semOf g = none := by
  decide +kernel

/-- A `lean_pcs_tree`'s `lean_pcs_queries` callee at index `a` is the row of `a + 1` windows. -/
theorem tree_pq_rows : ∀ p ∈ leanPcsTreeNames, ∀ a < 4,
    ∃ q ∈ rows, q.1 = (leanPcsQueriesFns p.2.1).getD a 0 ∧ q.2.2.2 = a + 1 := by
  decide +kernel

/-- **`lean_pcs_tree`'s obligations** (`leanPcsTree_semF`), a caller of `lean_pcs_queries`: its callees' contracts
the registry's. -/
theorem tree_semAt {f : FnId} (hf : f ∈ treeFns) : SemFnOk (f, (fun _ ↦ false), fun _ ↦ false) := by
  intro r hr I hI σ bufs kids hIt Cf hfind hsm hxpre hxpost _ _ _ σ' _ _ _
  have hf' := hf
  rw [treeFns_eq] at hf'
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hf'
  obtain ⟨fn, hfn, hpar, hbody⟩ := ptFound hp
  change coreProgram.find? p.1 = some Cf.fn at hfind
  obtain rfl : fn = Cf.fn := Option.some.inj (hfn.symm.trans hfind)
  have hid : Cf.fn.id = p.1 := Program.id_of_find? hfind
  exact leanPcsTree_semF hbody hpar (by rw [hsm, hid]; exact sems_tree _ hf)
    (fun g hg ↦ by rw [hsm]; exact sems_cap g hg)
    (fun a ha ↦ by
      have ha4 : a < 4 := by
        have hlen : (leanPcsQueriesFns p.2.1).length = 4 := by cases p.2.1 <;> rfl
        omega
      obtain ⟨q, hq, h1, h2⟩ := tree_pq_rows p hp a ha4
      rw [hsm, ← List.getD_eq_getElem _ 0 ha, ← h1, ← h2]
      exact (sems_main hq).1)
    (List.eq_nil_iff_forall_not_mem.mpr fun q hq ↦ Bool.false_ne_true (hxpre q hq))
    (List.eq_nil_iff_forall_not_mem.mpr fun q hq ↦ Bool.false_ne_true (hxpost q hq))

/-- **Its semantic contracts' obligations** (`pqMain_semF`, `pqLoop_semF`, `tree_semAt`), a loop's
leaf's cells its leaf's heap signature's (`semPost_loop`). -/
theorem semFns_ok_of (hQ : PqQAll) : ∀ c ∈ semFns, SemFnOk c := by
  intro c hc
  simp only [semFns, List.mem_append, List.mem_map] at hc
  rcases hc with hc | ⟨f, hf, rfl⟩
  swap
  · exact tree_semAt hf
  rcases hc with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
  all_goals
    intro r hr I hI σ bufs kids hIt Cf hfind hsm hxpre hxpost _ _ hposts σ' hag _ hB
    obtain ⟨hb, hw1, hw4, hm, hl⟩ := rows_spec p hp
    obtain ⟨⟨fm, hfm, hpm, hbm⟩, fl, hfl, hpl, hbl⟩ := leanPcsQueries_shape hb hw1 hw4
    have hxpre' : Cf.xpre = [] :=
        List.eq_nil_iff_forall_not_mem.mpr fun q hq ↦ Bool.false_ne_true (hxpre q hq)
    obtain ⟨es0, vs0, -, hw0, -⟩ := hB.path
  · change I.t = .node p.1 σ bufs kids at hIt
    change coreProgram.find? p.1 = some Cf.fn at hfind
    rw [hm] at hIt hfind
    obtain rfl : fm = Cf.fn := Option.some.inj (hfm.symm.trans hfind)
    have hid : Cf.fn.id = p.1 := (Program.id_of_find? hfind).trans hm.symm
    obtain ⟨n, cd, -, hNv, hrecs, -, hcov⟩ := (hQ hr I hI _ σ bufs kids hIt _ hw1 hw4).1 _ hb rfl
    have hne : p.2.1 ≠ p.1 := fun h ↦ by
      have h1 := (sems_main hp).1
      rw [← h, (sems_main hp).2, Option.some.injEq] at h1
      exact absurd (congrArg SemC.np h1) (by simp [pqLoopSem, pqSem])
    refine pqMain_semF (rd := r.img.read) (w := p.2.2.2) (loop := p.2.1) (by rw [hl]; exact hbm) hpm
      (by rw [hsm, hid]; exact (sems_main hp).1) (by rw [hsm]; exact (sems_main hp).2)
          (by rw [hid]; exact hne)
      hxpre' (fun q hq ↦ beq_iff_eq.mp (hxpost q hq)) hB.holds (n := n)
          (lt_trans hrecs.1 (by decide))
      ((hag _ (by decide)).trans hNv) ?_
    rw [hag _ (by decide)]
    exact hcov
  · change I.t = .node p.2.1 σ bufs kids at hIt
    change coreProgram.find? p.2.1 = some Cf.fn at hfind
    rw [hl] at hIt hfind
    obtain rfl : fl = Cf.fn := Option.some.inj (hfl.symm.trans hfind)
    have hid : Cf.fn.id = pqLoopName p.2.2.1 p.2.2.2 := Program.id_of_find? hfind
    obtain ⟨n, hn, hn1, hN, hnl, hR⟩ := pq_loop_at hr hI (hQ hr I hI) hb hw1 hw4 hIt
    have hleaf :
        ∀ j < 3, (⟨[(2, 1)], j⟩ : CCell) ∈ (Cf.sigOf (pqLeafName p.2.2.1)).post := fun j hj ↦
      (hposts _ (semPost_loop hp)).1 _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)
    have hxpost' : Cf.xpost = [] :=
        List.eq_nil_iff_forall_not_mem.mpr fun q hq ↦ Bool.false_ne_true (hxpost q hq)
    have hXi : σ' pqXi = σ pqXi := hag _ (by decide)
    have hQs : σ' pqQueries = σ pqQueries := hag _ (by decide)
    have hQy : σ' pqQuery = σ pqQuery := hag _ (by decide)
    refine pqLoop_semF r.img (rd := r.img.read) rfl
      (le_trans hr.log28 (by norm_num)) (base := p.2.2.1)
          (w := p.2.2.2)
      (by rw [hid]; exact hbl) hpl (by rw [hsm, hid, ← hl]; exact (sems_main hp).2)
      (fun g hg ↦ by rw [hsm]; exact sems_paths hw1 hw4 g hg)
          (by rw [hsm]; exact sems_leaf _ hb) hleaf hxpre'
      hxpost' ⟨es0, vs0, hw0⟩ hB.holds hn hn1 ((hag _ (by decide)).trans hN)
          ((hag _ (by decide)).trans hnl)
      fun i hx j hj k hik hmk ↦ ?_
    rw [hQs] at hmk
    rw [hQy, hQs]
    exact hR i (hXi.symm.trans hx) j hj k hik hmk

/-- **Its families hold** at every honest instance (`fams_ok_of`, `pqQ_honest`). -/
theorem fams_ok : ∀ c ∈ fams, OwnOk c := fams_ok_of pqQ_honest

/-- **Its semantic contracts' obligations hold** (`semFns_ok_of`, `pqQ_honest`). -/
theorem semFns_ok : ∀ c ∈ semFns, SemFnOk c := semFns_ok_of pqQ_honest

end

end LeanVM.Guest.CoreMode.Own.lean_pcs_queries
