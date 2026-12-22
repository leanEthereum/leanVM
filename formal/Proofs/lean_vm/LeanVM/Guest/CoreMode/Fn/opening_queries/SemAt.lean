/-
  LeanVM.Guest.CoreMode.Fn.opening_queries.SemAt

  The opening functions' semantic contracts' obligations at their honest instances, from the level's marks there
  (`OqM`).
-/

module

import LeanVM.Guest.CoreMode.Fn.opening_queries.SemMain
public import LeanVM.Guest.CoreMode.Fn.opening_queries.OqMDefs
public import LeanVM.Guest.CoreMode.CoreRes
import LeanVM.Guest.EndExecDefs
import LeanVM.Guest.EndExecW
import LeanVM.Guest.StmtsAppend
public import LeanVM.Guest.CoreMode.Fn.opening_queries.OqQDefs
import LeanVM.Guest.CoreMode.Fn.opening_queries.SemLoop
import LeanVM.Guest.CoreMode.Fam.MonoChain
import LeanVM.Guest.CoreMode.Fam.RefAll
import LeanVM.Guest.B1.Opening.QueriesFns
import LeanVM.Guest.B1.Opening.QueriesSound
import Clean.Circuit.Explicit

/-!
# The opening functions at their honest instances

* `loop_at`: at a loop's honest instance, a query marked `g^k`, `c·i ≤ k < c·(i + 1)`, at `x = g^i`, is the
  iteration's own: its path marks its record `g^(c·i + m)`, `m < c`, and no two queries hold one mark;
* `oqLoop_semAt`, `oqMain_semAt`: the loop's and the specialization's obligations (`oqLoop0_semF`, `oqLoop1_semF`,
  `oqMain0_semF`, `oqMain1_semF`) at an honest instance.
-/

namespace LeanVM.Guest.CoreMode.Own.opening_queries

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.B1
open LeanVM.Guest.EndExec
open LeanVM.Guest.Value
open LeanVM.Protocol.Verifier (gen eOfNat)

public section

/-- **A loop's honest instance**: `n_last = g^(n-1)`, and at `x = g^i` a query marked `g^k`, `c·i ≤ k`, has
`c·(i + 1) ≤ k` or is the iteration's own: its first record's (cell `16` deeper, `18` at level 0) or, at level 0, its
second's (cell `24`). -/
theorem loop_at {r : Ref} (hr : r.Ok) {I : Inst}
    (hI : I ∈ honestInsts coreProgram B2C.fs B2C.H r.hdr r.T)
    (hM : OqM r I) {p : FnId × FnId × FnId × OqShape} (hp : p ∈ openingQueriesLoops)
    {σ : Val} {bufs : List ℕ} {kids : List Tree} (hIt : I.t = .node p.2.1 σ bufs kids) :
    ∃ n, n ≤ 2 ^ 32 ∧ 1 ≤ n ∧ σ (.n oqNLast) = gen ^ (n - 1) ∧
      ∀ i, σ (.n oqX) = gen ^ i → ∀ j < n, ∀ k, oqC p.2.2.2.base * i ≤ k →
        LoadHolds r.img.read (σ (.n oqQueries)) (qMark + j) (gen ^ k) →
        oqC p.2.2.2.base * (i + 1) ≤ k ∨
          σ (.n (if p.2.2.2.base = 1 then 18 else 16)) = σ (.n oqQueries) * gen ^ j ∨
          (p.2.2.2.base = 1 ∧ σ (.n 24) = σ (.n oqQueries) * gen ^ j) := by
  have hκ : r.κ ≤ 28 := logMemorySize_le_28 (e := r.exec) hr.size
  obtain ⟨n, hn1, hn11, hnl, hinj⟩ := (hM _ σ bufs kids hIt p hp).2.1 rfl
  obtain ⟨-, hb01, -, -, -⟩ := oqSide_all p hp
  -- the instance's body: a flat block, its statements holding
  obtain ⟨fm, fl, -, -, -, hfl, hpl, htail⟩ := oqFns_all p hp
  obtain ⟨args, rets, hv⟩ := hr.instValid hI hIt
  obtain ⟨-, hb⟩ := Res.holds_of_valid Res.fs_pos hv hfl
  refine ⟨n, by omega, hn1, hnl, fun i hx j hj k hik hmk ↦ ?_⟩
  by_cases hk : oqC p.2.2.2.base * (i + 1) ≤ k
  · exact .inl hk
  right
  rcases hb01 with hb0 | hb1
  · have hne1 : ¬ p.2.2.2.base = 1 := by omega
    have hbody : fl.body = oqLoop0T p.2.2.2.oq p.2.1 := by
      have h := htail; unfold OqTail at h; rw [hb0] at h; exact h
    rw [hbody, oqLoop0T, holdsList_append, holdsList_flatC (flatC_of_flat (oqLoop0A_flat _))] at hb
    have hA := hb.1.monoC (C' := fun _ _ _ ↦ True) fun _ _ _ _ ↦ trivial
    obtain ⟨s, hs, h16, hmks⟩ := oqSlot_sound (L := r.img) (k := 11) (mark := .n oqX) (by omega) rfl hn1
      (by omega) (fun a ha ↦ hA.atom (oqLoop0A_mem_slot ha)) hnl
    -- `k = i`: the own path's mark
    simp only [oqC, hne1, ↓reduceIte, one_mul] at hik hk
    obtain rfl : k = i := by omega
    rw [hx] at hmks
    obtain rfl := hinj j hj s hs _ hmk hmks
    exact .inl (by simp only [hne1, ↓reduceIte]; exact h16)
  · have hbody : fl.body = oqLoop1T p.2.2.2.oq level0RowsFns p.2.1 := by
      have h := htail; unfold OqTail at h; rw [hb1] at h; exact h.1
    rw [hbody, oqLoop1T, holdsList_append, holdsList_flatC (oqLoop1A_flatC _ _)] at hb
    have hA := hb.1.monoC (C' := fun _ _ _ ↦ True) fun _ _ _ _ ↦ trivial
    have h12 : σ (.n 12) = σ (.n oqX) * σ (.n oqX) :=
      hA.atom (a := .mul (.n 12) (.n oqX) (.n oqX)) (by unfold oqLoop1A; simp)
    have hl12 : σ (.n 12) = gen ^ (2 * i) := by rw [h12, hx, ← pow_add, two_mul]
    simp only [oqC, hb1, ↓reduceIte] at hik hk
    rcases Nat.lt_or_ge k (2 * i + 1) with hk1 | hk1
    · -- `k = 2i`: the first path's mark, `x²`
      obtain rfl : k = 2 * i := by omega
      obtain ⟨s, hs, h18, hmks⟩ := oqSlot_sound (L := r.img) (k := 13) (mark := .n 12) (by omega) rfl hn1
        (by omega) (fun a ha ↦ hA.atom (by unfold oqLoop1A; simp only [List.mem_append]; tauto)) hnl
      rw [hl12] at hmks
      obtain rfl := hinj j hj s hs _ hmk hmks
      exact .inl (by simp only [hb1, ↓reduceIte]; exact h18)
    · -- `k = 2i + 1`: the second path's mark, `x²·g`
      obtain rfl : k = 2 * i + 1 := by omega
      obtain ⟨s, hs, h24, hmks⟩ := oqSlotG_sound (L := r.img) (k := 19) (link := .n 12) (by omega) rfl hn1
        (by omega) (fun a ha ↦ hA.atom (by unfold oqLoop1A; simp only [List.mem_append]; tauto)) hnl
      rw [hl12, ← pow_succ] at hmks
      obtain rfl := hinj j hj s hs _ hmk hmks
      exact .inr ⟨hb1, h24⟩

/-! ## At the deployed functions -/

/-- A loop's ghost words: the run before's pointer (loaded from the links), the tie. -/
@[expose] def oqLoopVg (p : FnId × FnId × FnId × OqShape) : List ℕ :=
  [oqWp p.2.2.2.oq (if p.2.2.2.base = 1 then oqAa else oqA0 p.2.2.2.oq) + 2, if p.2.2.2.base = 1 then 14 else 12]

/-- What the wrappers read of each row: three distinct functions, and the loop's ghost words' values below `GB`. -/
theorem oq_rows : ∀ p ∈ openingQueriesLoops, p.2.1 ≠ p.1 ∧ p.2.2.1 ≠ p.1 ∧ p.2.2.1 ≠ p.2.1 ∧
    oqWp p.2.2.2.oq (if p.2.2.2.base = 1 then oqAa else oqA0 p.2.2.2.oq) + 2 < GB ∧
    oqWp p.2.2.2.oq oqAf + 2 < GB := by
  native_decide

/-- **The loop's obligations at an honest instance**, for core data of the deployed loop with the registry's
contracts, its exempt runs those its entry allows, its ghost words the run before's pointer and the tie. -/
theorem oqLoop_semAt {r : Ref} (hr : r.Ok) {I : Inst}
    (hI : I ∈ honestInsts coreProgram B2C.fs B2C.H r.hdr r.T)
    (hM : OqM r I) {p : FnId × FnId × FnId × OqShape} (hp : p ∈ openingQueriesLoops)
    {σ : Val} {bufs : List ℕ} {kids : List Tree} (hIt : I.t = .node p.2.1 σ bufs kids) {Cf : CFun}
    (hfind : coreProgram.find? p.2.1 = some Cf.fn) (hsm : Cf.sm p.2.1 = some (oqLoopSem p.2.2.2.base p.2.2.2.pd))
    (hsmR : ∀ f ∈ level0RowsFns, Cf.sm f = some l0RowsSem) (hvk : vgK Cf.fn = some (oqLoopVg p))
    (hxpre : ∀ q ∈ Cf.xpre, oqXpre 10 p.2.2.2.pd q = true) (hxpost : ∀ q ∈ Cf.xpost, false = true)
    {σ' : Val} (hag : ∀ v : V, v.idx < GB → σ' v = σ v)
    (hvg : ∀ vs, vgK Cf.fn = some vs → Cf.H.sig.ghosts = vs.length ∧
      ∀ j v, vs[j]? = some v → σ' (.n (GB + j)) = σ (.n v))
    (hB : HonB r.img Cf I.fp σ') : SemF Cf r.img.read σ' := by
  obtain ⟨n, hn, hn1, hnl, hR⟩ := loop_at hr hI hM hp hIt
  obtain ⟨-, hb01, -, -, hpd24⟩ := oqSide_all p hp
  obtain ⟨-, -, -, hvb, -⟩ := oq_rows p hp
  obtain ⟨fm, fl, -, -, -, hfl, hpl, htail⟩ := oqFns_all p hp
  obtain rfl : fl = Cf.fn := Option.some.inj (hfl.symm.trans hfind)
  have hid : Cf.fn.id = p.2.1 := Program.id_of_find? hfind
  obtain ⟨hgh, hσg⟩ := hvg _ hvk
  have hxpost' : Cf.xpost = [] := List.eq_nil_iff_forall_not_mem.mpr fun q hq ↦ Bool.false_ne_true (hxpost q hq)
  obtain ⟨es0, vs0, -, hw0, -⟩ := hB.path
  have hag' : ∀ k, k ≤ 24 → σ' (.n k) = σ (.n k) := fun k hk ↦ hag (.n k) (by show k < GB; unfold GB; omega)
  have hQ' : σ' (.n oqQueries) = σ (.n oqQueries) := hag' _ (by native_decide)
  have hX' : σ' (.n oqX) = σ (.n oqX) := hag' _ (by native_decide)
  have hnl' : σ' (.n oqNLast) = gen ^ (n - 1) := (hag' _ (by native_decide)).trans hnl
  have hg0 : σ' (.n GB) = σ' (.n (oqWp p.2.2.2.oq (if p.2.2.2.base = 1 then oqAa else oqA0 p.2.2.2.oq) + 2)) :=
    (hσg 0 _ rfl).trans (hag (.n _) hvb).symm
  have hg1 : σ' (.n (GB + 1)) = σ' (.n (if p.2.2.2.base = 1 then 14 else 12)) :=
    (hσg 1 _ rfl).trans (hag' _ (by split_ifs <;> native_decide)).symm
  rcases hb01 with hb0 | hb1
  · have hne1 : ¬ p.2.2.2.base = 1 := by omega
    have hbody : Cf.fn.body = oqLoop0T p.2.2.2.oq Cf.fn.id := by
      have h := htail; unfold OqTail at h; rw [hb0] at h; rw [hid]; exact h
    simp only [hne1, ↓reduceIte] at hg0 hg1 hR
    refine oqLoop0_semF r.img (rd := r.img.read) rfl hpd24 hbody hpl (by rw [hid, hsm, hb0]; rfl) hxpre hxpost'
      (by rw [hgh]; rfl) hg0
      hg1 ⟨es0, vs0, hw0⟩ hB.holds hn hn1 hnl' fun i hx j hj k hik hm ↦ ?_
    rw [hQ'] at hm
    rw [hQ']
    have h := hR i (hX'.symm.trans hx) j hj k (by rw [hb0, oqC_zero, one_mul]; exact hik) hm
    rw [hb0] at h
    simp only [oqC_zero, one_mul] at h
    rcases h with h | h | ⟨h, -⟩
    · exact .inl h
    · exact .inr (by rw [hag' 16 (by native_decide)]; exact h)
    · exact h.elim
  · have hbody : Cf.fn.body = oqLoop1T p.2.2.2.oq level0RowsFns Cf.fn.id := by
      have h := htail; unfold OqTail at h; rw [hb1] at h; rw [hid]; exact h.1
    simp only [hb1, ↓reduceIte] at hg0 hg1 hR
    refine oqLoop1_semF r.img (rd := r.img.read) rfl hpd24 hbody hpl (by rw [hid, hsm, hb1]; rfl) hsmR hxpre hxpost'
      (by rw [hgh]; rfl)
      hg0 hg1 ⟨es0, vs0, hw0⟩ hB.holds hn hn1 hnl' fun i hx j hj k hik hm ↦ ?_
    rw [hQ'] at hm
    rw [hQ']
    have h := hR i (hX'.symm.trans hx) j hj k (by rw [oqC_one]; exact hik) hm
    simp only [oqC_one] at h
    rcases h with h | h | ⟨-, h⟩
    · exact .inl h
    · exact .inr (.inl (by rw [hag' 18 (by native_decide)]; exact h))
    · exact .inr (.inr (by rw [hag' 24 (by native_decide)]; exact h))

/-- **`opening_queries`' obligations at an honest instance**, for core data of the deployed specialization with the
registry's contracts (its own, its loop's, at level 0 `opening_first`'s), its run exempt at return every query's fold
(`oqXpost`). -/
theorem oqMain_semAt {r : Ref} {I : Inst} (hM : OqM r I) {p : FnId × FnId × FnId × OqShape}
    (hp : p ∈ openingQueriesLoops) {σ : Val} {bufs : List ℕ} {kids : List Tree}
    (hIt : I.t = .node p.1 σ bufs kids) {Cf : CFun} (hfind : coreProgram.find? p.1 = some Cf.fn)
    (hsm : Cf.sm p.1 = some oqSem) (hsml : Cf.sm p.2.1 = some (oqLoopSem p.2.2.2.base p.2.2.2.pd))
    (hsmf : p.2.2.2.base = 1 → Cf.sm p.2.2.1 = some (oqFirstSem p.2.2.2.pd))
    (hxpre : ∀ q ∈ Cf.xpre, false = true) (hxpost : ∀ q ∈ Cf.xpost, (q == oqXpost) = true)
    {σ' : Val} (hag : ∀ v : V, v.idx < GB → σ' v = σ v) (hB : HonB r.img Cf I.fp σ') :
    SemF Cf r.img.read σ' := by
  obtain ⟨n, N, odd, hn1, hn11, hnl, hNv, hodd, hoddv, hnN, -, hcov⟩ := (hM _ σ bufs kids hIt p hp).1 rfl
  obtain ⟨-, hb01, -, -, -⟩ := oqSide_all p hp
  obtain ⟨hlm, hfm', hfl, -, -⟩ := oq_rows p hp
  obtain ⟨fm, fl, hfm, hpm, hbm, -⟩ := oqFns_all p hp
  obtain rfl : fm = Cf.fn := Option.some.inj (hfm.symm.trans hfind)
  have hid : Cf.fn.id = p.1 := Program.id_of_find? hfind
  have hxpre' : Cf.xpre = [] := List.eq_nil_iff_forall_not_mem.mpr fun q hq ↦ Bool.false_ne_true (hxpre q hq)
  have hxpost' : ∀ q ∈ Cf.xpost, q = oqXpost := fun q hq ↦ beq_iff_eq.mp (hxpost q hq)
  have hag' : ∀ k, k ≤ 24 → σ' (.n k) = σ (.n k) := fun k hk ↦ hag (.n k) (by show k < GB; unfold GB; omega)
  have hnl' : σ' (.n oqMNLast) = gen ^ (n - 1) := (hag' _ (by native_decide)).trans hnl
  have hNv' : σ' (.n oqMN) = gen ^ N := (hag' _ (by native_decide)).trans hNv
  have hN : N < 2 ^ 32 := by
    have : N ≤ oqC p.2.2.2.base * N := Nat.le_mul_of_pos_left _ (by unfold oqC; split_ifs <;> omega)
    omega
  rcases hb01 with hb0 | hb1
  · obtain rfl : odd = 0 := by omega
    have hcov' : EndExec.MarksCover r.img.read (σ' (.n oqMQueries)) 0 n := by
      rw [hag' _ (by native_decide)]; exact hcov
    exact oqMain0_semF hb0 hbm hpm (by rw [hid]; exact hsm) (by rw [hsml, hb0]; rfl) (by rw [hid]; exact hlm)
      hxpre' hxpost' hB.holds hN (by omega) hn1 hnl' hNv' (by rw [hnN, hb0]; simp [oqC]) hcov'
  · have hcov' : EndExec.MarksCover r.img.read (σ' (.n oqMQueries)) odd n := by
      rw [hag' _ (by native_decide)]; exact hcov
    exact oqMain1_semF hb1 hbm hpm (by rw [hid]; exact hsm) (hsmf hb1) (by rw [hsml, hb1]; rfl)
      (by rw [hid]; exact hfm') (by rw [hid]; exact hlm) hfl hxpre' hxpost' hB.holds hN (by omega) hn1
      hnl' hNv' (by rw [← hb1]; exact hodd) ((hag' _ (by native_decide)).trans (hoddv hb1))
      (by rw [hnN, hb1]; simp [oqC]) hcov'

end

end LeanVM.Guest.CoreMode.Own.opening_queries
