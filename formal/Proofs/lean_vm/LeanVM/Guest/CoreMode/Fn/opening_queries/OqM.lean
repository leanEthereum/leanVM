/-
  LeanVM.Guest.CoreMode.Fn.opening_queries.OqM

  The level's marks at the opening functions' instances (`OqM`), carried to every honest instance.
-/

module

import LeanVM.Guest.B1.Opening.Marks
import LeanVM.Guest.B1.Whir.LqSound
import LeanVM.Guest.CoreMode.Fn.opening_queries.OqQ
public import LeanVM.Guest.CoreMode.Fn.opening_queries.OqMDefs
public import LeanVM.Guest.CoreMode.Fam.Down
public import LeanVM.Guest.Memory.GuestLoops.Data
public import LeanVM.Guest.B1.Whir.HelperTables
public import LeanVM.Guest.B1.Whir.HelperT
import LeanVM.Guest.B1.Whir.LqFrame
import LeanVM.Guest.CoreMode.Fn.open_stacked.LqQ
import LeanVM.Guest.CoreMode.Fn.verify_bus_gkr.ResGkrS
import LeanVM.Guest.CoreMode.Fn.verify_bus_gkr.GlCaller
import LeanVM.Guest.CoreMode.Fam.MonoChain
import LeanVM.Guest.EndExecW
import LeanVM.Guest.CoreMode.Fam.RefAll
import LeanVM.Guest.EndExecDefs
import LeanVM.Guest.B1.Opening.QueriesMainW
import LeanVM.Guest.B1.Opening.QueriesMain
import LeanVM.Guest.B1.Opening.Level0Fns
import LeanVM.Guest.B1.Opening.QueriesFns
import LeanVM.Guest.B1.Whir.HelperAll
import LeanVM.Guest.B1.Whir.LqSound
import LeanVM.Guest.B1.Opening.QueriesAllW
import LeanVM.Guest.B1.Place.LqProof
import LeanVM.Guest.Value.FieldBits
import Clean.Circuit.Basic
import Std.Tactic.BVDecide.Normalize.Bool

/-!
# The level's marks at the opening functions' instances

`oqM_all`: `OqM` at every honest instance, carried down the tree in four kinds of step (`oqM_step`).

* `level_queries` to `opening_queries`: the callee's meaning at its own frame (`opening_queries_all_sound`) gives its
  marks (`marks_of_meaning`), `level_queries`' constants its counts (`lq_consts`).
* `opening_queries` to its loop, the loop to itself, `opening_queries` to `opening_first`: the callee's records and
  last query's word are the caller's, so are its marks.
-/

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.B1
open LeanVM.Guest.Value
open LeanVM.Guest.CoreMode (oqC)
open LeanVM.Protocol.Verifier (gen eOfNat)

public section

/-! ## The table's facts -/

/-- An entry's `opening_queries` has its base. -/
theorem lq_oq_base : ∀ e ∈ Whir.lqTable, ∀ p ∈ openingQueriesLoops,
    p.1 = Whir.oqName e.2.2.1 e.2.2.2.1 e.2.2.2.2.1 (e.2.2.2.2.2.1 - e.2.2.2.2.2.2.1) → p.2.2.2.base = e.2.2.1 := by
  native_decide

/-- A level's count of queries is read off its last query's word. -/
private theorem n_eq {x : E} {a b : ℕ} (ha1 : 1 ≤ a) (ha : a ≤ 2 ^ 11) (hxa : x = gen ^ (a - 1)) (hb1 : 1 ≤ b)
    (hb : b ≤ 2 ^ 11) (hxb : x = gen ^ (b - 1)) : a = b := by
  have := gen_pow_inj (a := a - 1) (b := b - 1) (by omega) (by omega) (hxa.symm.trans hxb)
  omega

/-- **A level's marks, from `opening_queries`' meaning** at its `n` paths, after `odd ≤ 1` alone. -/
theorem marks_of_meaning {sh : OqShape} {cd n N odd : ℕ} {ws : List QW} {rd : Reader}
    {capL flagsL coefs queries tabs nG oddG nLast zeros : E} {rets : List E}
    (hm : MeaningOpeningQueries sh cd n N odd rd ws
      [capL, flagsL, coefs, queries, tabs, nG, oddG, nLast, zeros] rets)
    (hodd : odd ≤ 1) (hwl : ws.length = n) (hn : n < ordG) :
    MarksInj rd queries n ∧ MarksCover rd queries odd n := by
  obtain ⟨-, -, -, -, -, -, slots, -, -, hopen, -⟩ := hm
  have hs : ∀ j < n, slots.getD j 0 < n ∧ LoadHolds rd queries (qMark + slots.getD j 0) (oqMark odd j) :=
    fun j hj ↦ ⟨(hopen j (by omega)).1, (hopen j (by omega)).2.2.2.1⟩
  have hmi := oqMark_inj hodd hn
  obtain ⟨-, hcov⟩ := marks_cover (slot := fun j ↦ slots.getD j 0) hmi hs
  refine ⟨fun j hj j' hj' v h h' ↦ ?_, fun j hj ↦ ?_⟩
  · obtain ⟨k, hk, rfl⟩ := hcov j hj
    obtain ⟨k', hk', rfl⟩ := hcov j' hj'
    rw [hmi k hk k' hk' ((loadHolds_unique (hs k hk).2 h).trans (loadHolds_unique h' (hs k' hk').2))]
  · obtain ⟨k, hk, rfl⟩ := hcov j hj
    exact ⟨k, hk, (hs k hk).2⟩

variable {r : Ref}

/-- A level's queries: `lqOdd` alone, then `lqIters` iterations of `c` each. -/
theorem lq_count (q base : ℕ) : q = Whir.lqOdd q base + oqC base * Whir.lqIters q base := by
  unfold Whir.lqOdd Whir.lqIters oqC
  split_ifs <;> omega

/-- **The level's marks pass down**: from `level_queries` to `opening_queries`, from it to its loop and to
`opening_first`, and from one iteration to the next. -/
theorem oqM_step (hr : r.Ok) :
    Res.KidStep coreProgram r.img.read B2C.H (honestInsts coreProgram B2C.fs B2C.H r.hdr r.T) (OqM r) := by
  intro I hI fI σI bufsI kidsI hIt fnI hfI es vs hw hh i c J hci hJS hk _ _ hname hval hph hQI
    f σ bufs kids hJt p hp
  have hc : c ∈ calls es := List.mem_of_getElem? hci
  have hκ : r.κ ≤ 32 := le_trans (logMemorySize_le_28 (e := r.exec) hr.size) (by norm_num)
  obtain ⟨fn, hfn, hpar⟩ := kid_fn hJt hval hph
  have hcf : c.f = f := by rw [← hname, hJt]; rfl
  obtain ⟨hcal1, hcal2, hcal3⟩ := oq_callers p hp
  obtain ⟨hnl1, hnl3⟩ := oq_notLoop p hp
  obtain ⟨fm, fl, hfm, hpm, hbm, hfl, hpl, htail⟩ := oqFns_all p hp
  obtain ⟨-, hb01, -, -, -⟩ := oqSide_all p hp
  -- the caller's body, in the program's relation
  obtain ⟨args, rets, hv⟩ := hr.instValid hI hIt
  obtain ⟨-, hbK⟩ := Res.holds_of_valid Res.fs_pos hv hfI
  have hbI : Stmt.HoldsList (coreProgram.Rel r.img.read) r.img.read σI fnI.body False (· = rets) :=
    holdsList_mono (fun _ _ _ h ↦ Res.KidRel.rel h) fnI.body id (fun _ h ↦ h) hbK
  refine ⟨fun hf1 ↦ ?_, fun hf2 ↦ ?_, fun hf3 hb1 ↦ ?_⟩
  · -- `opening_queries`, from `level_queries`
    subst hf1
    rcases gl_caller hfI hw hc hcal1 hcf with h | ⟨h, hl⟩
    swap
    · subst h; rw [loop_eq_loopsJ hfI, hnl1] at hl; cases hl
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
    obtain ⟨hq1, hq11⟩ := Whir.lq_queries he
    obtain ⟨fn', hfn', -, hbody⟩ := Whir.lqTable_ok e he
    obtain rfl : fnI = fn' := Option.some.inj (hfI.symm.trans hfn')
    -- the call's site
    have hsites := Res.calls_sites (by rw [hbody]; exact lq_oq_sites e he) hw c hc
    have hany : openingQueriesLoops.any (·.1 == c.f) = true :=
      List.any_eq_true.mpr ⟨p, hp, by rw [hcf]; exact beq_self_eq_true _⟩
    simp only [hany, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hsites
    obtain ⟨hname', hargs⟩ := hsites
    have hbase := lq_oq_base e he p hp (hcf.symm.trans hname')
    have hb1' : p.2.2.2.base ≤ 1 := by rcases hb01 with h | h <;> omega
    -- the counts and the last query's word, constants of the caller's body
    obtain ⟨hit, hod, hlast⟩ := Whir.lq_consts (lt_of_le_of_lt hq11 (by native_decide)) (by rw [← hbody]; exact hbI)
    -- the callee's parameters
    obtain rfl : fm = fn := Option.some.inj (hfm.symm.trans hfn)
    rw [hpm, hargs] at hpar
    have p5 := params_get hpar (k := oqMN) (by native_decide) rfl
    have p6 := params_get hpar (k := oqMOdd) (by native_decide) rfl
    have p7 := params_get hpar (k := oqMNLast) (by native_decide) rfl
    -- the callee's records, and its meaning at its own frame
    obtain ⟨n, cd, hn1, hn11, hcd2, hcd8, hnl, hrecs, -, hT⟩ := (oqQ_all hr J hJS p.1 σ bufs kids hJt p hp).1 rfl
    obtain rfl : n = e.2.1 := n_eq hn1 hn11 hnl hq1 hq11 (by rw [p7, hlast])
    obtain ⟨argsJ, retsJ, hvJ⟩ := hr.instValid hJS hJt
    obtain ⟨hpJ, hbKJ⟩ := Res.holds_of_valid Res.fs_pos hvJ hfm
    have hbJ : Stmt.HoldsList (coreProgram.Rel r.img.read) r.img.read σ fm.body False (· = retsJ) :=
      holdsList_mono (fun _ _ _ h ↦ Res.KidRel.rel h) fm.body id (fun _ h ↦ h) hbKJ
    obtain ⟨V, hU, -⟩ := Whir.frameMap_at hfm hpJ hbJ
    have hargsJ : argsJ = [σ (.n 0), σ (.n 1), σ (.n 2), σ (.n 3), σ (.n 4), σ (.n 5), σ (.n 6), σ (.n 7),
        σ (.n 8)] := by
      rw [← hpJ, hpm]; rfl
    subst hargsJ
    obtain ⟨N, odd, hm⟩ := opening_queries_all_sound p hp cd e.2.1 hcd2 hcd8 hq1 (by omega) hκ r.img
      r.img.read rfl _ V hU (fun _ _ _ h ↦ h) fm σ _ retsJ hfm hpJ hbJ hnl hrecs hT
    obtain ⟨-, hnG, -, hoddG, hoddle, hwl, -⟩ := id hm
    -- its counts, `level_queries`' constants
    obtain ⟨hN, hO⟩ := meaning_counts (N' := Whir.lqIters e.2.1 p.2.2.2.base)
      (odd' := Whir.lqOdd e.2.1 p.2.2.2.base) hm hb1' (by unfold Whir.lqIters; split_ifs <;> omega)
      (by unfold Whir.lqOdd; split_ifs <;> omega) (by rw [p5, hit, hbase]) fun _ ↦ by rw [p6, hod, hbase]
    have hcnt := lq_count e.2.1 p.2.2.2.base
    have hlen : (oqsOf p.2.2.2.oq odd level0RowFns level0RowsFns p.2.2.1 p.2.1 N r.img.read σ V).length = e.2.1 := by
      rw [hwl, hN, hO]; exact B1.oqCount_lq _ _
    obtain ⟨hinj, hcov⟩ := marks_of_meaning hm (le_trans hoddle hb1') hlen (lt_of_le_of_lt hq11 (by native_decide))
    exact ⟨e.2.1, N, odd, hq1, hq11, hnl, hnG, hoddle, hoddG, by rw [hN, hO]; exact hcnt, hinj, hcov⟩
  · -- the loop
    subst hf2
    obtain rfl : fn = fl := Option.some.inj (hfn.symm.trans hfl)
    rw [hpl] at hpar
    rcases gl_caller hfI hw hc hcal2 hcf with h | ⟨h, -⟩
    · -- from `opening_queries`
      rw [List.mem_singleton] at h
      subst h
      obtain rfl : fnI = fm := Option.some.inj (hfI.symm.trans hfm)
      obtain ⟨n, -, -, hn1, hn11, hnl, -, -, -, -, hinj, -⟩ := (hQI p.1 σI bufsI kidsI hIt p hp).1 rfl
      have hsites := Res.calls_sites (by rw [hbm]; exact oq_main_sites p hp) hw c hc
      simp only [hcf, bne_self_eq_false, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hsites
      rw [hsites.1] at hpar
      have p3 := params_get (n := 10) hpar (k := oqQueries) (by native_decide) rfl
      have p4 := params_get (n := 10) hpar (k := oqNLast) (by native_decide) rfl
      exact ⟨n, hn1, hn11, by rw [p4]; exact hnl, by rw [p3]; exact hinj⟩
    · -- its own tail call
      subst h
      obtain rfl : fnI = fn := Option.some.inj (hfI.symm.trans hfl)
      obtain ⟨n, hn1, hn11, hnl, hinj⟩ := (hQI p.2.1 σI bufsI kidsI hIt p hp).2.1 rfl
      unfold OqTail at htail
      -- the next frame's records and last query's word are this one's
      have hnextP : ∀ {A : List Stmt} {g : ℕ}, fnI.body = A ++ oqNextT g p.2.1 → FlatC A →
          (∀ f args rets, Stmt.call f args rets ∈ A → f ≠ p.2.1) →
          (∀ x fs args rets, Stmt.dispatch x fs args rets ∈ A → fs.all (· != p.2.1) = true) →
          (∀ a, a ∈ oqGuardA g → a ∈ A) → BlockOkC (coreProgram.Rel r.img.read) r.img.read σI A →
          σ (.n oqQueries) = σI (.n oqQueries) ∧ σ (.n oqNLast) = σI (.n oqNLast) := by
        intro A g hbl hF hnc hnd hsub hA
        have hnext := loop_next_args hpl hbl hF hnc hnd hsub hA hw hc hcf
        rw [hnext] at hpar
        exact ⟨params_get (n := 10) hpar (k := oqQueries) (by native_decide) rfl,
          params_get (n := 10) hpar (k := oqNLast) (by native_decide) rfl⟩
      suffices H : σ (.n oqQueries) = σI (.n oqQueries) ∧ σ (.n oqNLast) = σI (.n oqNLast) by
        exact ⟨n, hn1, hn11, by rw [H.2]; exact hnl, by rw [H.1]; exact hinj⟩
      rcases hb01 with hb0 | hb1
      · rw [hb0] at htail
        have hbl : fnI.body = oqLoop0A p.2.2.2.oq ++ oqNextT (oqEnd p.2.2.2.oq (oqA0 p.2.2.2.oq) false) p.2.1 :=
          htail
        have hF := oqLoop0A_flat p.2.2.2.oq
        have hA : BlockOkC (coreProgram.Rel r.img.read) r.img.read σI (oqLoop0A p.2.2.2.oq) := by
          have h := hbI
          rw [hbl, holdsList_append, holdsList_flatC (flatC_of_flat hF)] at h
          exact h.1
        exact hnextP hbl (flatC_of_flat hF)
          (fun f a r h ↦ by rcases hF _ h with ⟨_, h'⟩ | ⟨_, _, h', _⟩ <;> cases h')
          (fun x fs a r h ↦ by rcases hF _ h with ⟨_, h'⟩ | ⟨_, _, h', _⟩ <;> cases h')
          (fun a h ↦ by unfold oqLoop0A; exact List.mem_append_right _ h) hA
      · rw [hb1] at htail
        obtain ⟨htail, -⟩ := htail
        have hbl : fnI.body = oqLoop1A p.2.2.2.oq level0RowsFns ++
            oqNextT (oqEnd p.2.2.2.oq (oqAbt p.2.2.2.oq) false) p.2.1 := htail
        have hF := oqLoop1A_flatC p.2.2.2.oq level0RowsFns
        have hA : BlockOkC (coreProgram.Rel r.img.read) r.img.read σI (oqLoop1A p.2.2.2.oq level0RowsFns) := by
          have h := hbI
          rw [hbl, holdsList_append, holdsList_flatC hF] at h
          exact h.1
        exact hnextP hbl hF (fun f a r h ↦ absurd h ((loop1A_calls _ _).1 f a r))
          (fun x fs a r h ↦ by rw [(loop1A_calls _ _).2 x fs a r h]; exact level0Rows_ne p hp)
          (fun a h ↦ by unfold oqLoop1A; exact List.mem_append_right _ h) hA
  · -- `opening_first`, from `opening_queries` at level 0
    subst hf3
    have htail' := htail
    unfold OqTail at htail'
    rw [hb1] at htail'
    obtain ⟨-, ff, hff, hpf, -⟩ := htail'
    obtain rfl : fn = ff := Option.some.inj (hfn.symm.trans hff)
    rcases gl_caller hfI hw hc (hcal3 hb1) hcf with h | ⟨h, hl⟩
    swap
    · subst h; rw [loop_eq_loopsJ hfI, hnl3 hb1] at hl; cases hl
    rw [List.mem_singleton] at h
    subst h
    obtain rfl : fnI = fm := Option.some.inj (hfI.symm.trans hfm)
    obtain ⟨n, -, -, hn1, hn11, hnl, -, -, -, -, hinj, -⟩ := (hQI p.1 σI bufsI kidsI hIt p hp).1 rfl
    have hsites := Res.calls_sites (by rw [hbm]; exact oq_main_sites p hp) hw c hc
    simp only [hcf, bne_self_eq_false, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hsites
    rw [hpf, hsites.2] at hpar
    have p3 := params_get (n := 8) hpar (k := oqFQueries) (by native_decide) rfl
    have p6 := params_get (n := 8) hpar (k := oqFNLast) (by native_decide) rfl
    exact ⟨n, hn1, hn11, by rw [p6]; exact hnl, by rw [p3]; exact hinj⟩

/-- **The level's marks at every honest instance of an opening function.** -/
theorem oqM_all (hr : r.Ok) :
    ∀ J ∈ honestInsts coreProgram B2C.fs B2C.H r.hdr r.T, OqM r J := by
  refine insts_all hr (oqM_step hr) fun J hroot f σ bufs kids hJt p hp ↦ ?_
  have hm := hroot _ _ _ _ hJt
  obtain ⟨h1, h2, h3⟩ := oq_ne_main p hp
  refine ⟨fun hf ↦ absurd (hf ▸ hm) h1, fun hf ↦ absurd (hf ▸ hm) h2, fun hf hb ↦ absurd (hf ▸ hm) (h3 hb)⟩

end

end LeanVM.Guest.EndExec
