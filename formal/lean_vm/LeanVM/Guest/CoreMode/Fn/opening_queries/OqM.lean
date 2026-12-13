/-
  LeanVM.Guest.CoreMode.Fn.opening_queries.OqM

  The level's marks at the opening functions' instances (`OqM`), carried to every honest instance.
-/

module

import LeanVM.Guest.CoreMode.Fn.opening_queries.OqMLink
import LeanVM.Guest.CoreMode.Fn.opening_queries.OqQ
public import LeanVM.Guest.CoreMode.Fn.opening_queries.OqMDefs
public import LeanVM.Guest.CoreMode.Fam.Down
public import LeanVM.Guest.Memory.GuestLoops.Data
public import LeanVM.Guest.B1.Whir.HelperTables
import LeanVM.Guest.CoreMode.Fn.opening_queries.Sub
import LeanVM.Guest.B1.Whir.LqMarks
import LeanVM.Guest.CoreMode.Fn.open_stacked.LqQ
import LeanVM.Guest.CoreMode.Fn.verify_bus_gkr.ResGkrS
import LeanVM.Guest.CoreMode.Fn.verify_bus_gkr.GlCaller
import LeanVM.Guest.CoreMode.Fam.LoopCtr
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
import LeanVM.Guest.Value.FieldBits
import Clean.Circuit.Basic
import Std.Tactic.BVDecide.Normalize.Bool

/-!
# The level's marks at the opening functions' instances

`oqM_all`: `OqM` at every honest instance, carried down the tree in four kinds of step (`oqM_step`).

* `level_queries` to `opening_queries`: the callee's meaning and `level_repeats`' give the counts and the marks, at
  most the opened paths' count of them, no two at one position (`Whir.lq_marksAt`).
* `opening_queries` to its loop: the links start with `0`, or at level 0 past the odd first position, whose path
  `opening_first` stored at `links[1]` (`oqFirst_sound`, `first_rec`, `link_paths`). The counter starts at `1`, below
  the bound (`loop_ctr_lt`).
* The loop to itself: the iteration's paths take the link cell past them (`oqIter0_sound`, `oqIter1_sound`,
  `link_paths`); the counter `x·g` stays below the bound.
* `opening_queries` to `opening_first` (level 0), called on the odd branch only (`first_called`): its own path is tied
  below the loop's `2N` paths (`oq_sub`), so with at most `1 + 2N` marked queries none lies below its position.
-/

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.B1
open LeanVM.Guest.Value
open LeanVM.Guest.CoreMode (Mk posOf marked MarkUniq oqC)
open LeanVM.Protocol.Verifier (gen eOfNat)

public section

/-! ## The table's facts -/

/-- Each loop's facts (`Data.loopsJ`): a loop helper ending at its second parameter. -/
theorem oq_loopsJ : ∀ p ∈ openingQueriesLoops, Data.loopsJ (p.2.1 - 1) = (true, some none) := by
  decide +kernel

theorem oq_first_ne_loop : ∀ p ∈ openingQueriesLoops, p.2.2.1 ≠ p.2.1 := by
  decide +kernel

/-- An entry's `opening_queries` has its base. -/
theorem lq_oq_base : ∀ e ∈ Whir.lqTable, ∀ p ∈ openingQueriesLoops,
    p.1 = Whir.oqName e.2.2.1 e.2.2.2.1 e.2.2.2.2.1 (e.2.2.2.2.2.1 - e.2.2.2.2.2.2.1) → p.2.2.2.base = e.2.2.1 := by
  decide +kernel

/-- A level's count of queries is read off its last query's word. -/
theorem n_eq {x : E} {a b : ℕ} (ha1 : 1 ≤ a) (ha : a ≤ 2 ^ 11) (hxa : x = gen ^ (a - 1)) (hb1 : 1 ≤ b)
    (hb : b ≤ 2 ^ 11) (hxb : x = gen ^ (b - 1)) : a = b := by
  have := gen_pow_inj (a := a - 1) (b := b - 1) (by omega) (by omega) (hxa.symm.trans hxb)
  omega

variable {r : Ref}

/-- **The level's marks pass down**: from `level_queries` to `opening_queries`, from it to its loop and to
`opening_first`, and from one iteration to the next. -/
theorem oqM_step (hr : r.Ok) :
    Res.KidStep coreProgram r.img.read B2C.H (honestInsts coreProgram B2C.fs B2C.H r.hdr r.T) (OqM r) := by
  intro I hI fI σI bufsI kidsI hIt fnI hfI es vs hw hh i c J hci hJS hk _ _ hname hval hph hQI
    f σ bufs kids hJt p hp
  have hc : c ∈ calls es := List.mem_of_getElem? hci
  have hκ : r.κ ≤ 32 := le_trans (logMemorySize_le_28 (e := r.exec) hr.size) (by norm_num)
  have h23 : 23 ≤ r.κ := twentyThree_le_logMem _
  obtain ⟨fn, hfn, hpar⟩ := kid_fn hJt hval hph
  have hcf : c.f = f := by rw [← hname, hJt]; rfl
  obtain ⟨hcal1, hcal2, hcal3⟩ := oq_callers p hp
  obtain ⟨hnl1, hnl3⟩ := oq_notLoop p hp
  obtain ⟨fm, fl, hfm, hpm, hbm, hfl, hpl, htail⟩ := oqFns_all p hp
  obtain ⟨hs, hb01, hpd, -, hpd24⟩ := oqSide_all p hp
  -- the caller's body, in the program's relation, and a frame map naming its frame
  obtain ⟨args, rets, hv⟩ := hr.instValid hI hIt
  obtain ⟨hpI, hbK⟩ := Res.holds_of_valid Res.fs_pos hv hfI
  have hbI : Stmt.HoldsList (coreProgram.Rel r.img.read) r.img.read σI fnI.body False (· = rets) :=
    holdsList_mono (fun _ _ _ h ↦ Res.KidRel.rel h) fnI.body id (fun _ h ↦ h) hbK
  obtain ⟨V, hU, -⟩ := Whir.frameMap_at hfI hpI hbI
  have hf6 : p.2.2.2.base = 1 → p.2.2.2.folds = 6 := fun hb1 ↦ by
    rcases hs with ⟨-, h⟩ | ⟨h, -⟩
    · exact h
    · exact absurd ((show p.2.2.2.base = 0 from h).symm.trans hb1) (by decide)
  refine ⟨fun hf1 ↦ ?_, fun hf2 ↦ ?_, fun hf3 hb1 ↦ ?_⟩
  · -- `opening_queries`, from `level_queries`
    subst hf1
    rcases gl_caller hfI hw hc hcal1 hcf with h | ⟨h, hl⟩
    swap
    · subst h; rw [loop_eq_loopsJ hfI, hnl1] at hl; cases hl
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
    obtain ⟨hrec, hst⟩ := lqQ_all hr I hI e.1 σI bufsI kidsI hIt e he rfl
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
    -- the last query's word, a constant of the body
    have hlast : σI (.n (CoreMode.Own.level_queries.lqH e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2.2.2.1).2.2.2.1) =
        gen ^ (e.2.1 - 1) := by
      have hA := hbI
      rw [hbody, Whir.lqBody, Whir.holdsList_flat_ret _ (Whir.lqBodyR_flat _ _ _ _ _ _ _ _)] at hA
      have h := hA.1 _ (by
        rw [CoreMode.Own.level_queries.lqBodyR_split]
        exact List.mem_append_left _ (CoreMode.Own.level_queries.lqLast_mem _ _ _ _))
      rw [Whir.stmtOk_atom, Whir.holds_const] at h
      rw [h, Whir.gw_eq (lt_of_le_of_lt (Nat.sub_le _ _) (lt_of_le_of_lt hq11 (by decide)))]
    -- the callee's meaning: its counts and the level's marks
    obtain ⟨N, odd, hNo, hnG, hodd, hoddG, hcq, hcard, hUq⟩ := Whir.lq_marksAt hκ (le_trans (by decide) h23)
      r.img rfl (fun _ _ _ h ↦ h) he hfI hbI hrec hst
    have hcount : oqCount odd e.2.2.1 N = odd + oqC p.2.2.2.base * N := by
      unfold oqCount oqC
      rw [← hbase]
      split_ifs with h1
      · rfl
      · omega
    -- the callee's parameters
    obtain rfl : fn = fm := Option.some.inj (hfn.symm.trans hfm)
    rw [hpm, hargs] at hpar
    have p3 := params_get hpar (k := oqMQueries) (by decide) rfl
    have p5 := params_get hpar (k := oqMN) (by decide) rfl
    have p6 := params_get hpar (k := oqMOdd) (by decide) rfl
    have p7 := params_get hpar (k := oqMNLast) (by decide) rfl
    refine ⟨e.2.1, N, odd, hNo, le_trans (by unfold oqCount; split_ifs <;> omega) hcq, by rw [p5, hnG],
      by rw [hbase]; exact hodd, fun h ↦ by rw [p6]; exact hoddG (hbase ▸ h),
      hq1, hq11, by rw [p7, hlast], by rw [p3, ← hcount]; exact hcard, by rw [p3]; exact hUq⟩
  · -- the loop
    subst hf2
    obtain rfl : fn = fl := Option.some.inj (hfn.symm.trans hfl)
    rw [hpl] at hpar
    obtain ⟨hlp, hend⟩ := Prod.mk.inj ((loopsJ_find hfl).symm.trans (oq_loopsJ p hp))
    -- the counter lies below the bound
    have hctr : ∀ {N : ℕ}, σ (.n oqN) = gen ^ N → N ≤ 2 ^ 11 → ∃ j < N, σ (.n oqX) = gen ^ j :=
      fun h1 hN ↦ loop_ctr_lt hr hJS hJt hfl hlp hend (by rw [hpl]; exact rfl) h1 (by omega)
    rcases gl_caller hfI hw hc hcal2 hcf with h | ⟨h, -⟩
    · -- `opening_queries`' entry: `odd` paths before the links the loop starts from
      rw [List.mem_singleton] at h
      subst h
      obtain rfl : fnI = fm := Option.some.inj (hfI.symm.trans hfm)
      obtain ⟨n, cd, hq⟩ := (oqQ_all hr I hI p.1 σI bufsI kidsI hIt p hp).1 rfl
      obtain ⟨nM, N, odd, hNo, hNn, hσN, hodd, hoddG, hMk⟩ := (hQI p.1 σI bufsI kidsI hIt p hp).1 rfl
      obtain ⟨hn1, hn11, -, hcd8, hnl, hrecs, -, hT⟩ := hq
      have hnM : nM = n := n_eq hMk.1 hMk.2.1 hMk.2.2.1 hn1 hn11 hnl
      rw [hnM] at hMk hNn
      have hd : p.2.2.2.pd + cd ≤ 64 := by omega
      have hsites := Res.calls_sites (by rw [hbm]; exact oq_main_sites p hp) hw c hc
      simp only [hcf, bne_self_eq_false, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hsites
      rw [hsites.1] at hpar
      have p0 := params_get (n := 10) hpar (k := oqX) (by decide) rfl
      have p1 := params_get (n := 10) hpar (k := oqN) (by decide) rfl
      have p2 := params_get (n := 10) hpar (k := oqLinks) (by decide) rfl
      have p3 := params_get (n := 10) hpar (k := oqQueries) (by decide) rfl
      have p4 := params_get (n := 10) hpar (k := oqNLast) (by decide) rfl
      have hN : σ (.n oqN) = gen ^ N := by rw [p1, hσN]
      obtain ⟨j, hjN, -⟩ := hctr hN (by omega)
      -- the start `1`, and the links after the `odd` paths
      suffices H : σ (.n oqX) = 1 ∧ LinkBefore r.img.read p.2.2.2.pd (σ (.n oqQueries))
          (σ (.n oqLinks) * σ (.n oqX) ^ oqC p.2.2.2.base) n odd by
        refine ⟨n, N, odd, 0, hNo, hNn, hN, by omega, by rw [H.1, pow_zero], hodd, by rw [p3, p4]; exact hMk, ?_⟩
        rw [Nat.mul_zero, Nat.add_zero]
        exact H.2
      have hbK' := hbI
      rw [hbm, oqMainT, holdsList_append] at hbK'
      rcases hb01 with hb0 | hb1
      · have hb' : p.2.2.2.oq.base = 0 := hb0
        simp only [oqMainA, hb', Nat.zero_ne_one, ↓reduceIte, oqMK, oqMCallArgs, oqMLoopLinks, Stmt.HoldsList,
          Stmt.Holds, List.map_cons, List.map_nil] at hbK'
        obtain ⟨-, -, -, h12, hl12, -, -, h15, -⟩ := hbK'
        have h12' : σI (.n 12) = word 0 0 := h12
        have h15' : σI (.n 15) = word 1 0 := h15
        have hl12' : LoadHolds r.img.read (σI (.n 11)) 0 (σI (.n 12)) := hl12
        rw [h12', word_zero] at hl12'
        rw [show oqMK p.2.2.2.oq = 15 by simp [oqMK, hb']] at p0
        rw [show oqMLoopLinks p.2.2.2.oq = 11 by simp [oqMLoopLinks, hb']] at p2
        have hx1 : σ (.n oqX) = 1 := by rw [p0, h15', word_one]
        refine ⟨hx1, fun v hv ↦ .inl ⟨?_, by omega⟩⟩
        rw [p2, hx1, one_pow, mul_one] at hv
        exact loadHolds_unique hv hl12'
      · have hb' : p.2.2.2.oq.base = 1 := hb1
        simp only [oqMainA, hb', ↓reduceIte, oqMK, oqMCallArgs, oqMLoopLinks, Stmt.HoldsList, Stmt.Holds,
          List.map_cons, List.map_nil] at hbK'
        obtain ⟨-, -, -, -, -, -, h15, hl15, h16, h17, -, hzero, hnz⟩ := hbK'
        have h15' : σI (.n 15) = word 0 0 := h15
        have h16' : σI (.n 16) = word 1 0 := h16
        have h17' : σI (.n 17) = σI (.n oqMOdd) + σI (.n 16) := h17
        have hl15' : LoadHolds r.img.read (σI (.n 14)) 0 (σI (.n 15)) := hl15
        rw [h15', word_zero] at hl15'
        rw [show oqMK p.2.2.2.oq = 22 by simp [oqMK, hb']] at p0
        rw [show oqMLoopLinks p.2.2.2.oq = 19 by simp [oqMLoopLinks, hb']] at p2
        have hodd1 : odd ≤ 1 := by rw [← hb1]; exact hodd
        by_cases h0 : σI (.n 17) = 0
        · obtain ⟨h19, -, -, h22, -⟩ := hzero h0
          have h19' : σI (.n 19) = σI (.n 14) * σI (.n oqMOdd) := h19
          have h22' : σI (.n 22) = word 1 0 := h22
          rw [h17', h16', word_one] at h0
          have hM1 : σI (.n oqMOdd) = 1 := e_add_eq_zero_iff.mp h0
          have hodd0 : odd = 0 :=
            (gen_pow_eq_one_iff (by omega)).mp ((hoddG hb1).symm.trans hM1)
          have hx1 : σ (.n oqX) = 1 := by rw [p0, h22', word_one]
          refine ⟨hx1, fun v hv ↦ .inl ⟨?_, hodd0⟩⟩
          rw [p2, hx1, h19', hM1, one_pow, mul_one, mul_one] at hv
          exact loadHolds_unique hv hl15'
        · obtain ⟨h18, hass, hfirst, h19, -, -, h22, -⟩ := hnz h0
          have h18' : σI (.n 18) = word 2 0 := h18
          have hass' : σI (.n oqMOdd) + σI (.n 18) = 0 := hass
          have h19' : σI (.n 19) = σI (.n 14) * σI (.n oqMOdd) := h19
          have h22' : σI (.n 22) = word 1 0 := h22
          rw [h18', word_gen] at hass'
          have hMg : σI (.n oqMOdd) = gen := e_add_eq_zero_iff.mp hass'
          have hodd1' : odd = 1 :=
            gen_pow_inj (by omega) (by omega) (((hoddG hb1).symm.trans hMg).trans (pow_one gen).symm)
          unfold OqTail at htail
          rw [hb1] at htail
          obtain ⟨-, ff, hff, hpf, hbf⟩ := htail
          -- `opening_first`'s path at `links[0]`, its run at `links[1]`
          obtain ⟨slot, hpath⟩ := oqFirst_sound hκ (L := r.img) rfl hb1 (hf6 hb1)
            hpd hpd24 hcd8 hn1 (by omega) hU
            l0All hff hpf hbf hfirst hnl hrecs hT
          obtain ⟨sl, hsl, hrec, hbp⟩ := first_rec hκ (L := r.img) rfl hd hn1 (by omega) hU
            l0All hff hpf hbf hfirst hnl hrecs
          have hL : LinkBefore r.img.read p.2.2.2.pd (σI (.n oqMQueries)) (σI (.n 14)) n 0 :=
            fun v hv ↦ .inl ⟨loadHolds_unique hv hl15', rfl⟩
          have hlk := link_paths (sh := p.2.2.2) hrecs hd (D := 1) Nat.one_pos
            (W := fun _ ↦ oqFirstW p.2.2.2.oq level0RowFns r.img.read V
              (V p.2.2.1 (oqFirstArgs σI) []))
            (fun m hm ↦ by obtain rfl : m = 0 := (by omega); exact ⟨slot, hpath⟩) hL hsl hrec hbp
          have hx1 : σ (.n oqX) = 1 := by rw [p0, h22', word_one]
          refine ⟨hx1, ?_⟩
          rw [p3, p2, hx1, one_pow, mul_one, h19', hMg, ← pow_one gen, hodd1']
          exact hlk
    · -- the loop's tail call: the iteration's paths take the link cell past them
      subst h
      obtain rfl : fnI = fn := Option.some.inj (hfI.symm.trans hfl)
      obtain ⟨n, cd, hq, -⟩ := (oqQ_all hr I hI p.2.1 σI bufsI kidsI hIt p hp).2.1 rfl
      obtain ⟨nM, N, odd, iI, hNo, hNn, hσN, hiN, hσx, hodd, hMk, hL⟩ :=
        (hQI p.2.1 σI bufsI kidsI hIt p hp).2.1 rfl
      obtain ⟨hn1, hn11, -, hcd8, hnl, hrecs, -, hT⟩ := hq
      have hnM : nM = n := n_eq hMk.1 hMk.2.1 hMk.2.2.1 hn1 hn11 hnl
      rw [hnM] at hMk hNn hL
      have hd : p.2.2.2.pd + cd ≤ 64 := by omega
      unfold OqTail at htail
      -- the next frame's parameters
      have hnextP : ∀ {A : List Stmt} {g : ℕ}, fnI.body = A ++ oqNextT g p.2.1 → FlatC A →
          (∀ f args rets, Stmt.call f args rets ∈ A → f ≠ p.2.1) →
          (∀ x fs args rets, Stmt.dispatch x fs args rets ∈ A → fs.all (· != p.2.1) = true) →
          (∀ a, a ∈ oqGuardA g → a ∈ A) → BlockOkC (coreProgram.Rel r.img.read) r.img.read σI A →
          σ (.n oqX) = σI (.n oqX) * gen ∧ σ (.n oqN) = σI (.n oqN) ∧ σ (.n oqLinks) = σI (.n oqLinks) ∧
            σ (.n oqQueries) = σI (.n oqQueries) ∧ σ (.n oqNLast) = σI (.n oqNLast) := by
        intro A g hbl hF hnc hnd hsub hA
        have hnext := loop_next_args hpl hbl hF hnc hnd hsub hA hw hc hcf
        rw [hnext] at hpar
        have p0 := params_get (n := 10) hpar (k := oqX) (by decide) rfl
        have p1 := params_get (n := 10) hpar (k := oqN) (by decide) rfl
        have p2 := params_get (n := 10) hpar (k := oqLinks) (by decide) rfl
        have p3 := params_get (n := 10) hpar (k := oqQueries) (by decide) rfl
        have p4 := params_get (n := 10) hpar (k := oqNLast) (by decide) rfl
        exact ⟨p0, p1, p2, p3, p4⟩
      -- the counter `x·g`, below the bound
      suffices H : σ (.n oqX) = σI (.n oqX) * gen ∧ σ (.n oqN) = σI (.n oqN) ∧
          σ (.n oqQueries) = σI (.n oqQueries) ∧ σ (.n oqNLast) = σI (.n oqNLast) ∧
          LinkBefore r.img.read p.2.2.2.pd (σ (.n oqQueries)) (σ (.n oqLinks) * σ (.n oqX) ^ oqC p.2.2.2.base) n
            (odd + oqC p.2.2.2.base * iI + oqC p.2.2.2.base) by
        obtain ⟨p0, p1, p3, p4, hlk⟩ := H
        have hx : σ (.n oqX) = gen ^ (iI + 1) := by rw [p0, hσx, pow_succ]
        have hN : σ (.n oqN) = gen ^ N := by rw [p1, hσN]
        obtain ⟨j, hjN, hj⟩ := hctr hN (by omega)
        obtain rfl : j = iI + 1 := gen_pow_inj (by omega) (by omega) (hj.symm.trans hx)
        refine ⟨n, N, odd, iI + 1, hNo, hNn, hN, hjN, hx, hodd, by rw [p3, p4]; exact hMk, ?_⟩
        rw [mul_add_one, ← Nat.add_assoc]
        exact hlk
      rcases hb01 with hb0 | hb1
      · rw [hb0] at htail
        have hbl : fnI.body = oqLoop0A p.2.2.2.oq ++ oqNextT (oqEnd p.2.2.2.oq (oqA0 p.2.2.2.oq) false) p.2.1 :=
          htail
        have hF := oqLoop0A_flat p.2.2.2.oq
        have hA : BlockOkC (coreProgram.Rel r.img.read) r.img.read σI (oqLoop0A p.2.2.2.oq) := by
          have h := hbI
          rw [hbl, holdsList_append, holdsList_flatC (flatC_of_flat hF)] at h
          exact h.1
        obtain ⟨p0, p1, p2, p3, p4⟩ := hnextP hbl (flatC_of_flat hF)
          (fun f a r h ↦ by rcases hF _ h with ⟨_, h'⟩ | ⟨_, _, h', _⟩ <;> cases h')
          (fun x fs a r h ↦ by rcases hF _ h with ⟨_, h'⟩ | ⟨_, _, h', _⟩ <;> cases h')
          (fun a h ↦ by unfold oqLoop0A; exact List.mem_append_right _ h) hA
        have hc1 : oqC p.2.2.2.base = 1 := by rw [hb0]; rfl
        obtain ⟨slot, hpath⟩ := oqIter0_sound hκ (L := r.img) rfl hs hb0 hpd hpd24
          hcd8 hn1 (by omega)
          (hA.blockOk hF) hnl hrecs hT (lk := σI (.n oqLinks) * σI (.n oqX)) (k := 0) (by rw [pow_zero, mul_one])
        obtain ⟨sl, hsl, hrec, hbp⟩ := iter0_rec hκ (L := r.img) rfl hd hn1 (by omega) (hA.blockOk hF) hnl hrecs
        rw [hc1, pow_one] at hL
        have hlk := link_paths (sh := p.2.2.2) hrecs hd (D := 1) Nat.one_pos (W := fun _ ↦ oqQueryW p.2.2.2.oq r.img.read σI)
          (fun m hm ↦ by obtain rfl : m = 0 := (by omega); exact ⟨slot, hpath⟩) hL hsl hrec hbp
        refine ⟨p0, p1, p3, p4, ?_⟩
        rw [hc1, p3, p2, p0, pow_one, ← mul_assoc, ← pow_one gen]
        exact hlk
      · rw [hb1] at htail
        obtain ⟨htail, -⟩ := htail
        have hbl : fnI.body = oqLoop1A p.2.2.2.oq level0RowsFns ++
            oqNextT (oqEnd p.2.2.2.oq (oqAbt p.2.2.2.oq) false) p.2.1 := htail
        have hF := oqLoop1A_flatC p.2.2.2.oq level0RowsFns
        have hA : BlockOkC (coreProgram.Rel r.img.read) r.img.read σI (oqLoop1A p.2.2.2.oq level0RowsFns) := by
          have h := hbI
          rw [hbl, holdsList_append, holdsList_flatC hF] at h
          exact h.1
        obtain ⟨p0, p1, p2, p3, p4⟩ := hnextP hbl hF (fun f a r h ↦ absurd h ((loop1A_calls _ _).1 f a r))
          (fun x fs a r h ↦ by rw [(loop1A_calls _ _).2 x fs a r h]; exact level0Rows_ne p hp)
          (fun a h ↦ by unfold oqLoop1A; exact List.mem_append_right _ h) hA
        have hc2 : oqC p.2.2.2.base = 2 := by rw [hb1]; rfl
        obtain ⟨⟨r0, s0, -, -, h0⟩, ⟨r1, s1, -, -, h1⟩⟩ := oqIter1_sound hκ (L := r.img) rfl hb1
          (hf6 hb1) hpd hpd24 hcd8 hn1
          (by omega) hU l0All hA hnl hrecs hT (lk := σI (.n oqLinks) * σI (.n oqX) * σI (.n oqX)) (k := 0)
          (by rw [pow_zero, mul_one])
        obtain ⟨sl, hsl, hrec, hbp⟩ := iter1_rec hκ (L := r.img) rfl hd hn1 (by omega) hU l0All
          hA hnl hrecs
        rw [hc2, pow_two, ← mul_assoc] at hL
        have hlk := link_paths (sh := p.2.2.2) hrecs hd (D := 2) (by decide)
          (W := fun m ↦ (oqIterOf p.2.2.2.oq level0RowsFns r.img.read V σI).getD m default)
          (fun m hm ↦ by interval_cases m; exacts [⟨r0, s0, h0⟩, ⟨r1, s1, h1⟩]) hL hsl
          (by show LoadHolds _ _ _ (eOfNat ((oqIterOf p.2.2.2.oq level0RowsFns r.img.read V σI).getD 1 default).1)
              rw [oqIterOf_fst1 hb1]; exact hrec) hbp
        refine ⟨p0, p1, p3, p4, ?_⟩
        rw [hc2, p3, p2, p0, show σI (.n oqLinks) * (σI (.n oqX) * gen) ^ 2 =
          σI (.n oqLinks) * σI (.n oqX) * σI (.n oqX) * gen ^ 2 by ring]
        exact hlk
  · -- `opening_first`, from `opening_queries` at level 0
    subst hf3
    have htail' := htail
    unfold OqTail at htail'
    rw [hb1] at htail'
    obtain ⟨-, ff, hff, hpf, hbf⟩ := htail'
    obtain rfl : fn = ff := Option.some.inj (hfn.symm.trans hff)
    rcases gl_caller hfI hw hc (hcal3 hb1) hcf with h | ⟨h, hl⟩
    swap
    · subst h; rw [loop_eq_loopsJ hfI, hnl3 hb1] at hl; cases hl
    rw [List.mem_singleton] at h
    subst h
    obtain rfl : fnI = fm := Option.some.inj (hfI.symm.trans hfm)
    obtain ⟨n, cd, hq⟩ := (oqQ_all hr I hI p.1 σI bufsI kidsI hIt p hp).1 rfl
    have hq0 := hq
    obtain ⟨nM, N, odd, hNo, hNn, hσN, hodd, hoddG, hMk⟩ := (hQI p.1 σI bufsI kidsI hIt p hp).1 rfl
    obtain ⟨hn1, hn11, -, hcd8, hnl, hrecs, -, hT⟩ := hq
    have hnM : nM = n := n_eq hMk.1 hMk.2.1 hMk.2.2.1 hn1 hn11 hnl
    rw [hnM] at hMk
    obtain ⟨-, -, -, hcard, hUq⟩ := hMk
    have hsites := Res.calls_sites (by rw [hbm]; exact oq_main_sites p hp) hw c hc
    simp only [hcf, bne_self_eq_false, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hsites
    rw [hpf, hsites.2] at hpar
    have p3 := params_get (n := 8) hpar (k := oqFQueries) (by decide) rfl
    have p4 := params_get (n := 8) hpar (k := oqFLinks) (by decide) rfl
    have p5 := params_get (n := 8) hpar (k := oqFTabs) (by decide) rfl
    have p6 := params_get (n := 8) hpar (k := oqFNLast) (by decide) rfl
    refine ⟨n, hn1, hn11, by rw [p6]; exact hnl, by rw [p3]; exact hUq, fun s hs hs13 j hj hmj ↦ ?_⟩
    rw [p3] at hs13 hmj ⊢
    -- the odd branch: `odd = 1`, `opening_first` called, the loop on `links·g`
    have h17 := first_called (s := p.2.2.2.oq) hb1 (oq_first_ne_loop p hp) (by rw [← hbm]; exact hw) hc hcf
    have hbK' := hbI
    rw [hbm, oqMainT, holdsList_append] at hbK'
    have hb' : p.2.2.2.oq.base = 1 := hb1
    simp only [oqMainA, hb', ↓reduceIte, oqMK, oqMCallArgs, oqMLoopLinks, Stmt.HoldsList, Stmt.Holds,
      List.map_cons, List.map_nil] at hbK'
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hnz⟩ := hbK'
    obtain ⟨h18, hass, -, h19, h20, h21, h22, -, hcall, -⟩ := hnz h17
    have h18' : σI (.n 18) = word 2 0 := h18
    have hass' : σI (.n oqMOdd) + σI (.n 18) = 0 := hass
    have h19' : σI (.n 19) = σI (.n 14) * σI (.n oqMOdd) := h19
    have h20' : σI (.n 20) = word 1 0 := h20
    have h21' : σI (.n 21) = σI (.n 20) + σI (.n oqMN) := h21
    have h22' : σI (.n 22) = word 1 0 := h22
    rw [h18', word_gen] at hass'
    have hMg : σI (.n oqMOdd) = gen := e_add_eq_zero_iff.mp hass'
    have hodd1 : odd ≤ 1 := by rw [← hb1]; exact hodd
    have hc2 : oqC p.2.2.2.base = 2 := by rw [hb1]; rfl
    rw [hc2] at hcard
    have hd : p.2.2.2.pd + cd ≤ 64 := by omega
    -- its own path, at its links' first cell, at its frame
    obtain ⟨argsJ, retsJ, hvJ⟩ := hr.instValid hJS hJt
    obtain ⟨hpJ, hbKJ⟩ := Res.holds_of_valid Res.fs_pos hvJ hff
    have hbJ : Stmt.HoldsList (coreProgram.Rel r.img.read) r.img.read σ fn.body False (· = retsJ) :=
      holdsList_mono (fun _ _ _ h ↦ Res.KidRel.rel h) fn.body id (fun _ h ↦ h) hbKJ
    obtain ⟨V', hU', hV'⟩ := Whir.frameMap_at hff hpJ hbJ
    have hcJ : coreProgram.Rel r.img.read p.2.2.1 argsJ retsJ := (rel_iff_sem hff _ _).mpr ⟨σ, hpJ, hbJ⟩
    have hretJ : retsJ = [] := by
      have h := hbJ
      rw [hbf, oqFirstT_eq, holdsList_append, holdsList_flatC (oqFirstA_flatC _ _)] at h
      have h2 := h.2
      simp [Stmt.HoldsList, Stmt.Holds] at h2
      exact h2
    have hargsJ : argsJ = [σ (.n 0), σ (.n 1), σ (.n 2), σ (.n 3), σ (.n 4), σ (.n 5), σ (.n 6), σ (.n 7)] := by
      rw [← hpJ, hpf]; rfl
    subst hretJ hargsJ
    obtain ⟨slJ, hpathJ⟩ := oqFirst_sound hκ (L := r.img) rfl hb1 (hf6 hb1) hpd
      hpd24 hcd8 hn1 (by omega) hU' l0All
      hff hpf hbf hcJ (by rw [p6]; exact hnl) (by rw [p3]; exact hrecs) (by rw [p5]; exact hT)
    rw [hV'] at hpathJ
    obtain ⟨hoJ, -, pJ, -, hpJ1, hrunJ, -, -⟩ := hpathJ
    have hwJ : (oqFirstW p.2.2.2.oq level0RowFns r.img.read V' σ).1 = recPos r.img.read (σ (.n 13)) := rfl
    have hposs : posOf r.img.read (σI (.n oqMQueries)) s = recPos r.img.read (σ (.n 13)) := by
      unfold CoreMode.posOf; rw [hs13]
    have hslJ : posOf r.img.read (σI (.n oqMQueries)) slJ = recPos r.img.read (σ (.n 13)) := by
      rw [← hwJ]
      exact recPos_of_load (lt_of_lt_of_le hoJ.2.1 (Nat.pow_le_pow_right (by norm_num) hd))
        ((loadHolds_mul_gen_pow _ _ _ _ _).mpr (by rw [Nat.add_zero, ← p3]; exact hoJ.2.2.1))
    have hmJ : Mk r.img.read (σI (.n oqMQueries)) slJ := by rw [← p3]; exact hoJ.2.2.2.1
    rw [hposs]
    by_contra hlt
    rw [not_le] at hlt
    -- two marked at or below its position
    have c1 := cnt_succ hoJ.1 hmJ (a := posOf r.img.read (σI (.n oqMQueries)) j) (by rw [hslJ]; exact hlt)
    have c0 := one_le_cnt hj hmj
    rw [hslJ] at c1
    have hle := Finset.card_filter_le (marked r.img.read (σI (.n oqMQueries)) n)
      fun j' ↦ posOf r.img.read (σI (.n oqMQueries)) j' ≤ recPos r.img.read (σ (.n 13))
    rcases Nat.eq_zero_or_pos N with rfl | hN0
    · omega
    -- the loop's `2N` paths above it
    have hcallL := hcall (by
      rw [h21', h20', word_one, hσN]
      intro h0
      have := (gen_pow_eq_one_iff hNo).mp (e_add_eq_zero_iff.mp h0).symm
      omega)
    rw [h22', word_one, hσN] at hcallL
    obtain ⟨sl, hsl, hinc, -, -, hlow⟩ := oq_sub hκ r.img rfl hp hU (i := 0) hN0 hNo
      (by rw [pow_zero]; exact hcallL) hq0
    have hrunL : recPos r.img.read (σ (.n 13)) < posOf r.img.read (σI (.n oqMQueries)) (sl 0) := by
      refine hlow pJ ?_ _ hoJ.2.1 hrunJ
      rw [pow_zero, one_pow, mul_one, h19', hMg, ← pow_one gen, loadHolds_mul_gen_pow, Nat.add_zero, ← p4]
      exact hpJ1
    rw [hc2, Nat.sub_zero] at hsl hinc
    have hch := chain_count (D := 2 * N) (k := ((marked r.img.read (σI (.n oqMQueries)) n).filter
        fun j' ↦ posOf r.img.read (σI (.n oqMQueries)) j' ≤ recPos r.img.read (σ (.n 13))).card)
      (W := fun m ↦ (posOf r.img.read (σI (.n oqMQueries)) (sl m), [], []))
      (fun m hm ↦ ⟨(hsl m hm).1, (hsl m hm).2, rfl⟩) (fun m m' h h' ↦ hinc m m' h h')
      (fun _ ↦ cnt_succ (hsl 0 (by omega)).1 (hsl 0 (by omega)).2 hrunL) (2 * N - 1) (by omega)
    have hle' := Finset.card_filter_le (marked r.img.read (σI (.n oqMQueries)) n)
      fun j' ↦ posOf r.img.read (σI (.n oqMQueries)) j' ≤ posOf r.img.read (σI (.n oqMQueries)) (sl (2 * N - 1))
    simp only at hch
    omega

/-- **The level's marks at every honest instance of an opening function.** -/
theorem oqM_all (hr : r.Ok) :
    ∀ J ∈ honestInsts coreProgram B2C.fs B2C.H r.hdr r.T, OqM r J := by
  refine insts_all hr (oqM_step hr) fun J hroot f σ bufs kids hJt p hp ↦ ?_
  have hm := hroot _ _ _ _ hJt
  obtain ⟨h1, h2, h3⟩ := oq_ne_main p hp
  refine ⟨fun hf ↦ absurd (hf ▸ hm) h1, fun hf ↦ absurd (hf ▸ hm) h2, fun hf hb ↦ absurd (hf ▸ hm) (h3 hb)⟩

end

end LeanVM.Guest.EndExec
