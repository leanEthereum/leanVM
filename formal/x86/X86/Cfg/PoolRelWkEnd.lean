module

public import X86.Cfg.PoolRelEndKit

/-!
# A worker's task end: the relation after it

`RelP.wEnd`: after a worker's task over `s..e` ends (`TileEndR`: the task's private bytes of data memory take the
result's values, its new bytes become data memory and the worker's), the relation holds with the range done (its run
recorded), the worker at the drain's load of `counter` (55) and no longer busy.
-/

namespace X86.Conc.Rel

open Std X86.End X86.Conc.Pool X86.Conc.SitesW

@[expose] public section

/-- The protocol state after worker `k`'s task over `s..e`. -/
abbrev wEndPS (ps : PS) (k : Nat) (w : Wk) (s e : Nat) : PS :=
  { ps with
    done := ps.done ++ [(s, e)]
    ws := ps.ws.set k ⟨.observe, w.cur⟩ }

/-- The extra state after worker `k`'s task over `s..e`, its run `m1` to `m1'`. -/
abbrev wEndAux (a : Aux) (k : Nat) (s e : Nat) (m1 m1' : MachineData) : Aux :=
  { a with
    qw := fun k' ↦ if k' = k then 55 else a.qw k'
    runs := fun r ↦ if r = (s, e) then (m1, m1') else a.runs r }

variable [Host]

/-- A pending run's busy flag changed elsewhere. -/
theorem runOk_busy {e : Env} {σ : CState} {g : Ghost} {busy busy' : Nat → Bool} {f f' : Nat → Option Run} {k : Nat}
    {t : Thread} {goal : MachineState → Prop} {W : BitVec 64 → Prop} {fr : MachineState → Prop}
    (hb : busy' k = busy k) (hf : f' k = f k) (h : RunOk e σ g busy f k t goal W fr) :
    RunOk e σ g busy' f' k t goal W fr :=
  ⟨fun hb' ↦ by rw [hf]; exact h.1 (hb ▸ hb'), fun hb' ↦ by rw [hf]; exact h.2 (hb ▸ hb')⟩

/-- **The relation after a worker's task end.** -/
theorem RelP.wEnd {c : Ctx} (hc : CtxOk c) {x : DState} {ps : PS} {a : Aux} {f : Nat → Option Run}
    (hinv : Inv c.F.n c.T ps) (h : RelP c x ps a f) {k : Nat} {d : WkD} {w : Wk} {s e : Nat}
    (hd : a.ws[k]? = some d) (hw : ps.ws[k]? = some w) (hph : w.ph = .task s e) {t : Thread}
    (ht : x.1.1.threads d.tid = some t)
    (hpr : ∀ p, privOf c.F c.m0 t.cpu p ↔
      c.F.out s e c.m0 p ∨ InRange (stackWin c.F.stack t.cpu) (c.F.stack + 8) p)
    (hwin : ∀ p, InRange (stackWin c.F.stack t.cpu) (c.F.stack + 8) p → wRegion c.toEnv d p)
    {m1 m1' : MachineData} (hview : TaskView c.F s e c.m0 m1)
    (hpost : c.F.post s e m1 m1') (hdomm : ∀ p, (m1.dmem.get? p).isSome → (m1'.dmem.get? p).isSome)
    (hdom2 : ∀ p, (m1'.dmem.get? p).isSome → (m1.dmem.get? p).isSome ∨ x.1.1.mem.get? p = Option.none)
    {σ' : CState} {g' : Ghost} {t' : Thread} (hthr : σ'.threads = setThread x.1.1.threads d.tid t')
    (hspur : t'.spur = t.spur) (hlive : ∀ q, σ'.live q ≠ x.1.1.live q → x.1.1.mem.get? q = Option.none)
    (hmem1 : ∀ p, (privOf c.F c.m0 t.cpu p ∧ (m1.dmem.get? p).isSome) ∨
      (m1.dmem.get? p = Option.none ∧ (m1'.dmem.get? p).isSome) → σ'.mem.get? p = m1'.dmem.get? p)
    (hmem2 : ∀ p, ¬ ((privOf c.F c.m0 t.cpu p ∧ (m1.dmem.get? p).isSome) ∨
      (m1.dmem.get? p = Option.none ∧ (m1'.dmem.get? p).isSome)) → σ'.mem.get? p = x.1.1.mem.get? p)
    (hdirty : g'.dirty = x.1.2.dirty)
    (hown : ∀ p, g'.own p ≠ x.1.2.own p → m1.dmem.get? p = Option.none ∧ (m1'.dmem.get? p).isSome ∧
      x.1.1.mem.get? p = Option.none ∧ g'.own p = .thread d.tid)
    (hst' : t'.status = .run) (hfr : wFr c.toEnv d (locOf σ' g' d.tid t'))
    (hgoal : wGoal c d (seenOf a.pub w) .observe 55 (locOf σ' g' d.tid t')) :
    RelP c ((σ', g'), setB x.2 d.tid false) (wEndPS ps k w s e) (wEndAux a k s e m1 m1')
      (upd f d.tid (some ⟨locOf σ' g' d.tid t', wGoal c d (seenOf a.pub w) .observe 55, wW c.toEnv d,
        wFr c.toEnv d⟩)) := by
  have hdm : d ∈ a.ws := List.mem_of_getElem? hd
  have hne0 : d.tid ≠ c.i0 := h.wk_ne hdm
  have hwok := hinv.wok w (List.mem_of_getElem? hw)
  obtain ⟨hpo, hcur⟩ := WOk.of_work hwok (by rw [hph]; rfl)
  have hpend : (s, e) ∈ Pool.pend ps := by
    unfold Pool.pend
    exact List.mem_append_right _ (List.mem_filterMap.mpr ⟨w, List.mem_of_getElem? hw, by rw [hph]; rfl⟩)
  have hse := (hinv.cover hpo).1 (s, e) (List.mem_append_right _ hpend)
  have hen : e ≤ c.F.n := Nat.le_trans hse.2 (Nat.min_le_right _ _)
  have hheld : (s, e) ∈ a.hold d.tid := h.hold.task k d w s e hd hw hph
  have hnd : (s, e) ∉ ps.done := pend_not_done hinv hpo hpend
  have hownM : ∀ p k', x.1.2.own p = .thread k' → (x.1.1.mem.get? p).isSome := fun p k' ho ↦ by
    cases hm : x.1.1.mem.get? p with
    | some _ => rfl
    | none => have := h.ghost.free p hm; rw [ho] at this; cases this
  have hmapO : ∀ p, x.1.2.own p ≠ .free → (x.1.1.mem.get? p).isSome := fun p ho ↦ by
    cases hm : x.1.1.mem.get? p with
    | some _ => rfl
    | none => exact absurd (h.ghost.free p hm) ho
  have hprivOwn : ∀ p, privOf c.F c.m0 t.cpu p → (x.1.1.mem.get? p).isSome →
      x.1.2.own p = .thread d.tid := by
    intro p hp hm
    rcases (hpr p).mp hp with ho | hw'
    · exact h.ghost.held _ (s, e) p hheld ho hm
    · exact h.ghost.wk d hdm p (hwin p hw')
  have hfrx : ∀ p, m1.dmem.get? p = Option.none → (m1'.dmem.get? p).isSome → x.1.1.mem.get? p = Option.none :=
    fun p h1 h2 ↦ by
      rcases hdom2 p h2 with h3 | h3
      · rw [h1] at h3; cases h3
      · exact h3
  have hkeepx : ∀ p, (x.1.1.mem.get? p).isSome → ¬ privOf c.F c.m0 t.cpu p →
      σ'.mem.get? p = x.1.1.mem.get? p := by
    intro p hm hp
    refine hmem2 p fun hc ↦ ?_
    rcases hc with ⟨h1, -⟩ | ⟨h1, h2⟩
    · exact hp h1
    · rw [hfrx p h1 h2] at hm; cases hm
  have hkeepo : ∀ p, (x.1.1.mem.get? p).isSome → x.1.2.own p ≠ .thread d.tid →
      σ'.mem.get? p = x.1.1.mem.get? p := fun p hm ho ↦ hkeepx p hm fun hp ↦ ho (hprivOwn p hp hm)
  have hgm : ∀ p, (x.1.1.mem.get? p).isSome → g'.own p = x.1.2.own p := fun p hm ↦
    Classical.byContradiction fun hne ↦ by have := (hown p hne).2.2.1; rw [this] at hm; cases hm
  have hmapx : ∀ p, (x.1.1.mem.get? p).isSome → (σ'.mem.get? p).isSome := by
    intro p hm
    by_cases hc : (privOf c.F c.m0 t.cpu p ∧ (m1.dmem.get? p).isSome) ∨
        (m1.dmem.get? p = Option.none ∧ (m1'.dmem.get? p).isSome)
    · rcases hc with ⟨hp, h1⟩ | ⟨h1, h2⟩
      · rw [hmem1 p (.inl ⟨hp, h1⟩)]; exact hdomm p h1
      · rw [hfrx p h1 h2] at hm; cases hm
    · rw [hmem2 p hc]; exact hm
  have hgeq : ∀ k' p, k' ≠ d.tid → (g'.own p = .thread k' ↔ x.1.2.own p = .thread k') := by
    intro k' p hk
    by_cases he : g'.own p = x.1.2.own p
    · rw [he]
    · obtain ⟨-, -, hx, ho⟩ := hown p he
      have hf := h.ghost.free p hx
      rw [ho, hf]
      exact ⟨fun e ↦ by cases e; exact absurd rfl hk, fun e ↦ by cases e⟩
  have hgetk : ∀ k', k' ≠ d.tid → ∀ p, x.1.2.own p = .thread k' → σ'.mem[p]? = x.1.1.mem[p]? := by
    intro k' hk p ho
    rw [← ExtHashMap.get?_eq_getElem?, ← ExtHashMap.get?_eq_getElem?]
    exact hkeepo p (hownM p k' ho) (by rw [ho]; exact fun e ↦ hk (Owner.thread.inj e))
  have hpoolE : ∀ p, poolB p → σ'.mem[p]? = x.1.1.mem[p]? := fun p hb ↦ by
    rw [← ExtHashMap.get?_eq_getElem?, ← ExtHashMap.get?_eq_getElem?]
    refine hkeepo p (h.mapped p (hc.poolApart p hb).2) ?_
    rw [h.ghost.pool p hb]; exact fun e ↦ by cases e
  have hnumE : ∀ p, InRange numThreadsAddr 8 p → σ'.mem[p]? = x.1.1.mem[p]? := fun p hn ↦ by
    rw [← ExtHashMap.get?_eq_getElem?, ← ExtHashMap.get?_eq_getElem?]
    refine hkeepo p (hmapO p (by rw [h.ghost.num p hn]; exact fun e ↦ by cases e)) ?_
    rw [h.ghost.num p hn]; exact fun e ↦ by cases e
  have hthrj : σ'.threads d.tid = some t' := by rw [hthr]; simp [setThread]
  have hthr' : ∀ k', k' ≠ d.tid → σ'.threads k' = x.1.1.threads k' := fun k' hk ↦ by
    rw [hthr]; simp [setThread, hk]
  have hwset : ∀ k' (w' : Wk), k' ≠ k → ((wEndPS ps k w s e).ws[k']? = some w' ↔ ps.ws[k']? = some w') :=
    fun k' w' hk ↦ by show (ps.ws.set k _)[k']? = _ ↔ _; rw [getElem?_set_ne' hk]
  have hwk : (wEndPS ps k w s e).ws[k]? = some ⟨.observe, w.cur⟩ := by
    show (ps.ws.set k _)[k]? = _
    exact List.getElem?_set_self (List.getElem?_eq_some_iff.mp hw).1
  have hpendE : ∀ r, r ∈ Pool.pend ps → r ≠ (s, e) → r ∈ Pool.pend (wEndPS ps k w s e) := fun r hr hne ↦
    pend_task_set (w' := ⟨.observe, w.cur⟩) hw (by rw [hph]; rfl) hr hne
  have hcl : claimers (wEndPS ps k w s e) = claimers ps := by
    unfold claimers
    show _ + (ps.ws.set k _).countP _ = _
    rw [countP_set hw (p := fun w ↦ wClaim w.ph) (by simp [hph, wClaim])]
  have hrunsE : ∀ r, r ≠ (s, e) → (wEndAux a k s e m1 m1').runs r = a.runs r := fun r hr ↦ by
    show (if r = (s, e) then _ else _) = _; simp [hr]
  have hrunsN : (wEndAux a k s e m1 m1').runs (s, e) = (m1, m1') := by show (if _ = _ then _ else _) = _; simp
  refine
    { words := ?_, len := by simp [h.len], nodup := h.nodup, disp := ?_, wk := ?_, none := ?_
      budget := ?_, busyD := ?_, busyW := ?_, ghost := ?_, hold := ?_, join := ?_, claimB := ?_, ctrLt := h.ctrLt
      ctr := ?_, mapped := fun p hm ↦ hmapx p (h.mapped p hm), frame := ?_, apartW := ?_, newW := h.newW
      wOut := h.wOut, outKeep := ?_, wStk := h.wStk }
  · have hW := words_wk (a' := wEndAux a k s e m1 m1') (words_congr h.words hpoolE hnumE) hw
      (w' := ⟨.observe, w.cur⟩) (by rw [hph]; rfl) (by simp [Wk.owes, hph, WPh.work]) rfl rfl
    exact ⟨hW.lock, hW.pub, hW.sleeping, hW.started, hW.panic, hW.counter, hW.running, hW.fn, hW.data, hW.n, hW.thr,
      hW.num, hW.unpub⟩
  · obtain ⟨t0, ht0, hs0, hr0⟩ := h.disp
    refine ⟨t0, (hthr' _ (Ne.symm hne0)).trans ht0, hs0, ?_⟩
    refine runOk_busy (by simp [setB, Ne.symm hne0]) rfl
      (runOk_other (Ne.symm hne0) (hgetk _ (Ne.symm hne0)) (fun p ↦ hgeq _ p (Ne.symm hne0)) hr0)
  · intro k' d' w'' hd' hw''
    by_cases hdj : d'.tid = d.tid
    · have hk := h.idx_unique hd hd' hdj
      subst hk
      rw [hd] at hd'
      cases hd'
      rw [hwk] at hw''
      cases hw''
      refine ⟨t', hthrj, by rw [hst']; rfl, runOk_self (by simp [setB]) rfl ?_ rfl rfl hfr (.done _ hgoal)⟩
      show _ = wGoal c d (seenOf a.pub _) WPh.observe (if k' = k' then 55 else a.qw k')
      simp [seenOf]
    · have hk : k' ≠ k := fun e ↦ by subst e; rw [hd] at hd'; cases hd'; exact hdj rfl
      have hw0 := (hwset k' w'' hk).mp hw''
      obtain ⟨t0, ht0, hs0, hr0⟩ := h.wk k' d' w'' hd' hw0
      refine ⟨t0, (hthr' _ hdj).trans ht0, hs0, ?_⟩
      have hq : (wEndAux a k s e m1 m1').qw k' = a.qw k' := by show (if _ = _ then _ else _) = _; simp [hk]
      rw [hq]
      exact runOk_busy (by simp [setB, hdj]) rfl
        (runOk_other hdj (hgetk _ hdj) (fun p ↦ hgeq _ p hdj) hr0)
  · intro j h0 hdn
    obtain ⟨h1, h2, h3⟩ := h.none j h0 hdn
    have hj : j ≠ d.tid := fun e ↦ hdn d hdm e.symm
    exact ⟨(hthr' j hj).trans h1, by simp [upd, hj, h2], by simp [setB, hj, h3]⟩
  · rw [h.budget]
    unfold spurSum
    congr 1
    refine List.map_congr_left fun k' _ ↦ ?_
    by_cases hk : k' = d.tid
    · subst hk; rw [hthrj, ht]; simp [hspur]
    · rw [hthr' k' hk]
  · intro hb
    exact h.busyD (by simpa [setB, Ne.symm hne0] using hb)
  · intro k' d' w'' hd' hw'' hb
    by_cases hdj : d'.tid = d.tid
    · simp [setB, hdj] at hb
    · have hk : k' ≠ k := fun e ↦ by subst e; rw [hd] at hd'; cases hd'; exact hdj rfl
      exact h.busyW k' d' w'' hd' ((hwset k' w'' hk).mp hw'') (by simpa [setB, hdj] using hb)
  · have hg := h.ghost
    refine
      { pool := fun p hb ↦ by rw [hgm p (h.mapped p (hc.poolApart p hb).2)]; exact hg.pool p hb
        num := fun p hn ↦ by
          rw [hgm p (hmapO p (by rw [hg.num p hn]; exact fun e ↦ by cases e))]; exact hg.num p hn
        ro := fun p hp hm ↦ by rw [hgm p (h.mapped p hm)]; exact hg.ro p hp hm
        out := fun p ho _ ↦ by
          have hm := h.mapped p (hc.outMapped p ho)
          rw [hgm p hm]; exact hg.out p ho hm
        held := fun j r p hr ho _ ↦ by
          have h1 := (hinv.cover hpo).1 r (h.hold.sub j r hr)
          have hm := h.mapped p (hc.outMapped p (hc.sub _ _ p h1.1 (Nat.le_trans h1.2 (Nat.min_le_right _ _)) ho))
          rw [hgm p hm]; exact hg.held j r p hr ho hm
        wk := fun d' hd' p hp ↦ by
          have := hg.wk d' hd' p hp
          rw [hgm p (hownM p _ this)]; exact this
        disp := fun p hp ↦ by
          have := hg.disp p hp
          rw [hgm p (hownM p _ this)]; exact this
        free := fun p hn ↦ ?_
        dirty := fun j hj ↦ by rw [hdirty] at hj; exact hg.dirty j hj }
    have hx : x.1.1.mem.get? p = Option.none := by
      cases hx : x.1.1.mem.get? p with
      | none => rfl
      | some v => have := hmapx p (by rw [hx]; rfl); rw [hn] at this; cases this
    by_cases he : g'.own p = x.1.2.own p
    · rw [he]; exact hg.free p hx
    · obtain ⟨h1, h2, -, -⟩ := hown p he
      have := hmem1 p (.inr ⟨h1, h2⟩)
      rw [hn] at this
      rw [← this] at h2
      cases h2
  · have hh := h.hold
    refine
      { sub := fun j r hr ↦ ?_
        pre := fun hp ↦ hh.pre hp
        wk := fun k' d' w'' hd' hw'' hne ↦ ?_
        task := fun k' d' w'' s' e' hd' hw'' hph' ↦ ?_
        dtask := hh.dtask
        other := hh.other }
    · rcases List.mem_append.mp (hh.sub j r hr) with h1 | h1
      · exact List.mem_append_left _ (List.mem_append_left _ h1)
      · by_cases hre : r = (s, e)
        · subst hre; exact List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _))
        · exact List.mem_append_right _ (hpendE r h1 hre)
    · by_cases hk : k' = k
      · subst hk; rw [hwk] at hw''; cases hw''; rfl
      · exact hh.wk k' d' w'' hd' ((hwset k' w'' hk).mp hw'') hne
    · by_cases hk : k' = k
      · subst hk; rw [hwk] at hw''; cases hw''; cases hph'
      · exact hh.task k' d' w'' s' e' hd' ((hwset k' w'' hk).mp hw'') hph'
  · have hj := h.join
    have hfrNew : ∀ p, m1.dmem.get? p = Option.none → (m1'.dmem.get? p).isSome → c.m0.dmem.get? p = Option.none :=
      fun p h1 h2 ↦ by
        cases h0 : c.m0.dmem.get? p with
        | none => rfl
        | some v => have := h.mapped p (by rw [h0]; rfl); rw [hfrx p h1 h2] at this; cases this
    have hfrOld : ∀ r ∈ ps.done, ∀ p, (a.runs r).1.dmem.get? p = Option.none → ((a.runs r).2.dmem.get? p).isSome →
        (x.1.1.mem.get? p).isSome := fun r hr p h1 h2 ↦ by
      rw [(hj.run r hr).2.2 p (.inr ⟨h1, h2⟩)]; exact h2
    refine ⟨fun r hr ↦ ?_, fun r hr p h1 h2 ↦ ?_, fun r hr r' hr' hne p h1 h2 ↦ ?_, fun p hp ↦ ?_,
      fun q hq ↦ ?_⟩
    · rcases List.mem_append.mp hr with hr | hr
      · have hne : r ≠ (s, e) := fun e' ↦ hnd (e' ▸ hr)
        rw [hrunsE r hne]
        obtain ⟨h1, h2, h3⟩ := hj.run r hr
        refine ⟨h1, h2, fun p hp ↦ ?_⟩
        rw [← h3 p hp]
        have hm : (x.1.1.mem.get? p).isSome := by
          rcases hp with hp | ⟨hn, hs'⟩
          · obtain ⟨hlt, hle⟩ := done_lt hinv hr
            exact h.mapped p (hc.outMapped p (hc.sub _ _ p hlt hle hp))
          · exact hfrOld r hr p hn hs'
        refine hkeepx p hm fun hpp ↦ ?_
        rcases (hpr p).mp hpp with ho | hwn
        · rcases hp with hp | ⟨hn, hs'⟩
          · obtain ⟨hlt, hle⟩ := done_lt hinv hr
            rcases tiling_apart (hinv.cover hpo) hr hpend with hh | hh
            · exact hc.disj r.1 r.2 s e p hlt hh hse.1 hen hp ho
            · exact hc.disj s e r.1 r.2 p hse.1 hh hlt hle ho hp
          · have h0 := hj.fresh r hr p hn hs'
            have := hc.outMapped p (hc.sub _ _ p hse.1 hen ho)
            rw [h0] at this; cases this
        · exact h.apartW p (.inr ⟨d, hdm, hwin p hwn⟩) r hr hp
      · rw [List.mem_singleton.mp hr, hrunsN]
        refine ⟨hview, hpost, fun p hp ↦ hmem1 p ?_⟩
        rcases hp with ho | hf
        · left
          refine ⟨(hpr p).mpr (.inl ho), ?_⟩
          rw [hview.shared p (.inr ho)]
          exact hc.outMapped p (hc.sub _ _ p hse.1 hen ho)
        · exact .inr hf
    · rcases List.mem_append.mp hr with hr | hr
      · have hne : r ≠ (s, e) := fun e' ↦ hnd (e' ▸ hr)
        rw [hrunsE r hne] at h1 h2
        exact hj.fresh r hr p h1 h2
      · rw [List.mem_singleton.mp hr, hrunsN] at h1 h2
        exact hfrNew p h1 h2
    · rintro ⟨h1', h2'⟩
      rcases List.mem_append.mp hr with hr | hr <;> rcases List.mem_append.mp hr' with hr' | hr'
      · have hne1 : r ≠ (s, e) := fun e' ↦ hnd (e' ▸ hr)
        have hne2 : r' ≠ (s, e) := fun e' ↦ hnd (e' ▸ hr')
        rw [hrunsE r hne1] at h1 h2
        rw [hrunsE r' hne2] at h1' h2'
        exact hj.apart r hr r' hr' hne p h1 h2 ⟨h1', h2'⟩
      · have hne1 : r ≠ (s, e) := fun e' ↦ hnd (e' ▸ hr)
        rw [hrunsE r hne1] at h1 h2
        rw [List.mem_singleton.mp hr', hrunsN] at h1' h2'
        have := hfrOld r hr p h1 h2
        rw [hfrx p h1' h2'] at this; cases this
      · have hne2 : r' ≠ (s, e) := fun e' ↦ hnd (e' ▸ hr')
        rw [hrunsE r' hne2] at h1' h2'
        rw [List.mem_singleton.mp hr, hrunsN] at h1 h2
        have := hfrOld r' hr' p h1' h2'
        rw [hfrx p h1 h2] at this; cases this
      · exact hne ((List.mem_singleton.mp hr).trans (List.mem_singleton.mp hr').symm)
    · rw [← hj.ro p hp]
      refine hkeepx p (h.mapped p (hc.roMapped p hp)) fun hpp ↦ ?_
      rcases (hpr p).mp hpp with ho | hwn
      · exact hc.nro s e p hse.1 hen ho hp
      · exact (h.wOut p (.inr ⟨d, hdm, hwin p hwn⟩)).1 hp
    · by_cases he : σ'.live q = x.1.1.live q
      · exact hj.live q (by rw [← he]; exact hq)
      · have hx := hlive q he
        cases h0 : c.m0.dmem.get? q with
        | none => rfl
        | some v => have := h.mapped q (by rw [h0]; rfl); rw [hx] at this; cases this
  · intro b hb
    rcases hb with hb | ⟨w0, hw0, hph0⟩
    · exact h.claimB b (.inl hb)
    · rcases List.mem_or_eq_of_mem_set hw0 with hw0 | rfl
      · exact h.claimB b (.inr ⟨w0, hw0, hph0⟩)
      · cases hph0
  · intro hp
    rw [hcl]
    exact h.ctr hp
  · intro p hm ho hw' hu
    rw [← h.frame p hm ho hw' hu]
    refine hkeepx p (h.mapped p hm) fun hpp ↦ ?_
    rcases (hpr p).mp hpp with h1 | h1
    · exact ho (hc.sub _ _ p hse.1 hen h1)
    · exact hu (.inr (.inr (.inr ⟨d, hdm, hwin p h1⟩)))
  · intro p hp r hr
    rcases List.mem_append.mp hr with hr | hr
    · rw [hrunsE r (fun e' ↦ hnd (e' ▸ hr))]
      exact h.apartW p hp r hr
    · rw [List.mem_singleton.mp hr, hrunsN]
      rintro (ho | ⟨h1, h2⟩)
      · exact (h.wOut p hp).2 (hc.sub _ _ p hse.1 hen ho)
      · have hx := hfrx p h1 h2
        have hm : (x.1.1.mem.get? p).isSome := by
          rcases hp with (hp | hp) | ⟨d', hd', hp⟩
          · exact hownM p _ (h.ghost.disp p (.inl (hp.mono (Nat.le_add_right _ _))))
          · exact hownM p _ (h.ghost.disp p (.inr (.inl hp)))
          · exact hownM p _ (h.ghost.wk d' hd' p hp)
        rw [hx] at hm; cases hm
  · intro p ho hnd'
    have hnse : ¬ c.F.out s e c.m0 p := fun h' ↦
      hnd' (s, e) (List.mem_append_right _ (List.mem_singleton_self _)) h'
    rw [← h.outKeep p ho (fun r hr ↦ hnd' r (List.mem_append_left _ hr))]
    refine hkeepx p (h.mapped p (hc.outMapped p ho)) fun hpp ↦ ?_
    rcases (hpr p).mp hpp with h1 | h1
    · exact hnse h1
    · exact (h.wOut p (.inr ⟨d, hdm, hwin p h1⟩)).2 ho

end

end X86.Conc.Rel
