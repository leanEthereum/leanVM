module

public import X86.Cfg.PoolRelTEnd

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
    (herr : ∀ fs p, c.errno fs p → InRange (fs - BitVec.ofNat 64 c.img.length) c.img.length p)
    (hIT : ∀ fs p, c.errno fs p → p ≠ inTaskOf fs) (hfsd : t.cpu.regs.fsBase.toBitVec = d.fs)
    {m1 m1' : MachineData} (hview : TaskView c.F s e c.m0 m1)
    (hpost : c.F.post s e m1 m1') (hdomm : ∀ p, (m1.dmem.get? p).isSome → (m1'.dmem.get? p).isSome)
    (hdom2 : ∀ p, (m1'.dmem.get? p).isSome → (m1.dmem.get? p).isSome ∨ x.1.1.mem.get? p = Option.none)
    {σ' : CState} {g' : Ghost} {t' : Thread} (hthr : σ'.threads = setThread x.1.1.threads d.tid t')
    (hspur : t'.spur = t.spur) (hlive : ∀ q, σ'.live q ≠ x.1.1.live q → x.1.1.mem.get? q = Option.none)
    (hmem1 : ∀ p, (privOf c.F c.m0 t.cpu p ∧ (m1.dmem.get? p).isSome) ∨
      (m1.dmem.get? p = Option.none ∧ (m1'.dmem.get? p).isSome) → σ'.mem.get? p = m1'.dmem.get? p)
    (hmem2 : ∀ p, ¬ ((privOf c.F c.m0 t.cpu p ∧ (m1.dmem.get? p).isSome) ∨
      (m1.dmem.get? p = Option.none ∧ (m1'.dmem.get? p).isSome)) → ¬ c.errno t.cpu.regs.fsBase.toBitVec p →
      σ'.mem.get? p = x.1.1.mem.get? p)
    (hmemE : ∀ p, c.errno t.cpu.regs.fsBase.toBitVec p → ((σ'.mem.get? p).isSome ↔ (x.1.1.mem.get? p).isSome))
    (hdirty : g'.dirty = x.1.2.dirty)
    (hown : ∀ p, g'.own p ≠ x.1.2.own p → m1.dmem.get? p = Option.none ∧ (m1'.dmem.get? p).isSome ∧
      x.1.1.mem.get? p = Option.none ∧ g'.own p = .thread d.tid)
    (hvm : ∀ p, privOf c.F c.m0 t.cpu p → (m1.dmem.get? p).isSome → m1.dmem.get? p = x.1.1.mem.get? p)
    (hnew : ∀ p, m1.dmem.get? p = Option.none → (m1'.dmem.get? p).isSome → g'.own p = .thread d.tid)
    (hst' : t'.status = .run) (hfr : wFr c.toEnv d (locOf σ' g' d.tid t'))
    (hgoal : wGoal c d (seenOf a.pub w) .observe 55 (locOf σ' g' d.tid t')) :
    RelP c ((σ', g'), setB x.2 d.tid false) (wEndPS ps k w s e) (wEndAux a k s e m1 m1')
      (upd f d.tid (some ⟨locOf σ' g' d.tid t', wGoal c d (seenOf a.pub w) .observe 55, wW c.toEnv d,
        wFr c.toEnv d⟩)) := by
  have hdm : d ∈ a.ws := List.mem_of_getElem? hd
  have hne0 : d.tid ≠ c.i0 := h.wk_ne hdm
  have hwok := hinv.wok w (List.mem_of_getElem? hw)
  obtain ⟨hpo, -⟩ := WOk.of_work hwok (by rw [hph]; rfl)
  have hpend : (s, e) ∈ Pool.pend ps := by
    unfold Pool.pend
    exact List.mem_append_right _ (List.mem_filterMap.mpr ⟨w, List.mem_of_getElem? hw, by rw [hph]; rfl⟩)
  have hse := (hinv.cover hpo).1 (s, e) (List.mem_append_right _ hpend)
  have hen : e ≤ c.F.n := Nat.le_trans hse.2 (Nat.min_le_right _ _)
  have hheld : (s, e) ∈ a.hold d.tid := h.hold.task k d w s e hd hw hph
  have hR : ∀ p, c.errno t.cpu.regs.fsBase.toBitVec p → wRegion c.toEnv d p := fun p hE ↦ by
    rw [hfsd] at hE; exact .inr (herr _ p hE)
  have T : TEnd c x ps a d.tid s e t.cpu (InRange (stackWin c.F.stack t.cpu) (c.F.stack + 8)) m1 m1' σ' g' :=
    { ctx := hc, inv := hinv, rel := ⟨f, h⟩, se := hse.1, en := hen, nd := pend_not_done hinv hpo hpend
      memE := hmemE, errOwn := fun p hE ↦ h.ghost.wk d hdm p (hR p hE)
      errW := fun p hE ↦ .inr ⟨d, hdm, hR p hE⟩, errU := fun p hE ↦ .inr (.inr (.inr ⟨d, hdm, hR p hE⟩))
      errIT := fun p hE ↦ by rw [hfsd] at hE ⊢; exact hIT _ p hE
      disj := fun r hr ↦ tiling_apart (hinv.cover hpo) hr hpend, pr := hpr
      winW := fun p hp ↦ .inr ⟨d, hdm, hwin p hp⟩
      winU := fun p hp ↦ .inr (.inr (.inr (.inr ⟨d, hdm, hwin p hp⟩)))
      privOwn := fun p hp hm ↦ by
        rcases (hpr p).mp hp with ho | hw'
        · exact h.ghost.held _ (s, e) p hheld ho hm
        · exact h.ghost.wk d hdm p (hwin p hw')
      view := hview, post := hpost, domm := hdomm, dom2 := hdom2, live := hlive, mem1 := hmem1, mem2 := hmem2
      dirty := hdirty, own := hown, vm := hvm, newOwn := hnew }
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
  refine
    { words := ?_, len := by simp [h.len], nodup := h.nodup, disp := ?_, wk := ?_, none := ?_
      budget := ?_, busyD := ?_, busyW := ?_, ghost := T.ghost rfl rfl (.inl (DPh.locked_of_post hpo)) rfl rfl
          h.ghost.dirty, hold := ?_
      join := T.join rfl rfl, claimB := ?_, ctrLt := h.ctrLt, ctr := ?_, mapped := T.mapped, frame := T.frame
      apartW := T.apartW rfl rfl, newW := h.newW, wOut := h.wOut, outKeep := T.outKeep rfl, wStk := h.wStk
      wOwn := fun k' d' w' hd' hw' hwk' p ho ↦ by
        by_cases hk : k' = k
        · subst hk
          rw [hwk] at hw'
          cases hw'
          simp [WPh.work] at hwk'
        · exact h.wOwn k' d' w' hd' ((hwset k' w' hk).mp hw') hwk' p
            (T.ownK (fun e ↦ hk (h.idx_unique hd hd' e)) ho)
      ownT := fun p k' ho ↦ by
        by_cases hk : k' = d.tid
        · exact .inr ⟨d, hdm, hk.symm⟩
        · exact h.ownT p k' (T.ownK hk ho) }
  · have hW := T.words (words_wk (a' := wEndAux a k s e m1 m1') h.words hw
      (w' := ⟨.observe, w.cur⟩) (by rw [hph]; rfl) (by simp [Wk.owes, hph, WPh.work]) rfl rfl)
    exact ⟨hW.lock, hW.pub, hW.sleeping, hW.started, hW.panic, hW.counter, hW.running, hW.fn, hW.data, hW.n, hW.thr,
      hW.num, hW.unpub⟩
  · obtain ⟨t0, ht0, hs0, hr0⟩ := h.disp
    refine ⟨t0, (hthr' _ (Ne.symm hne0)).trans ht0, hs0, ?_⟩
    refine runOk_busy (by simp [setB, Ne.symm hne0]) rfl
      (runOk_other (Ne.symm hne0) (T.getk (Ne.symm hne0)) (fun p ↦ T.geq p (Ne.symm hne0)) hr0)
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
        (runOk_other hdj (T.getk hdj) (fun p ↦ T.geq p hdj) hr0)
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
  · intro b hb
    rcases hb with hb | ⟨w0, hw0, hph0⟩
    · exact h.claimB b (.inl hb)
    · rcases List.mem_or_eq_of_mem_set hw0 with hw0 | rfl
      · exact h.claimB b (.inr ⟨w0, hw0, hph0⟩)
      · cases hph0
  · intro hp
    rw [hcl]
    exact h.ctr hp
end

end X86.Conc.Rel
