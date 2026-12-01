module

public import X86.Cfg.PoolRelDLocal

/-!
# A local action at a worker's site; the dispatcher's last spawn

`site_wLocal`: at its site, a worker takes a protocol action that changes only its control point (outside its drain,
neither `sleeping` nor `running` moved) by a local step over its own bytes (`wW`), the first step of its run to the
next site (`hl`). Instances: `site_wBoot` (`start`'s entry: `boot` to `spin`), and for the dispatcher
`site_dSpawn0` (directive 44, `decq %rbx` with one thread left: `spawn 0` to `setStarted`).
-/

namespace X86.Conc.Rel

open Std X86.End X86.Conc.Pool X86.Conc.SitesW

@[expose] public section

variable [Host]

/-- **A local action at a worker's site.** -/
theorem site_wLocal {O : Oracle} {c : Ctx} (he : EnvOk c.toEnv O) (hX : ExtTraps O) (hok : ProgStoresOk)
    (hc : CtxOk c)
    {U : BitVec 64 → Prop} {x : DState} {ps : PS} {a : Aux} {f : Nat → Option Run} (hinv : Inv c.F.n c.T ps)
    (h : RelP c x ps a f) {k : Nat} {d : WkD} {w w' : Wk} (hd : a.ws[k]? = some d) (hw : ps.ws[k]? = some w)
    (hU : ∀ p, wW c.toEnv d p → U p ∧ ¬ c.F.out 0 c.F.n c.m0 p) {r : Run} (hr : f d.tid = some r) (hat : r.at)
    (hn : wNext c.F.n ps w w' ps) (hwk : w.ph.work = false) (hwk' : w'.ph.work = false)
    (hs : w'.ph.sleep = w.ph.sleep) (hcur : w'.cur = w.cur) (hst' : wStatus w'.ph = wStatus w.ph) {q' : Nat}
    (hl : ∀ s, wMap d s → wGoal c d (seenOf a.pub w) w.ph (a.qw k) s →
      lstep c.toEnv ⟨s, wGoal c d (seenOf a.pub w) w'.ph q', wW c.toEnv d, wFr c.toEnv d⟩
        (Eventually (lstep c.toEnv) Run.at)) {m2 : Nat} :
    athreadStepR O c.errno c.F c.m0 U x d.tid fun y ↦ ∃ m' f', I c y m' f' ∧ ltM m' (μ c.F.n c.T ps, m2) := by
  obtain ⟨t, ht, hst0, hbj, hg⟩ := h.wkSite hd hw hr hat
  have hdm : d ∈ a.ws := List.mem_of_getElem? hd
  obtain ⟨hpc, hlk, hstep⟩ := hl _ (h.wMapL he hc hdm _) hg
  have hne := h.wk_ne hdm
  intro t1 ht1 _
  rw [ht] at ht1
  cases ht1
  have hx : ¬ O.isExt t.pc := fun hx' ↦ hX _ _ hx' hstep
  refine ⟨fun hb ↦ absurd (hbj.symm.trans hb) (by decide), fun _ hf ↦ absurd hf (hc.fn _ hpc),
    fun _ _ ↦ ⟨fun hx' ↦ absurd hx' hx, ?_⟩⟩
  refine dexec_local krakenFrame krakenSameDom (krakenStores hok) ht hx hlk hstep ?_
  rintro s0 ⟨hso, hfr0, hm⟩ hdom
  have hs0n : ∀ p, ¬ ownOf x.1.2 d.tid p → s0.data.dmem.get? p = Option.none := fun p ho ↦ by
    have := hdom p
    rw [rget_not ho] at this
    cases h0 : s0.data.dmem.get? p with
    | none => rfl
    | some v => rw [h0] at this; exact absurd (this.mp rfl) (by decide)
  have hval : ∀ p, (liftView x.1.1.mem (ownOf x.1.2 d.tid) s0.data.dmem).get? p ≠ x.1.1.mem.get? p →
      x.1.2.own p = .thread d.tid ∧ wW c.toEnv d p := by
    intro p hne
    by_cases ho : ownOf x.1.2 d.tid p
    · refine ⟨ho, Classical.byContradiction fun hw ↦ hne ?_⟩
      rw [liftView_of ho, hso p hw]
      exact rget_of ho
    · exact absurd (liftView_not ho (hs0n p ho)) hne
  have hmem : ∀ p, (liftView x.1.1.mem (ownOf x.1.2 d.tid) s0.data.dmem)[p]? ≠ x.1.1.mem[p]? →
      x.1.2.own p = .thread d.tid ∧ wW c.toEnv d p := fun p hne ↦ hval p (by
        rw [ExtHashMap.get?_eq_getElem?, ExtHashMap.get?_eq_getElem?]; exact hne)
  have hdom' : ∀ p, ((liftView x.1.1.mem (ownOf x.1.2 d.tid) s0.data.dmem).get? p).isSome =
      (x.1.1.mem.get? p).isSome := by
    intro p
    by_cases ho : ownOf x.1.2 d.tid p
    · rw [liftView_of ho, ← rget_of (m := x.1.1.mem) ho]
      exact Bool.eq_iff_iff.mpr (hdom p)
    · rw [liftView_not ho (hs0n p ho)]
  have hkeep : ∀ p, x.1.2.own p ≠ .thread d.tid →
      (liftView x.1.1.mem (ownOf x.1.2 d.tid) s0.data.dmem)[p]? = x.1.1.mem[p]? := fun p ho ↦
    Classical.byContradiction fun hne ↦ ho (hmem p hne).1
  have hpoolE : ∀ p, poolB p → (liftView x.1.1.mem (ownOf x.1.2 d.tid) s0.data.dmem)[p]? = x.1.1.mem[p]? :=
    fun p hb ↦ hkeep p (by rw [h.ghost.pool p hb]; exact fun e ↦ by cases e)
  have hnumE : ∀ p, InRange numThreadsAddr 8 p →
      (liftView x.1.1.mem (ownOf x.1.2 d.tid) s0.data.dmem)[p]? = x.1.1.mem[p]? :=
    fun p hb ↦ hkeep p (by rw [h.ghost.num p hb]; exact fun e ↦ by cases e)
  have hcl : wClaim w'.ph = false := wClaim_of_work hwk'
  have hcl0 : wClaim w.ph = false := wClaim_of_work hwk
  have howes : w'.owes = w.owes := by simp [Wk.owes, hcur, hwk, hwk']
  let a' : Aux := { a with qw := fun k' ↦ if k' = k then q' else a.qw k' }
  refine ⟨⟨fun p hp ↦ ?_, (h.roB hinv h.ghost id), rfl, fun p k hp hk ↦ ⟨?_, hk⟩⟩,
    I_act hinv (act_wk hw hn) (h.site (a' := a') (ps' := { ps with ws := ps.ws.set k w' })
    (σ' := x.1.1.after d.tid t ⟨{ s0.data with dmem := liftView x.1.1.mem (ownOf x.1.2 d.tid) s0.data.dmem },
      s0.pc⟩) (g' := x.1.2)
    (t' := { t with
      cpu := { s0.data with dmem := liftView x.1.1.mem (ownOf x.1.2 d.tid) s0.data.dmem }
      pc := s0.pc }) hc hinv ht hbj
    (.inr ⟨d, hdm, rfl, rfl⟩) rfl rfl rfl (fun p hp ↦ .inr (hmem p hp)) hdom' (fun _ _ _ ↦ Iff.rfl) rfl
    (List.length_set ..) rfl rfl rfl (fun _ ↦ ⟨rfl, rfl⟩) ?_
    (words_congr (words_wk h.words hw hs howes rfl rfl) hpoolE hnumE)
    (ghost_same h.ghost rfl hdom' rfl rfl rfl rfl h.ghost.dirty) (hold_wk h.hold hw hd hwk hwk' rfl rfl)
    ?_ h.ctrLt ?_ (r' := ⟨s0, wGoal c d (seenOf a.pub w) w'.ph q', wW c.toEnv d, wFr c.toEnv d⟩)
    (locOf_after hdom).symm hfr0 hm (fun he ↦ absurd he hne) ?_ (h.wOwnSet hd hw fun _ ↦ ⟨hwk, fun _ ↦ id⟩))⟩
  · refine Classical.byContradiction fun hne ↦ hp ?_
    exact hU p (hval p hne).2
  · have := hdom' p
    have hp' : (liftView x.1.1.mem (ownOf x.1.2 d.tid) s0.data.dmem).get? p = Option.none := hp
    rw [hp'] at this
    cases h' : x.1.1.mem.get? p with
    | none => rfl
    | some v => rw [h'] at this; cases this
  · intro k' d' w'' hd' hdj hw''
    have hk : k' ≠ k := fun e ↦ by subst e; rw [hd] at hd'; cases hd'; exact hdj rfl
    rw [getElem?_set_ne' hk] at hw''
    exact ⟨w'', hw'', rfl, rfl, by simp [a', hk]⟩
  · intro b hb
    refine h.claimB b ?_
    rcases hb with hb | ⟨w0, hw0, hph⟩
    · exact .inl hb
    · rcases List.mem_or_eq_of_mem_set hw0 with hw0 | rfl
      · exact .inr ⟨w0, hw0, hph⟩
      · rw [hph] at hcl
        cases hcl
  · intro hp
    have : claimers { ps with ws := ps.ws.set k w' } = claimers ps := by
      unfold claimers
      rw [countP_set hw (p := fun w ↦ wClaim w.ph) (by simp [hcl, hcl0])]
    rw [this]
    exact h.ctr hp
  · intro k' d' w'' hd' hdj hw''
    have hk := h.idx_unique hd hd' hdj
    subst hk
    rw [hd] at hd'
    cases hd'
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hw).1] at hw''
    cases hw''
    refine ⟨by rw [hst0, hst'], ?_, rfl, rfl⟩
    simp [a', seenOf, hcur]

/-- **A worker's first step** (`start`'s entry, its `pushq`): `boot` to `spin`, on its run to `spin` (16). -/
theorem site_wBoot {O : Oracle} {c : Ctx} (he : EnvOk c.toEnv O) (hX : ExtTraps O) (hok : ProgStoresOk)
    (hc : CtxOk c)
    {U : BitVec 64 → Prop} {x : DState} {ps : PS} {a : Aux} {f : Nat → Option Run} (hinv : Inv c.F.n c.T ps)
    (h : RelP c x ps a f) {k : Nat} {d : WkD} {w : Wk} (hd : a.ws[k]? = some d) (hw : ps.ws[k]? = some w)
    (hph : w.ph = .boot) (hU : ∀ p, wW c.toEnv d p → U p ∧ ¬ c.F.out 0 c.F.n c.m0 p) {r : Run}
    (hr : f d.tid = some r) (hat : r.at)
    (hl : ∀ s, wMap d s → wGoal c d (seenOf a.pub w) .boot (a.qw k) s →
      lstep c.toEnv ⟨s, wGoal c d (seenOf a.pub w) (.spin spinLimit) 16, wW c.toEnv d, wFr c.toEnv d⟩
        (Eventually (lstep c.toEnv) Run.at)) {m2 : Nat} :
    athreadStepR O c.errno c.F c.m0 U x d.tid fun y ↦ ∃ m' f', I c y m' f' ∧ ltM m' (μ c.F.n c.T ps, m2) :=
  site_wLocal he hX hok hc hinv h hd hw hU hr hat (w' := ⟨.spin spinLimit, w.cur⟩)
    (by unfold wNext; rw [hph]; exact ⟨rfl, rfl⟩) (by rw [hph]; rfl) rfl (by rw [hph]; rfl) rfl
    (by rw [hph]; rfl) (fun s hm hg ↦ hl s hm (by rw [hph] at hg; exact hg))

/-- **The last spawn's `decq`** (directive 44, one thread: `spawn 0` to `setStarted`), on the run to 86. -/
theorem site_dSpawn0 {O : Oracle} (hX : ExtTraps O) (hok : ProgStoresOk) {c : Ctx} (hc : CtxOk c)
    {U : BitVec 64 → Prop} (hU : ∀ p, dW c p → U p ∧ ¬ c.F.out 0 c.F.n c.m0 p) {x : DState} {ps : PS} {a : Aux}
    {f : Nat → Option Run} (hinv : Inv c.F.n c.T ps) (h : RelP c x ps a f) (hd : ps.d = .spawn 0) {r : Run}
    (hr : f c.i0 = some r) (hat : r.at)
    (hl : ∀ s, dMap c s → dGoal c (.spawn 0) a.qd s →
      lstep c.toEnv ⟨s, dGoal c .setStarted 86, dW c, fun _ ↦ True⟩ (Eventually (lstep c.toEnv) Run.at))
    {m2 : Nat} :
    athreadStepR O c.errno c.F c.m0 U x c.i0 fun y ↦ ∃ m' f', I c y m' f' ∧ ltM m' (μ c.F.n c.T ps, m2) := by
  have hnp : ps.d ≠ .publish := by rw [hd]; exact fun e ↦ by cases e
  have hnp' : DPh.setStarted ≠ .publish := fun e ↦ by cases e
  refine site_dLocal hX hok hc hU hinv h hr hat (ps' := { ps with d := .setStarted }) (q' := 86)
    (by show dNext _ _ _ _; unfold dNext; rw [hd]; exact ⟨0, rfl⟩)
    (by rw [hd]; rfl) rfl (by rw [hd]; rfl) hnp rfl rfl rfl rfl (by rw [hd]; rfl)
    (fun m hw ↦ words_quiet (ps' := { ps with d := .setStarted }) hw hnp hnp' rfl rfl rfl rfl rfl 86)
    fun s hm hg ↦ hl s hm (by rw [hd] at hg; exact hg)

end

end X86.Conc.Rel
