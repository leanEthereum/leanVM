module

public import X86.Cfg.PoolRelDPub2

/-!
# The publication

`RelP.dpublish`: after `lock incl published` (directive 97, the end of `publish`), the relation in `wakeCheck`: the job
current, `counter` 0, every worker one behind (`staleW`), `published` one more, the dispatcher's outputs (those that
are data memory) `shared`. `site_dPublish`: the site lemma; the next site (98, the load of `sleeping`) is reached at
once.
-/

namespace X86.Conc.Rel

open Std X86.End X86.Conc.Pool X86.Conc.SitesW X86.Conc.SitesD X86.Code.F.Stable_parallel_dispatch_b14088d6

@[expose] public section

/-- The protocol state after the publication. -/
abbrev pubPS (ps : PS) : PS := { ps with jobCur := true, counter := 0, ws := ps.ws.map staleW, d := .wakeCheck }

theorem behind_succ (p : Nat) : behind (p + 1) = p % 2 ^ 32 := by
  unfold behind
  omega

variable [Host]

/-- **The relation after the publication.** -/
theorem RelP.dpublish {c : Ctx} (hc : CtxOk c) {x : DState} {ps : PS} {a : Aux} {f : Nat → Option Run}
    (hinv : Inv c.F.n c.T ps) (h : RelP c x ps a f) (hph : ps.d = .publish) (hqa : a.qd = 97) {t : Thread}
    (ht : x.1.1.threads c.i0 = some t) (hbj : x.2 c.i0 = false) (hst : t.status = dStatus ps.d) {y : BitVec 32}
    (hy : y.toNat = (a.pub + 1) % 2 ^ 32) {s1 : MachineState}
    (hm : s1.data.dmem = Mem.storeInt x.1.1.mem (poolA 52) 4 y.toInt)
    (hev : Eventually (lstep c.toEnv) Run.at
      ⟨locOf (x.1.1.after c.i0 t s1) (moveG x.1.2 c.i0 (fun p ↦ c.F.out 0 c.F.n c.m0 p ∧
        (x.1.1.mem.get? p).isSome) .shared) c.i0 { t with cpu := s1.data, pc := s1.pc }, dGoal c .wakeCheck 98,
        dW c, fun _ ↦ True⟩) :
    RelP c ((x.1.1.after c.i0 t s1, moveG x.1.2 c.i0 (fun p ↦ c.F.out 0 c.F.n c.m0 p ∧
        (x.1.1.mem.get? p).isSome) .shared), x.2) (pubPS ps) { a with pub := a.pub + 1, qd := 98 }
      (upd f c.i0 (some ⟨locOf (x.1.1.after c.i0 t s1) (moveG x.1.2 c.i0 (fun p ↦ c.F.out 0 c.F.n c.m0 p ∧
        (x.1.1.mem.get? p).isSome) .shared) c.i0 { t with cpu := s1.data, pc := s1.pc }, dGoal c .wakeCheck 98,
        dW c, fun _ ↦ True⟩)) := by
  have hσm : (x.1.1.after c.i0 t s1).mem = Mem.storeInt x.1.1.mem (poolA 52) 4 y.toInt := hm
  have hw := h.words
  have hg := h.ghost
  have hpre : ps.d.post = false := by rw [hph]; rfl
  have hnil := h.hold.pre hpre
  have hstarted : ps.started = true := hinv.stPost (.inl hph)
  have hlen : ps.ws.length + 1 = c.T := hinv.started hstarted
  have hcur : ∀ w ∈ ps.ws, w.cur = true := fun w hw ↦ by
    rcases (hinv.wok w hw).cls with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact h1
    · rw [hpre] at h1; cases h1
  have hAo : ∀ p, c.F.out 0 c.F.n c.m0 p ∧ (x.1.1.mem.get? p).isSome → x.1.2.own p = .thread c.i0 :=
    fun p hp ↦ (hg.out p hp.1 hp.2).2 hpre
  have hnA : ∀ p, x.1.2.own p ≠ .thread c.i0 → ¬ (c.F.out 0 c.F.n c.m0 p ∧ (x.1.1.mem.get? p).isSome) :=
    fun p hn hA ↦ hn (hAo p hA)
  have hdom : ∀ p, ((x.1.1.after c.i0 t s1).mem.get? p).isSome = (x.1.1.mem.get? p).isSome := fun p ↦ by
    rw [hσm]; exact dom_store hw.pub p
  have hws : ∀ (k : Nat) (w' : Wk), (ps.ws.map staleW)[k]? = some w' → ∃ w, ps.ws[k]? = some w ∧ w' = staleW w := by
    intro k w' hk
    rw [List.getElem?_map] at hk
    cases hw0 : ps.ws[k]? with
    | none => rw [hw0] at hk; cases hk
    | some w => rw [hw0] at hk; cases hk; exact ⟨w, rfl, rfl⟩
  have hmem' : ∀ w' ∈ ps.ws.map staleW, ∃ w ∈ ps.ws, w' = staleW w := fun w' hw' ↦ by
    obtain ⟨w, hw, e⟩ := List.mem_map.mp hw'
    exact ⟨w, hw, e.symm⟩
  have hk94 : ¬ (DPh.wakeCheck = .publish ∧ 94 < 98) := fun e ↦ by cases e.1
  have hk96 : ¬ (DPh.wakeCheck = .publish ∧ 96 < 98) := fun e ↦ by cases e.1
  have hc0 := hw.counter
  have hr0 := hw.running
  rw [hqa, ite_t (show ps.d = .publish ∧ 94 < 97 from ⟨hph, by decide⟩)] at hc0
  rw [hqa, ite_t (show ps.d = .publish ∧ 96 < 97 from ⟨hph, by decide⟩)] at hr0
  have hrun : (pubPS ps).running = c.T - 1 := by
    show (ps.ws.map staleW).countP Wk.owes = c.T - 1
    rw [List.countP_map]
    have : (Wk.owes ∘ staleW) = fun _ ↦ true := by funext w; simp [Wk.owes, staleW]
    rw [this, List.countP_true]
    omega
  have hsl : (pubPS ps).sleeping = ps.sleeping := by
    show (ps.ws.map staleW).countP (fun w ↦ w.ph.sleep) = ps.ws.countP (fun w ↦ w.ph.sleep)
    rw [List.countP_map]
    rfl
  have hj : ∀ q, q < 97 → ps.jobCur = true ∨ (ps.d = .publish ∧ q < a.qd) := fun q hq ↦ .inr ⟨hph, by omega⟩
  refine h.site hc hinv ht hbj (t' := { t with cpu := s1.data, pc := s1.pc }) (σ' := x.1.1.after c.i0 t s1)
    (g' := moveG x.1.2 c.i0 (fun p ↦ c.F.out 0 c.F.n c.m0 p ∧ (x.1.1.mem.get? p).isSome) .shared)
    (ps' := pubPS ps) (a' := { a with pub := a.pub + 1, qd := 98 })
    (r' := ⟨locOf (x.1.1.after c.i0 t s1) (moveG x.1.2 c.i0 (fun p ↦ c.F.out 0 c.F.n c.m0 p ∧
      (x.1.1.mem.get? p).isSome) .shared) c.i0 { t with cpu := s1.data, pc := s1.pc }, dGoal c .wakeCheck 98,
      dW c, fun _ ↦ True⟩) (.inl ⟨rfl, rfl⟩) rfl rfl rfl
    (fun p hp ↦ .inl (poolB_store (o := 52) (n := 4) (by decide) (by decide) (by rw [← hσm]; exact hp))) hdom
    (fun p k hk ↦ moveG_thread (fun q hq e ↦ hk (by rw [hAo q hq] at e; cases e; rfl)) (fun e ↦ by cases e) p)
    rfl (by simp) rfl rfl rfl (fun hne ↦ absurd rfl hne) ?_ ?_ ?_ ?_ ?_ (by simp) ?_ rfl trivial hev
    (fun _ ↦ ⟨by rw [hst, hph]; rfl, rfl, rfl, rfl⟩)
    (fun k d _ hd hdj _ ↦ absurd hdj (h.wk_ne (List.mem_of_getElem? hd))) h.wOwnD
  · intro k d w' hd hdj hw'
    obtain ⟨w, hw0, rfl⟩ := hws k w' hw'
    refine ⟨w, hw0, rfl, ?_, rfl⟩
    have hc1 := hcur w (List.mem_of_getElem? hw0)
    show seenOf (a.pub + 1) (staleW w) = seenOf a.pub w
    have e1 : seenOf (a.pub + 1) (staleW w) = behind (a.pub + 1) := by simp [seenOf, staleW]
    have e2 : seenOf a.pub w = a.pub % 2 ^ 32 := by simp [seenOf, hc1]
    rw [e1, e2, behind_succ]
  · rw [hσm]
    exact
      { lock := wordIs_store (by decide) (by decide) (by decide) (by decide) (by decide) hw.lock
        pub := by unfold wordIs; rw [loadInt_store32, hy]
        sleeping := by
          rw [hsl]; exact wordIs_store (by decide) (by decide) (by decide) (by decide) (by decide) hw.sleeping
        started := wordIs_store (by decide) (by decide) (by decide) (by decide) (by decide) hw.started
        panic := wordIs_store (by decide) (by decide) (by decide) (by decide) (by decide) hw.panic
        counter := by
          show wordIs _ 32 8 (if DPh.wakeCheck = .publish ∧ 94 < 98 then 0 else 0)
          rw [ite_f hk94]; exact wordIs_store (by decide) (by decide) (by decide) (by decide) (by decide) hc0
        running := by
          show wordIs _ 60 4 (if DPh.wakeCheck = .publish ∧ 96 < 98 then c.T - 1 else (pubPS ps).running)
          rw [ite_f hk96, hrun]
          exact wordIs_store (by decide) (by decide) (by decide) (by decide) (by decide) hr0
        fn := fun _ ↦ wordIs_store (by decide) (by decide) (by decide) (by decide) (by decide)
          (hw.fn (hj 90 (by decide)))
        data := fun _ ↦ wordIs_store (by decide) (by decide) (by decide) (by decide) (by decide)
          (hw.data (hj 91 (by decide)))
        n := fun _ ↦ wordIs_store (by decide) (by decide) (by decide) (by decide) (by decide)
          (hw.n (hj 92 (by decide)))
        thr := fun _ ↦ wordIs_store (by decide) (by decide) (by decide) (by decide) (by decide)
          (hw.thr (hj 93 (by decide)))
        num := num_store (by decide) hg.pool hg.num (by decide) hw.num
        unpub := fun e ↦ absurd (e.symm.trans hstarted) (by decide) }
  · refine
      { pool := fun p hp ↦ by
          rw [moveG_own_not fun hA ↦ (hc.poolApart p hp).1 (.inr hA.1)]; exact hg.pool p hp
        num := fun p hp ↦ by
          rw [moveG_own_not (hnA p (by rw [hg.num p hp]; exact fun e ↦ by cases e))]; exact hg.num p hp
        ro := hg.roL (by rw [hph]; rfl) rfl fun p e ↦ by
          rw [moveG_own_not (hnA p (by rw [e]; exact fun e ↦ by cases e)), e]
        out := fun p ho hs ↦ ⟨fun _ ↦ .inl (moveG_own_of ⟨ho, by rw [← hdom p]; exact hs⟩), fun e ↦ by cases e⟩
        held := fun j r p hr ↦ by rw [hnil j] at hr; cases hr
        wk := fun d hd p hp ↦ by
          have ho := hg.wk d hd p hp
          rw [moveG_own_not (hnA p (by rw [ho]; exact fun e ↦ h.wk_ne hd (Owner.thread.inj e)))]
          exact ho
        disp := fun p hp ↦ by
          refine (moveG_own_not fun hA ↦ ?_).trans (hg.disp p hp)
          rcases hp with hp | hp | hp
          · exact hc.winApart p hp (.inr hA.1)
          · exact (h.wOut p (.inl (.inr (.inl hp)))).2 hA.1
          · exact hc.errOut p hp hA.1
        free := fun p hn ↦ by
          have hn0 : x.1.1.mem.get? p = Option.none := by
            have := hdom p
            rw [hn] at this
            cases h' : x.1.1.mem.get? p with
            | none => rfl
            | some v => rw [h'] at this; cases this
          rw [moveG_own_not fun hA ↦ by have := hA.2; rw [hn0] at this; cases this]
          exact hg.free p hn0
        dirty := fun j hj ↦ ?_
        cls := hg.clsL rfl (fun p hp ↦ by rw [← hdom p]; exact hp) fun _ hn ↦ moveG_nfree (fun e ↦ by cases e) hn }
    by_cases e : j = c.i0
    · simp [moveG, e] at hj
    · have : x.1.2.dirty j = true := by simpa [moveG, e] using hj
      exact absurd (hg.dirty j this).1 e
  · exact
      { sub := fun j r hr ↦ by rw [hnil j] at hr; cases hr
        pre := fun hp ↦ by cases hp
        wk := fun _ d _ _ _ hne ↦ absurd (hnil d.tid) hne
        task := fun k d w s e hd hw hph' ↦ by
          obtain ⟨w0, hw0, rfl⟩ := hws k w hw
          have := h.hold.task k d w0 s e hd hw0 hph'
          rw [hnil] at this
          cases this
        dtask := fun s e hs ↦ by cases hs
        other := fun j _ _ ↦ hnil j }
  · intro b hb
    rcases hb with hb | ⟨w', hw', hph'⟩
    · cases hb
    · obtain ⟨w, hw, rfl⟩ := hmem' w' hw'
      exact h.claimB b (.inr ⟨w, hw, hph'⟩)
  · intro _
    show 0 + 4096 * (0 + (ps.ws.map staleW).countP (fun w ↦ wClaim w.ph)) ≤ _
    have h1 := List.countP_le_length (p := fun w ↦ wClaim w.ph) (l := ps.ws.map staleW)
    rw [List.length_map] at h1
    omega

/-- **The publication** (directive 97, `lock incl published`): `publish` to `wakeCheck`, at the load of
`sleeping` (98). -/
theorem site_dPublish {O : Oracle} {c : Ctx} (he : EnvOk c.toEnv O) (hc : CtxOk c) {U : BitVec 64 → Prop}
    (hU : ∀ p, poolB p → U p ∧ ¬ c.F.out 0 c.F.n c.m0 p) {x : DState} {ps : PS} {a : Aux} {f : Nat → Option Run}
    (hinv : Inv c.F.n c.T ps) (h : RelP c x ps a f) (hph : ps.d = .publish) (hqa : a.qd = 97) {r : Run}
    (hr : f c.i0 = some r) (hat : r.at) {m2 : Nat} :
    athreadStepR O c.errno c.F c.m0 U x c.i0 fun y ↦ ∃ m' f', I c y m' f' ∧ ltM m' (μ c.F.n c.T ps, m2) := by
  obtain ⟨t, ht, hst, hbj, hg⟩ := h.dSite hr hat
  have hst' : t.status = dStatus ps.d := hst
  rw [hph, hqa] at hg
  obtain ⟨hB, hJ, hg⟩ := hg
  have hpc : t.pc = Host.addrOf (c.kd + 97) := by
    rcases hg with ⟨e, -⟩ | ⟨-, e⟩ | ⟨e, -⟩
    · exact absurd e (by decide)
    · exact e
    · exact absurd e (by decide)
  have hpool : poolPc c.toEnv (Host.addrOf (c.kd + 97)) := .inl ⟨97, by decide, rfl⟩
  refine athread_site fun t1 ht1 _ ↦ ?_
  rw [ht] at ht1
  cases ht1
  have hx := he.noExt _ hpool
  refine ⟨hbj, hpc ▸ hc.fn _ hpool, hpc ▸ hx, ?_⟩
  have hpre : ps.d.post = false := by rw [hph]; rfl
  refine d_publish he.pd hx ht hpc (fun q hq ↦ h.ghost.pool q (poolB_of hq (by decide))) h.words.pub
    (A := fun p ↦ c.F.out 0 c.F.n c.m0 p ∧ (x.1.1.mem.get? p).isSome)
    (fun p hp ↦ (h.ghost.out p hp.1 hp.2).2 hpre) fun fl _ ↦ ?_
  have hy : (BitVec.ofInt 32 ((a.pub % 2 ^ 32 : Nat) : Int) + 1).toNat = (a.pub + 1) % 2 ^ 32 := by
    rw [BitVec.toNat_add, BitVec.ofInt_natCast, BitVec.toNat_ofNat]
    show (a.pub % 2 ^ 32 % 2 ^ 32 + 1 % 2 ^ 32) % 2 ^ 32 = (a.pub + 1) % 2 ^ 32
    omega
  have hloc : ∀ s1 : MachineState, s1.data.regs = t.cpu.regs → s1.data.df = t.cpu.df →
      s1.data.dmem = Mem.storeInt x.1.1.mem (poolA 52) 4
        (BitVec.ofInt 32 ((a.pub % 2 ^ 32 : Nat) : Int) + 1).toInt →
      DBase c 0 1 (locOf (x.1.1.after c.i0 t s1) (moveG x.1.2 c.i0 (fun p ↦ c.F.out 0 c.F.n c.m0 p ∧
        (x.1.1.mem.get? p).isSome) .shared) c.i0 { t with cpu := s1.data, pc := s1.pc }) := by
    intro s1 hr hdf hm
    refine hB.keep hc (by show s1.data.regs.get64 .rsp = _; rw [hr]; rfl)
      (by show s1.data.regs.fsBase = _; rw [hr]; rfl) (by show s1.data.df = _; rw [hdf]; rfl) fun p hp ↦ ?_
    have ho : x.1.2.own p = .thread c.i0 := h.ghost.disp p (by
      rcases hp with hp | hp
      · exact .inl hp
      · exact .inr (.inl hp))
    have hnA : ¬ (c.F.out 0 c.F.n c.m0 p ∧ (x.1.1.mem.get? p).isSome) := fun hA ↦ by
      rcases hp with hp | hp
      · exact hc.winApart p hp (.inr hA.1)
      · exact (h.wOut p (.inl (.inr (.inl hp)))).2 hA.1
    refine locOf_get_eq ho (by rw [moveG_own_not hnA]; exact ho) ?_
    show s1.data.dmem.get? p = _
    rw [hm]
    exact get_store_pool (by decide) (by decide) fun hb ↦ by rw [h.ghost.pool p hb] at ho; cases ho
  have h' := h.dpublish hc hinv hph hqa ht hbj hst' hy
    (s1 := ⟨{ t.cpu with
      status := fl
      dmem := Mem.storeInt x.1.1.mem (poolA 52) 4 (BitVec.ofInt 32 ((a.pub % 2 ^ 32 : Nat) : Int) + 1).toInt },
      Host.addrOf (c.kd + 97 + 1)⟩) rfl
    (.done _ ⟨rfl, hloc _ rfl rfl rfl, hJ.1, hJ.2.1, hJ.2.2.1, hJ.2.2.2⟩)
  refine ⟨poolStepA_site (fun p hp ↦ hU p (poolB_store (o := 52) (n := 4) (by decide) (by decide) (by
    rw [← ExtHashMap.get?_eq_getElem?, ← ExtHashMap.get?_eq_getElem?]; exact hp))) (h.roB hinv h'.ghost fun _ ↦ rfl) rfl
    h'.ghost.free,
    I_act hinv (i := .disp) (by show dNext _ _ _ _; unfold dNext; rw [hph]) h'⟩

end

end X86.Conc.Rel
