module

public import X86.Cfg.PoolRelExt

/-!
# A worker's futex calls

* `futex_ok`: a futex call on a pool word, its scratch the caller's: local (`LocalCallR`) and with an outcome.
* `site_wWait` (directive 32, `wait`): the word is `published`; a current worker blocks (`blocked`) or returns
  spuriously (`dec`, one unit of budget), a stale one returns at once (`dec`); every outcome is at its site 33.
* `site_wWake` (101, `wakeR`): the wake on `running`; the dispatcher, if blocked, runs at `checkR` (`RelP.wakeRun`);
  the worker's run continues from 102 to its spin (16).
-/

namespace X86.Conc.Rel

open Std X86.End X86.Conc.Pool X86.Conc.SitesW

@[expose] public section

theorem behind_ne (pub : Nat) : behind pub ≠ pub % 2 ^ 32 := by
  unfold behind; omega

theorem seenOf_lt (pub : Nat) (w : Wk) : seenOf pub w < 2 ^ 32 := by
  unfold seenOf behind; split <;> omega

theorem le_sum_map {l : List Nat} {j : Nat} (hj : j ∈ l) (g : Nat → Nat) : g j ≤ (l.map g).sum := by
  induction l with
  | nil => cases hj
  | cons k l ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.1 hj with rfl | hj
    · omega
    · have := ih hj; omega

theorem futexWait_ne_wake : futexWaitOp ≠ futexWakeOp := by decide

/-- A wake leaves a running thread as it is. -/
theorem wakeThreads_set {a : BitVec 64} {ts : Nat → Option Thread} {j : Nat} {t : Thread} (h : t.status = .run) :
    wakeThreads a (setThread ts j t) = setThread (wakeThreads a ts) j t := by
  funext k
  by_cases hk : k = j
  · subst hk
    obtain ⟨c, pc, st, sp⟩ := t
    simp only at h
    subst h
    simp [wakeThreads, setThread, wakeStatus]
  · simp [wakeThreads, setThread, hk]

theorem cstate_eq {σ σ' : CState} {ts : Nat → Option Thread} (hm : σ'.mem = σ.mem) (ht : σ'.threads = ts)
    (hl : σ'.live = σ.live) : σ' = { σ with threads := ts } := by
  cases σ'
  cases σ
  simp only at hm ht hl
  subst hm ht hl
  rfl

variable [Host]

/-- A thread's spurious-wake-up budget is at most the protocol's. -/
theorem RelP.spur_le {c : Ctx} {x : DState} {ps : PS} {a : Aux} {f : Nat → Option Run} (h : RelP c x ps a f)
    {j : Nat} (hj : j ∈ c.i0 :: a.ws.map WkD.tid) {t : Thread} (ht : x.1.1.threads j = some t) :
    t.spur ≤ ps.budget := by
  have := le_sum_map hj fun k ↦ ((x.1.1.threads k).map Thread.spur).getD 0
  simp only [ht, Option.map_some, Option.getD_some] at this
  rw [h.budget]
  exact this

/-- **A futex call on a pool word** whose scratch is the caller's: local, with an outcome. -/
theorem futex_ok {c : Ctx} (hc : CtxOk c) {x : DState} {ps : PS} {a : Aux} {f : Nat → Option Run}
    (h : RelP c x ps a f) {j : Nat} {t : Thread} (ht : x.1.1.threads j = some t)
    (hf : binPoolExt t.pc = some .syscall) (hrdi : reg t.cpu .rdi = sysFutex) {off : Int64}
    (hrsi : reg t.cpu .rsi = poolA off) (hoff : off.toBitVec.toNat + 4 ≤ 65)
    (hop : (reg t.cpu .rdx = futexWaitOp ∧ reg t.cpu .r8 = 0) ∨
      (reg t.cpu .rdx = futexWakeOp ∧ reg t.cpu .rcx = wakeAll))
    (hown : ∀ p, (InRange (rspOf t.cpu - BitVec.ofNat 64 c.ostack) (c.ostack + 8) p ∨ c.errno t.fs p) →
      x.1.2.own p = .thread j) :
    LocalCallR (poolOracleR c.stk c.img c.errno c.ostack binPoolExt) t.pc x.1.1 x.1.2 j ∧
      ∃ σ', (poolOracleR c.stk c.img c.errno c.ostack binPoolExt).call t.pc j x.1.1 σ' := by
  have hword : ∀ p, InRange (reg t.cpu .rsi) 4 p → (∀ k, k ≠ j → x.1.2.own p ≠ .thread k) ∧
      (x.1.1.mem.get? p).isSome := fun p hp ↦ by
    rw [hrsi] at hp
    have hb := poolB_of hp hoff
    refine ⟨fun k _ e ↦ (by rw [h.ghost.pool p hb] at e; cases e), h.mapped p (hc.poolApart p hb).2⟩
  have hex : ∃ σ', (poolOracleR c.stk c.img c.errno c.ostack binPoolExt).call t.pc j x.1.1 σ' := by
    have hneed : Mapped x.1.1.mem (rspOf t.cpu - BitVec.ofNat 64 c.ostack) (c.ostack + 8) ∧
        ∀ p, c.errno t.fs p → (x.1.1.mem.get? p).isSome :=
      ⟨fun k hk ↦ mapped_own h.ghost (hown _ (.inl (inRange_of_lt hk))),
        fun p hp ↦ mapped_own h.ghost (hown p (.inr hp))⟩
    rcases hop with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨v, hv⟩ : ∃ v, futexWord x.1.1.mem (reg t.cpu .rsi) = some v :=
        Option.isSome_iff_exists.1 (X86.Sym.loadInt_isSome_of_get? _ _ _ fun k hk ↦ (hword _ (inRange_of_lt hk)).2)
      obtain ⟨σ', hσ'⟩ := futexWait_total (stk := c.stk) (img := c.img)
        (scratch := fun t p ↦ InRange (rspOf t.cpu - BitVec.ofNat 64 c.ostack) c.ostack p ∨ c.errno t.fs p) hf ht
        hrdi h1 h2 hv
      exact ⟨σ', hσ', t, ht, hneed⟩
    · obtain ⟨σ', hσ'⟩ := futexWake_total (stk := c.stk) (img := c.img)
        (scratch := fun t p ↦ InRange (rspOf t.cpu - BitVec.ofNat 64 c.ostack) c.ostack p ∨ c.errno t.fs p) hf ht
        hrdi h1 h2
      exact ⟨σ', hσ', t, ht, hneed⟩
  exact ⟨localCallR_futex hf ht hown hword hex, hex⟩

/-- **A worker's futex wait** (directive 32): blocked, or back at 33 (`dec`) at once (stale, or spurious). -/
theorem site_wWait {O O2 : Oracle} {c : Ctx} (he : EnvOk c.toEnv O) (hc : CtxOk c) {U : BitVec 64 → Prop}
    {x : DState} {ps : PS} {a : Aux} {f : Nat → Option Run}
    (hU : ∀ p, (dW c p ∨ ∃ d ∈ a.ws, wW c.toEnv d p) → U p ∧ ¬ c.F.out 0 c.F.n c.m0 p)
    (hinv : Inv c.F.n c.T ps) (h : RelP c x ps a f) {k : Nat} {d : WkD} {w : Wk} (hd : a.ws[k]? = some d)
    (hw : ps.ws[k]? = some w) (hph : w.ph = .wait) {r : Run} (hr : f d.tid = some r) (hat : r.at) {m2 : Nat} :
    athreadStepR ((poolOracleR c.stk c.img c.errno c.ostack binPoolExt).join O2) c.errno c.F c.m0 U x d.tid
      fun y ↦ ∃ m' f', I c y m' f' ∧ ltM m' (μ c.F.n c.T ps, m2) := by
  obtain ⟨t, ht, -, hbj, hg⟩ := h.wkSite hd hw hr hat
  rw [hph] at hg
  obtain ⟨⟨hpc, hret⟩, hB, hrdi, hrsi, hrdx, hrcx, hr8⟩ := hg
  have hdm : d ∈ a.ws := List.mem_of_getElem? hd
  have hf : binPoolExt t.pc = some .syscall := by
    have : t.pc = Labels.label "syscall" := hpc
    rw [this]; exact binPoolExt_syscall
  have hscr := fun p hp ↦ wk_scr he hc h hdm (t := t) hB.rsp hB.fs (p := p) hp
  have hown : ∀ p, (InRange (rspOf t.cpu - BitVec.ofNat 64 c.ostack) (c.ostack + 8) p ∨ c.errno t.fs p) →
      x.1.2.own p = .thread d.tid := fun p hp ↦ h.ghost.wk d hdm p (hscr p hp).1
  obtain ⟨hloc, hex⟩ := futex_ok hc h ht hf hrdi hrsi (by decide) (.inl ⟨hrdx, hr8 rfl⟩) hown
  refine athread_ext ht hbj (hc.extFn _ (by rw [hf]; simp)) (by simp [poolOracleR, hf]) hloc hex fun σ' hcall ↦ ?_
  have hm := futex_frame hf ht hcall
  have hmo : ∀ p, σ'.mem[p]? ≠ x.1.1.mem[p]? → x.1.2.own p = .thread d.tid := fun p hp ↦ by
    rcases hm p hp with hp | hp
    · exact hown p (.inl (scr_win hp))
    · exact hown p (.inr hp)
  obtain ⟨⟨fn, t0, hfn, ht0, heff⟩, -⟩ := hcall
  rw [hf] at hfn
  obtain rfl := Option.some.inj hfn
  obtain rfl := (Option.some.inj (ht0.symm.trans ht)).symm
  obtain ⟨-, hwr, hcase⟩ := heff
  have hrsi' : reg t.cpu .rsi = poolA 52 := hrsi
  obtain ⟨-, -, v, hv, t', hthr, hblk, hnq⟩ :=
    hcase.resolve_right fun hwk ↦ futexWait_ne_wake (hrdx.symm.trans hwk.1)
  have hv' : v = ((a.pub % 2 ^ 32 : Nat) : Int) := by
    have := h.words.pub
    unfold wordIs at this
    unfold futexWord at hv
    rw [hrsi'] at hv
    rw [hv] at this
    exact Option.some.inj this
  have hseen := seenOf_lt a.pub w
  have hval : futexVal t = ((seenOf a.pub w : Nat) : Int) := by
    unfold futexVal
    have e : reg t.cpu .rcx = BitVec.ofNat 64 (seenOf a.pub w) := hrcx
    rw [e, BitVec.toNat_ofNat]
    congr 1
    omega
  have hwk0 : w.ph.work = false := by rw [hph]; rfl
  refine ⟨hmo, ?_⟩
  have K := fun {w' : Wk} {bud : Nat} {t1 : Thread} {st : Status} (hcpu : t1.cpu = t.cpu)
      (hwk' : w'.ph.work = false) (hs : w'.ph.sleep = w.ph.sleep) (hcur : w'.cur = w.cur)
      (hbud : bud + t.spur = ps.budget + t'.spur)
      (hact : Act c.F.n c.T ps (.wk k) { ps with ws := ps.ws.set k w', budget := bud })
      (hr : RetThread x.1.1 t1 t' st) (hst' : t'.status = wStatus w'.ph)
      (hseg : ∀ s, wFr c.toEnv d s → s.pc = wA c.toEnv 33 → WBase d (seenOf a.pub w) 0 s →
        Eventually (lstep c.toEnv) Run.at ⟨s, wGoal c d (seenOf a.pub w) w'.ph 33, wW c.toEnv d, wFr c.toEnv d⟩) ↦
    wk_callI (m2 := m2) he hc hU hinv h hd hw ht hbj hB hcpu hwk0 hwk' hs hcur hbud hact hr hst' hthr hwr.1 hm
      (writesIn_dom hwr) ⟨by decide, by decide⟩ hret hseg
  cases hcur : w.cur
  · -- stale: the word moved, back at once
    have hne : v ≠ futexVal t := by
      rw [hv', hval]
      simp only [seenOf, hcur, Bool.false_eq_true, ite_false, ne_eq, Int.natCast_inj]
      exact fun e ↦ behind_ne a.pub e.symm
    obtain ⟨hr', -⟩ := hnq hne
    exact K (w' := ⟨.dec, false⟩) rfl rfl (by rw [hph]; rfl) hcur.symm (by rw [hr'.2.2.2.2.2.2])
      (act_wk hw (by simp [wNext, hph, hcur])) hr' (by rw [hr'.2.2.1]; rfl) fun s _ hpc hB0 ↦ .done _ ⟨hpc, hB0⟩
  · have heq : v = futexVal t := by
      rw [hv', hval]
      simp [seenOf, hcur]
    rcases hblk heq with ⟨hr', -⟩ | ⟨hsp, hr', -⟩
    · exact K (w' := ⟨.blocked, true⟩) rfl rfl (by rw [hph]; rfl) hcur.symm (by rw [hr'.2.2.2.2.2.2])
        (act_wk hw (by simp [wNext, hph, hcur])) hr'
        (by rw [hr'.2.2.1, hrsi']; simp [wStatus]) fun s _ hpc hB0 ↦ .done _ ⟨hpc, hB0⟩
    · have hle := h.spur_le (List.mem_cons_of_mem _ (List.mem_map.2 ⟨d, hdm, rfl⟩)) ht
      exact K (w' := ⟨.dec, true⟩) (bud := ps.budget - 1) (t1 := { t with spur := t.spur - 1 }) rfl rfl
        (by rw [hph]; rfl) hcur.symm
        (by rw [hr'.2.2.2.2.2.2]; simp only; omega)
        (act_wk hw (by simp only [wNext, hph]; exact .inr ⟨by omega, by rw [hcur], rfl⟩)) hr'
        (by rw [hr'.2.2.1]; rfl) fun s _ hpc hB0 ↦ .done _ ⟨hpc, hB0⟩

/-- **A worker's wake on `running`** (directive 101): the dispatcher, if blocked, runs at `checkR` (its run
continued by `hsegD`), the worker's run continues from 102 to its spin (16). -/
theorem site_wWake {O O2 : Oracle} {c : Ctx} (he : EnvOk c.toEnv O) (hc : CtxOk c) {U : BitVec 64 → Prop}
    {x : DState} {ps : PS} {a : Aux} {f : Nat → Option Run}
    (hU : ∀ p, (dW c p ∨ ∃ d ∈ a.ws, wW c.toEnv d p) → U p ∧ ¬ c.F.out 0 c.F.n c.m0 p)
    (hinv : Inv c.F.n c.T ps) (h : RelP c x ps a f) {k : Nat} {d : WkD} {w : Wk} (hd : a.ws[k]? = some d)
    (hw : ps.ws[k]? = some w) (hph : w.ph = .wakeR) {r : Run} (hr : f d.tid = some r) (hat : r.at)
    (hseg : ∀ s, wFr c.toEnv d s → s.pc = wA c.toEnv 102 → WBase d (seenOf a.pub w) 0 s →
      Eventually (lstep c.toEnv) Run.at
        ⟨s, wGoal c d (seenOf a.pub w) (.spin spinLimit) 16, wW c.toEnv d, wFr c.toEnv d⟩)
    (hsegD : ps.d = .blockedR → ∀ s, dMap c s → dGoal c .blockedR a.qd s →
      Eventually (lstep c.toEnv) Run.at ⟨s, dGoal c .checkR 178, dW c, fun _ ↦ True⟩) {m2 : Nat} :
    athreadStepR ((poolOracleR c.stk c.img c.errno c.ostack binPoolExt).join O2) c.errno c.F c.m0 U x d.tid
      fun y ↦ ∃ m' f', I c y m' f' ∧ ltM m' (μ c.F.n c.T ps, m2) := by
  obtain ⟨t, ht, -, hbj, hg⟩ := h.wkSite hd hw hr hat
  rw [hph] at hg
  obtain ⟨⟨hpc, hret⟩, hB, hrdi, hrsi, hrdx, hrcx, -⟩ := hg
  have hdm : d ∈ a.ws := List.mem_of_getElem? hd
  have hf : binPoolExt t.pc = some .syscall := by
    have : t.pc = Labels.label "syscall" := hpc
    rw [this]; exact binPoolExt_syscall
  have hscr := fun p hp ↦ wk_scr he hc h hdm (t := t) hB.rsp hB.fs (p := p) hp
  have hown : ∀ p, (InRange (rspOf t.cpu - BitVec.ofNat 64 c.ostack) (c.ostack + 8) p ∨ c.errno t.fs p) →
      x.1.2.own p = .thread d.tid := fun p hp ↦ h.ghost.wk d hdm p (hscr p hp).1
  obtain ⟨hloc, hex⟩ := futex_ok hc h ht hf hrdi hrsi (by decide) (.inr ⟨hrdx, hrcx⟩) hown
  refine athread_ext ht hbj (hc.extFn _ (by rw [hf]; simp)) (by simp [poolOracleR, hf]) hloc hex fun σ' hcall ↦ ?_
  have hm := futex_frame hf ht hcall
  have hmo : ∀ p, σ'.mem[p]? ≠ x.1.1.mem[p]? → x.1.2.own p = .thread d.tid := fun p hp ↦ by
    rcases hm p hp with hp | hp
    · exact hown p (.inl (scr_win hp))
    · exact hown p (.inr hp)
  obtain ⟨⟨fn, t0, hfn, ht0, heff⟩, -⟩ := hcall
  rw [hf] at hfn
  obtain rfl := Option.some.inj hfn
  obtain rfl := (Option.some.inj (ht0.symm.trans ht)).symm
  obtain ⟨-, hwr, hcase⟩ := heff
  obtain ⟨-, -, t', hthr, hr'⟩ := hcase.resolve_left fun hwt ↦ futexWait_ne_wake (hwt.1.symm.trans hrdx)
  have hrsi' : reg t.cpu .rsi = poolA 60 := hrsi
  have hrun : t'.status = .run := hr'.2.2.1
  refine ⟨hmo, ?_⟩
  let σ1 : CState := { σ' with threads := setThread x.1.1.threads d.tid t' }
  obtain ⟨hreg, f1, h1⟩ := wk_callRel (σ' := σ1) (w' := ⟨.spin spinLimit, w.cur⟩) (bud := ps.budget) (q' := 16)
    he hc hinv h hd hw ht hbj hB rfl (by rw [hph]; rfl) rfl (by rw [hph]; rfl) rfl (by rw [hr'.2.2.2.2.2.2]) hr'
    hrun rfl hwr.1 hm (writesIn_dom hwr) ⟨by decide, by decide⟩ hret hseg
  have e : wakeThreads (poolA 60) σ1.threads = σ'.threads := by
    show wakeThreads (poolA 60) (setThread x.1.1.threads d.tid t') = σ'.threads
    rw [wakeThreads_set hrun, hthr, hrsi']
  have hn : wNext c.F.n ps w ⟨.spin spinLimit, w.cur⟩
      { ps with d := if ps.d = .blockedR then .checkR else ps.d } := by
    simp [wNext, hph]
  have hact := act_wk (T := c.T) hw hn
  have hU' : ∀ p, σ'.mem.get? p ≠ x.1.1.mem.get? p → U p ∧ ¬ c.F.out 0 c.F.n c.m0 p := fun p hp ↦
    hU p (.inr ⟨d, hdm, hreg p (by rw [← ExtHashMap.get?_eq_getElem?, ← ExtHashMap.get?_eq_getElem?]; exact hp)⟩)
  by_cases hb : ps.d = .blockedR
  · obtain ⟨f2, h2⟩ := RelP.wakeRun hc h1 hb (hsegD hb)
    have hσ := cstate_eq (σ := σ1) (σ' := σ') rfl e.symm rfl
    have hif : (if ps.d = .blockedR then DPh.checkR else ps.d) = .checkR := by simp [hb]
    rw [hif] at hact
    rw [hσ]
    exact ⟨poolStepA_site hU' (h.roB hinv h2.ghost fun hl ↦ by first | exact hl | rfl | simpa [hb] using hl) hwr.1
        h2.ghost.free, I_act hinv hact h2⟩
  · have hσ := cstate_eq (σ := σ1) (σ' := σ') rfl (e.symm.trans (h1.noWait60 hb)) rfl
    have hif : (if ps.d = .blockedR then DPh.checkR else ps.d) = ps.d := by simp [hb]
    rw [hif] at hact
    rw [hσ]
    exact ⟨poolStepA_site hU' (h.roB hinv h1.ghost fun hl ↦ by first | exact hl | rfl | simpa [hb] using hl) hwr.1
        h1.ghost.free, I_act hinv hact h1⟩

end

end X86.Conc.Rel
