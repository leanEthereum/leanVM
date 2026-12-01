module

public import X86.Cfg.PoolRelDExt

/-!
# The dispatcher's futex calls

* `RelP.dcallSite`: the dispatcher at an external site: its thread, frame and the call's scratch its own.
* `site_dWait` (directive 176, `waitR r`): the word is `running`; equal to `r`, the dispatcher blocks (`blockedR`,
  at its site 177) or returns spuriously (`checkR`, one unit of budget); else it returns at once (`checkR`), its run
  continued from 177 to 178.
* `site_dWake` (106, `wakeP`): the wake on `published`; every blocked worker runs, at `dec` (`RelP.wakePub`); the
  dispatcher's run continues from 107 to `observe` (108).
-/

namespace X86.Conc.Rel

open Std X86.End X86.Conc.Pool X86.Conc.SitesW

@[expose] public section

variable [Host]

/-- **The dispatcher calling `syscall`**: the entry, its `%fs`, the call's scratch its own. -/
theorem RelP.dcallSite {O : Oracle} {c : Ctx} (he : EnvOk c.toEnv O) (hc : CtxOk c) {x : DState} {ps : PS}
    {a : Aux} {f : Nat → Option Run} (h : RelP c x ps a f) {t : Thread} (hB : DBase c 8 1 (locOf x.1.1 x.1.2 c.i0 t))
    {l : Label} (hpc : t.pc = lab l) :
    rspOf t.cpu = dFrame c - BitVec.ofNat 64 8 ∧ t.fs = c.m0.regs.fsBase.toBitVec ∧
      binPoolExt t.pc = binPoolExt (Labels.label l) ∧
      ∀ p, (InRange (rspOf t.cpu - BitVec.ofNat 64 c.ostack) (c.ostack + 8) p ∨ c.errno t.fs p) →
        x.1.2.own p = .thread c.i0 := by
  have hrsp0 : rspOf t.cpu = dFrame c - BitVec.ofNat 64 8 := hB.rsp
  have hfs0 : t.fs = c.m0.regs.fsBase.toBitVec := by
    have := hB.fs
    unfold Thread.fs
    exact congrArg _ this
  exact ⟨hrsp0, hfs0, by rw [hpc]; rfl, fun p hp ↦ h.ghost.disp p (dW_dRegion (d_scr he hc hrsp0 hfs0 hp).1)⟩

/-- **The dispatcher's futex wait on `running`** (directive 176). -/
theorem site_dWait {O O2 : Oracle} {c : Ctx} (he : EnvOk c.toEnv O) (hc : CtxOk c) {U : BitVec 64 → Prop}
    (hU : ∀ p, dW c p → U p ∧ ¬ c.F.out 0 c.F.n c.m0 p) {x : DState} {ps : PS} {a : Aux} {f : Nat → Option Run}
    (hinv : Inv c.F.n c.T ps) (h : RelP c x ps a f) {rr : Nat} (hph : ps.d = .waitR rr) {r : Run}
    (hr : f c.i0 = some r) (hat : r.at)
    (hseg : ∀ s, dMap c s → s.pc = dA c.toEnv 177 → DBase c 0 1 s →
      Eventually (lstep c.toEnv) Run.at ⟨s, dGoal c .checkR 178, dW c, fun _ ↦ True⟩) {m2 : Nat} :
    athreadStepR ((poolOracleR c.stk c.img c.errno c.ostack binPoolExt).join O2) c.errno c.F c.m0 U x c.i0
      fun y ↦ ∃ m' f', I c y m' f' ∧ ltM m' (μ c.F.n c.T ps, m2) := by
  obtain ⟨t, ht, -, hbj, hg⟩ := h.dSite hr hat
  rw [hph] at hg
  obtain ⟨⟨hpc, hret⟩, hB, hrdi, hrsi, hrdx, hrcx, hr8⟩ := hg
  obtain ⟨hrsp0, hfs0, hf0, hown⟩ := h.dcallSite he hc hB hpc
  have hf : binPoolExt t.pc = some .syscall := hf0.trans binPoolExt_syscall
  obtain ⟨hloc, hex⟩ := futex_ok hc h ht hf hrdi hrsi (by decide) (.inl ⟨hrdx, hr8 rfl⟩) hown
  refine athread_ext ht hbj (hc.extFn _ (by rw [hf]; simp)) (by simp [poolOracleR, hf]) hloc hex fun σ' hcall ↦ ?_
  have hm := futex_frame hf ht hcall
  have hmK := fun p hp ↦ d_scrK he hc hrsp0 hfs0 (hm p hp)
  obtain ⟨⟨fn, t0, hfn, ht0, heff⟩, -⟩ := hcall
  rw [hf] at hfn
  obtain rfl := Option.some.inj hfn
  obtain rfl := (Option.some.inj (ht0.symm.trans ht)).symm
  obtain ⟨-, hwr, hcase⟩ := heff
  obtain ⟨-, -, v, hv, t', hthr, hblk, hnq⟩ :=
    hcase.resolve_right fun hwk ↦ futexWait_ne_wake (hrdx.symm.trans hwk.1)
  have hrsi' : reg t.cpu .rsi = poolA 60 := hrsi
  have hnp : ps.d ≠ .publish := by rw [hph]; exact fun e ↦ by cases e
  have hv' : v = (ps.running : Int) := by
    have := h.words.running
    simp only [hnp, false_and, ite_false] at this
    unfold wordIs at this
    unfold futexWord at hv
    rw [hrsi'] at hv
    rw [hv] at this
    exact Option.some.inj this
  obtain ⟨-, -, hrT⟩ := hinv.waitR rr hph
  have hT := hc.T32
  have hval : futexVal t = (rr : Int) := by
    unfold futexVal
    have e : reg t.cpu .rcx = BitVec.ofNat 64 rr := hrcx
    rw [e, BitVec.toNat_ofNat]
    congr 1
    omega
  refine ⟨fun p hp ↦ hown p (by rcases hm p hp with hp | hp; exact .inl (scr_win hp); exact .inr hp), ?_⟩
  have hpo : ps.d.post = true := by rw [hph]; rfl
  have K := fun {d' : DPh} {q' bud : Nat} {t1 : Thread} {st : Status} (hcpu : t1.cpu = t.cpu)
      (hd' : d' = .blockedR ∨ d' = .checkR) (hbud : bud + t.spur = ps.budget + t'.spur)
      (hact : Act c.F.n c.T ps .disp { ps with d := d', budget := bud }) (hr : RetThread x.1.1 t1 t' st)
      (hst' : t'.status = dStatus d')
      (hseg' : ∀ s, dMap c s → s.pc = dA c.toEnv 177 → DBase c 0 1 s →
        Eventually (lstep c.toEnv) Run.at ⟨s, dGoal c d' q', dW c, fun _ ↦ True⟩) ↦
    d_callI (m2 := m2) he hc hU hinv h ht hbj hB hcpu (by rw [hph]; rcases hd' with rfl | rfl <;> rfl)
      (by rw [hph]; rcases hd' with rfl | rfl <;> rfl) hnp
      (by rcases hd' with rfl | rfl <;> exact fun e ↦ by cases e) (by rw [hph]; rfl)
      (by rcases hd' with rfl | rfl <;> rfl) (fun b hb ↦ by rcases hd' with rfl | rfl <;> cases hb)
      (fun _ ↦ by
        rw [claimers_d _ _ (by rw [hph]; rcases hd' with rfl | rfl <;> rfl)]
        exact h.ctr hpo) hbud hr hst' hthr hwr.1 hmK (writesIn_dom hwr)
      (fun s _ hm hpc' hB' _ ↦ hseg' s hm (hpc'.trans hret) hB') (.inl hact)
  by_cases heq : ps.running = rr
  · rcases hblk (by rw [hv', hval, heq]) with ⟨hr', -⟩ | ⟨hsp, hr', -⟩
    · exact K (d' := .blockedR) (q' := 177) rfl (.inl rfl) (by rw [hr'.2.2.2.2.2.2])
        (by show dNext _ _ _ _; simp [dNext, hph, heq]) hr' (by rw [hr'.2.2.1, hrsi']; simp [dStatus])
        fun s _ hpc' hB' ↦ .done _ ⟨hpc', hB'⟩
    · have hle := h.spur_le List.mem_cons_self ht
      exact K (d' := .checkR) (q' := 178) (bud := ps.budget - 1) (t1 := { t with spur := t.spur - 1 }) rfl (.inr rfl)
        (by rw [hr'.2.2.2.2.2.2]; simp only; omega)
        (by show dNext _ _ _ _; simp only [dNext, hph]; exact .inr ⟨by omega, trivial⟩) hr'
        (by rw [hr'.2.2.1]; rfl) hseg
  · obtain ⟨hr', -⟩ := hnq (by rw [hv', hval]; exact fun e ↦ heq (by exact_mod_cast e))
    exact K (d' := .checkR) (q' := 178) rfl (.inr rfl) (by rw [hr'.2.2.2.2.2.2])
      (by show dNext _ _ _ _; simp [dNext, hph, heq]) hr' (by rw [hr'.2.2.1]; rfl) hseg

/-- **The dispatcher's futex wake on `published`** (directive 106). -/
theorem site_dWake {O O2 : Oracle} {c : Ctx} (he : EnvOk c.toEnv O) (hc : CtxOk c) {U : BitVec 64 → Prop}
    (hU : ∀ p, dW c p → U p ∧ ¬ c.F.out 0 c.F.n c.m0 p) {x : DState} {ps : PS} {a : Aux} {f : Nat → Option Run}
    (hinv : Inv c.F.n c.T ps) (h : RelP c x ps a f) (hph : ps.d = .wakeP) {r : Run}
    (hr : f c.i0 = some r) (hat : r.at)
    (hseg : ∀ s, dMap c s → s.pc = dA c.toEnv 107 → DBase c 0 1 s → dJob c false s →
      Eventually (lstep c.toEnv) Run.at ⟨s, dGoal c .observe 108, dW c, fun _ ↦ True⟩) {m2 : Nat} :
    athreadStepR ((poolOracleR c.stk c.img c.errno c.ostack binPoolExt).join O2) c.errno c.F c.m0 U x c.i0
      fun y ↦ ∃ m' f', I c y m' f' ∧ ltM m' (μ c.F.n c.T ps, m2) := by
  obtain ⟨t, ht, -, hbj, hg⟩ := h.dSite hr hat
  rw [hph] at hg
  obtain ⟨⟨hpc, hret⟩, hB, hJ, hrdi, hrsi, hrdx, hrcx, -⟩ := hg
  obtain ⟨hrsp0, hfs0, hf0, hown⟩ := h.dcallSite he hc hB hpc
  have hf : binPoolExt t.pc = some .syscall := hf0.trans binPoolExt_syscall
  obtain ⟨hloc, hex⟩ := futex_ok hc h ht hf hrdi hrsi (by decide) (.inr ⟨hrdx, hrcx⟩) hown
  refine athread_ext ht hbj (hc.extFn _ (by rw [hf]; simp)) (by simp [poolOracleR, hf]) hloc hex fun σ' hcall ↦ ?_
  have hm := futex_frame hf ht hcall
  have hmK := fun p hp ↦ d_scrK he hc hrsp0 hfs0 (hm p hp)
  obtain ⟨⟨fn, t0, hfn, ht0, heff⟩, -⟩ := hcall
  rw [hf] at hfn
  obtain rfl := Option.some.inj hfn
  obtain rfl := (Option.some.inj (ht0.symm.trans ht)).symm
  obtain ⟨-, hwr, hcase⟩ := heff
  obtain ⟨-, -, t', hthr, hr'⟩ := hcase.resolve_left fun hwt ↦ futexWait_ne_wake (hwt.1.symm.trans hrdx)
  have hrsi' : reg t.cpu .rsi = poolA 52 := hrsi
  have hrun : t'.status = .run := hr'.2.2.1
  have hnp : ps.d ≠ .publish := by rw [hph]; exact fun e ↦ by cases e
  refine ⟨fun p hp ↦ hown p (by rcases hm p hp with hp | hp; exact .inl (scr_win hp); exact .inr hp), ?_⟩
  let σ1 : CState := { σ' with threads := setThread x.1.1.threads c.i0 t' }
  obtain ⟨f1, h1⟩ := d_callRel (σ' := σ1) (d' := .observe) (q' := 108) (bud := ps.budget) he hc hinv h ht hbj hB rfl
    (by rw [hph]; rfl) (by rw [hph]; rfl) hnp (fun e ↦ by cases e) (by rw [hph]; rfl) rfl (fun b hb ↦ by cases hb)
    (fun _ ↦ by rw [claimers_d _ _ (by rw [hph]; rfl)]; exact h.ctr (by rw [hph]; rfl))
    (by rw [hr'.2.2.2.2.2.2]) hr' hrun rfl hwr.1 hmK (writesIn_dom hwr)
    (fun s _ hm hpc' hB' hk ↦ hseg s hm (hpc'.trans hret) hB' (dJob_keep hk hJ))
  have h2 := h1.wakePub
  have e : wakeThreads (poolA 52) σ1.threads = σ'.threads := by
    show wakeThreads (poolA 52) (setThread x.1.1.threads c.i0 t') = σ'.threads
    rw [wakeThreads_set hrun, hthr, hrsi']
  have hσ := cstate_eq (σ := σ1) (σ' := σ') rfl e.symm rfl
  rw [hσ]
  have hU' : ∀ p, σ'.mem.get? p ≠ x.1.1.mem.get? p → U p ∧ ¬ c.F.out 0 c.F.n c.m0 p := fun p hp ↦
    hU p (hmK p (by rw [← ExtHashMap.get?_eq_getElem?, ← ExtHashMap.get?_eq_getElem?]; exact hp)).1
  exact ⟨poolStepA_site hU' (h.roB hinv h2.ghost fun _ ↦ rfl) hwr.1 h2.ghost.free,
    I_act (i := .disp) hinv (by show dNext _ _ _ _; simp only [dNext, hph]) h2⟩

end

end X86.Conc.Rel
