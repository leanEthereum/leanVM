module

public import X86.Cfg.PoolRelDBase

/-!
# The dispatchers' lock

`words_lock`: the words after a store of the lock. `site_dLockAcq` (directive 31, `lock cmpxchg %ecx, lock`, the
lock free at `lockAcq`): to `spawn (T - 1)` or, the pool started, to `publish`, both at the load of `started` (34).
-/

namespace X86.Conc.Rel

open Std X86.End X86.Conc.Pool X86.Conc.SitesW X86.Conc.SitesD X86.Code.F.Stable_parallel_dispatch_b14088d6
open X86.Sym (get64_set64_ne get64_set64_self)

@[expose] public section

variable [Host]

/-- **The words after a store of the lock** outside `publish`'s stores. -/
theorem words_lock {c : Ctx} {ps ps' : PS} {a a' : Aux} {m : DataMem} {g : Ghost} (h : Words c ps a m)
    (hnp : ps.d ≠ .publish) (hnq' : ∀ q, 90 ≤ q → ¬ (ps'.d = .publish ∧ q < a'.qd))
    (hst : ps'.started = ps.started) (hjob : ps'.jobCur = ps.jobCur) (hsl : ps'.sleeping = ps.sleeping)
    (hrn : ps'.running = ps.running) (hctr : ps'.counter = ps.counter) (hpub : a'.pub = a.pub)
    (hpool : ∀ p, poolB p → g.own p = .shared) (hnum : ∀ p, InRange numThreadsAddr 8 p → g.own p = .ro)
    {y : BitVec 32} (hy : y.toNat = ps'.lock) :
    Words c ps' a' (Mem.storeInt m (poolA 48) 4 y.toInt) := by
  have hnq : ∀ q, ¬ (ps.d = .publish ∧ q < a.qd) := fun q e ↦ hnp e.1
  have hj : ∀ q, 90 ≤ q → ps'.jobCur = true ∨ (ps'.d = .publish ∧ q < a'.qd) →
      ps.jobCur = true ∨ (ps.d = .publish ∧ q < a.qd) :=
    fun q hq e ↦ by rcases e with e | e; exact .inl (hjob ▸ e); exact absurd e (hnq' q hq)
  have hc0 := h.counter
  have hr0 := h.running
  simp only [hnq, ite_false] at hc0 hr0
  exact
    { lock := by unfold wordIs; rw [loadInt_store32, hy]
      pub := hpub ▸ wordIs_store (by decide) (by decide) (by decide) (by decide) (by decide) h.pub
      sleeping := hsl ▸ wordIs_store (by decide) (by decide) (by decide) (by decide) (by decide) h.sleeping
      started := hst ▸ wordIs_store (by decide) (by decide) (by decide) (by decide) (by decide) h.started
      panic := wordIs_store (by decide) (by decide) (by decide) (by decide) (by decide) h.panic
      counter := by
        simp only [hnq' 94 (by decide), ite_false]
        rw [hctr]
        exact wordIs_store (by decide) (by decide) (by decide) (by decide) (by decide) hc0
      running := by
        simp only [hnq' 96 (by decide), ite_false]
        rw [hrn]
        exact wordIs_store (by decide) (by decide) (by decide) (by decide) (by decide) hr0
      fn := fun e ↦ wordIs_store (by decide) (by decide) (by decide) (by decide) (by decide)
        (h.fn (hj _ (by decide) e))
      data := fun e ↦ wordIs_store (by decide) (by decide) (by decide) (by decide) (by decide)
        (h.data (hj _ (by decide) e))
      n := fun e ↦ wordIs_store (by decide) (by decide) (by decide) (by decide) (by decide)
        (h.n (hj _ (by decide) e))
      thr := fun e ↦ wordIs_store (by decide) (by decide) (by decide) (by decide) (by decide)
        (h.thr (hj _ (by decide) e))
      num := num_store (by decide) hpool hnum (by decide) h.num
      unpub := fun e ↦ by rw [hpub]; exact h.unpub (hst ▸ e) }

/-- **The ghost after the lock's acquisition**: the inputs `movIn`, the dispatcher's outside the lock, become `ro`. -/
theorem ghost_lockAcq {c : Ctx} (hc : CtxOk c) {ps ps' : PS} {a a' : Aux} {σ σ' : CState} {g : Ghost}
    (h : GhostOk c ps a σ g) (hl : ps.d.locked = false) (hl' : ps'.d.locked = true) (hpo : ps.d.post = false)
    (hpo' : ps'.d.post = false) (hdom : ∀ p, (σ'.mem.get? p).isSome = (σ.mem.get? p).isSome) (hhold : a'.hold = a.hold)
    (hws : a'.ws = a.ws) (hne : ∀ d ∈ a.ws, d.tid ≠ c.i0) (hdr : ∀ p, dRegion c p → ¬ c.F.ro c.m0 p)
    (hmap : ∀ p, movIn c p → (σ.mem.get? p).isSome) (hnil : ∀ j, a.hold j = [])
    (hdirty : ∀ j, g.dirty j = true → j = c.i0) : GhostOk c ps' a' σ' (moveG g c.i0 (movIn c) .ro) := by
  have hi0 : ∀ p, movIn c p → g.own p = .thread c.i0 := fun p hp ↦ by rw [h.ro p hp, hl]; rfl
  have hk : ∀ p, ¬ movIn c p → (moveG g c.i0 (movIn c) .ro).own p = g.own p := fun p hp ↦ moveG_own_not hp
  have hnm : ∀ p, g.own p ≠ .thread c.i0 → ¬ movIn c p := fun p hn hp ↦ hn (hi0 p hp)
  have hs : ∀ p, (σ'.mem.get? p).isSome → (σ.mem.get? p).isSome := fun p hp ↦ hdom p ▸ hp
  refine
    { pool := fun p hb ↦ by
        rw [hk p (hnm p (by rw [h.pool p hb]; exact fun e ↦ by cases e))]; exact h.pool p hb
      num := fun p hn ↦ by rw [hk p fun hp ↦ hp.2.2 hn]; exact h.num p hn
      ro := fun p hp ↦ by rw [moveG_own_of hp, hl']; rfl
      out := fun p ho hs' ↦ ⟨fun e ↦ (by rw [hpo'] at e; cases e),
        fun _ ↦ (hk p fun hp ↦ hc.outRo p ho hp.1).trans ((h.out p ho (hs p hs')).2 hpo)⟩
      held := fun j r p hr ↦ by rw [hhold, hnil j] at hr; cases hr
      wk := fun d hd p hw ↦ by
        rw [hws] at hd
        have e := h.wk d hd p hw
        rw [hk p (hnm p (by rw [e]; exact fun e' ↦ hne d hd (Owner.thread.inj e')))]; exact e
      disp := fun p hp ↦ by rw [hk p fun hm ↦ hdr p hp hm.1]; exact h.disp p hp
      free := fun p hn ↦ ?_
      dirty := fun j hj ↦ ?_
      cls := h.clsL hl' hs fun p hn ↦ moveG_nfree (fun e ↦ by cases e) hn }
  · have hn0 : σ.mem.get? p = none := Option.not_isSome_iff_eq_none.mp (by rw [← hdom p, hn]; simp)
    rw [hk p fun hm ↦ by have := hmap p hm; rw [hn0] at this; cases this]
    exact h.free p hn0
  · by_cases e : j = c.i0
    · simp [moveG, e] at hj
    · exact absurd (hdirty j (by simpa [moveG, e] using hj)) e

/-- **The lock's acquisition** (directive 31). -/
theorem site_dLockAcq {O : Oracle} {c : Ctx} (he : EnvOk c.toEnv O) (hc : CtxOk c) {U : BitVec 64 → Prop}
    (hU : ∀ p, poolB p → U p ∧ ¬ c.F.out 0 c.F.n c.m0 p) {x : DState} {ps : PS} {a : Aux} {f : Nat → Option Run}
    (hinv : Inv c.F.n c.T ps) (h : RelP c x ps a f) (hph : ps.d = .lockAcq) {r : Run} (hr : f c.i0 = some r)
    (hat : r.at)
    (hseg : ∀ s, dMap c s → s.pc = dA c.toEnv 32 → DBase c 0 1 s → dJob c false s → s.data.status.zf = true →
      Eventually (lstep c.toEnv) Run.at ⟨s, dGoal c (if ps.started then .publish else .spawn (c.T - 1)) 34, dW c,
        fun _ ↦ True⟩) {m2 : Nat} :
    athreadStepR O c.errno c.F c.m0 U x c.i0 fun y ↦ ∃ m' f', I c y m' f' ∧ ltM m' (μ c.F.n c.T ps, m2) := by
  obtain ⟨t, ht, hst, hbj, hg⟩ := h.dSite hr hat
  rw [hph] at hg hst
  obtain ⟨hpc, hB, hJ, hrcx, hrax⟩ := hg
  have hpool : poolPc c.toEnv (Host.addrOf (c.kd + 31)) := .inl ⟨31, by decide, rfl⟩
  refine athread_site fun t1 ht1 _ ↦ ?_
  rw [ht] at ht1
  cases ht1
  have hpc' : t.pc = Host.addrOf (c.kd + 31) := hpc
  refine ⟨hbj, hpc' ▸ hc.fn _ hpool, hpc' ▸ he.noExt _ hpool, ?_⟩
  have hl0 : ps.lock = 0 := by rw [hinv.lock, hph]; rfl
  have hT := hinv.lockT hph
  have hlw : wordIs x.1.1.mem 48 4 0 := hl0 ▸ h.words.lock
  have hrax' : t.cpu.regs.get (.low .rax .W32) = BitVec.ofInt 32 ((0 : Nat) : Int) := by
    rw [X86.Sym.get_low]
    have : t.cpu.regs.get64 .rax = 0#64 := hrax
    rw [this]
    rfl
  have hrcx' : t.cpu.regs.get (.low .rcx .W32) = 1#32 := by
    rw [X86.Sym.get_low]
    have : t.cpu.regs.get64 .rcx = 1#64 := hrcx
    rw [this]
    rfl
  have hi0 : ∀ q, movIn c q → x.1.2.own q = .thread c.i0 := fun q hq ↦ by rw [h.ghost.ro q hq, hph]; rfl
  refine d_lockAcq he.pd (he.noExt _ hpool) ht hpc' (fun q hq ↦ h.ghost.pool q (poolB_of hq (by decide))) hlw
    (A := movIn c) hi0 (fun _ fl hzf ↦ ?_) (fun hne ↦ absurd hrax' hne)
  have hσm : ∀ p, ¬ poolB p → (Mem.storeInt x.1.1.mem (poolA 48) 4
      (t.cpu.regs.get (.low .rcx .W32)).toInt).get? p = x.1.1.mem.get? p :=
    fun p hp ↦ get_store_pool (by decide) (by decide) hp
  have hdom : ∀ p, ((Mem.storeInt x.1.1.mem (poolA 48) 4
      (t.cpu.regs.get (.low .rcx .W32)).toInt).get? p).isSome = (x.1.1.mem.get? p).isSome := dom_store hlw
  have hchg : ∀ p, (Mem.storeInt x.1.1.mem (poolA 48) 4
      (t.cpu.regs.get (.low .rcx .W32)).toInt)[p]? ≠ x.1.1.mem[p]? → poolB p :=
    fun p hp ↦ poolB_store (o := 48) (n := 4) (by decide) (by decide) hp
  have hnp : ps.d ≠ .publish := by rw [hph]; decide
  have hdr : ∀ p, dRegion c p → ¬ c.F.ro c.m0 p := fun p hp hr ↦ by
    rcases hp with hw | hit | her
    · exact hc.winApart p hw (.inl hr)
    · exact (h.wOut p (.inl (.inr (.inl hit)))).1 hr
    · exact (h.wOut p (.inl (.inr (.inr her)))).1 hr
  have hgh := ghost_lockAcq (ps' := { ps with lock := 1, d := if ps.started then .publish else .spawn (c.T - 1) })
    (a' := { a with qd := 34 }) (σ' := x.1.1.after c.i0 t ⟨{ t.cpu with
        status := fl
        dmem := Mem.storeInt x.1.1.mem (poolA 48) 4 (t.cpu.regs.get (.low .rcx .W32)).toInt },
        Host.addrOf (c.kd + 31 + 1)⟩) hc h.ghost (by rw [hph]; rfl) (by split <;> rfl) (by rw [hph]; rfl)
    (by split <;> rfl) hdom rfl rfl (fun d hd ↦ h.wk_ne hd) hdr (fun p hp ↦ h.mapped p hp.2.1)
    (fun j ↦ h.hold.pre (by rw [hph]; rfl) j) fun j hj ↦ (h.ghost.dirty j hj).1
  refine ⟨poolStepA_site (fun p hp ↦ hU p (hchg p (by
    rw [← ExtHashMap.get?_eq_getElem?, ← ExtHashMap.get?_eq_getElem?]; exact hp)))
    (h.roB hinv hgh fun _ ↦ by split <;> rfl) rfl hgh.free, ?_⟩
  have hB' := hB.keep (s' := locOf (x.1.1.after c.i0 t ⟨{ t.cpu with
        status := fl
        dmem := Mem.storeInt x.1.1.mem (poolA 48) 4 (t.cpu.regs.get (.low .rcx .W32)).toInt },
        Host.addrOf (c.kd + 31 + 1)⟩) (moveG x.1.2 c.i0 (movIn c) .ro) c.i0
      { t with
        cpu := { t.cpu with
          status := fl
          dmem := Mem.storeInt x.1.1.mem (poolA 48) 4 (t.cpu.regs.get (.low .rcx .W32)).toInt }
        pc := Host.addrOf (c.kd + 31 + 1) }) hc rfl rfl rfl fun p hp ↦ by
    have hd : dRegion c p := by
      rcases hp with hp | hp
      · exact .inl hp
      · exact .inr (.inl hp)
    have ho : x.1.2.own p = .thread c.i0 := h.ghost.disp p hd
    refine locOf_get_eq ho (by rw [moveG_own_not fun hm ↦ hdr p hd hm.1]; exact ho) ?_
    exact hσm p fun hb ↦ by rw [h.ghost.pool p hb] at ho; cases ho
  refine I_act hinv (i := .disp)
    (ps' := { ps with lock := 1, d := if ps.started then .publish else .spawn (c.T - 1) })
    (by show dNext _ _ _ _; unfold dNext; rw [hph]; exact ⟨hl0, rfl⟩)
    (h.dstep hc hinv ht hbj (a' := { a with qd := 34 }) (g' := moveG x.1.2 c.i0 (movIn c) .ro) rfl rfl rfl
      (fun p hp ↦ .inl (hchg p hp)) hdom
      (fun p k hk ↦ moveG_thread (fun q hq e ↦ hk (by rw [hi0 q hq] at e; exact (Owner.thread.inj e).symm))
        (fun e ↦ by cases e) p) rfl rfl rfl rfl rfl rfl rfl ?_ hgh
      ⟨fun j r hr ↦ (by
        have h1 := h.hold.sub j r hr
        unfold Pool.pend at h1 ⊢
        rw [hph] at h1
        dsimp only
        split <;> exact h1), fun hp ↦ h.hold.pre (by rw [hph]; rfl), h.hold.wk, h.hold.task,
        fun s e hs ↦ (by revert hs; split <;> intro hs <;> cases hs), h.hold.other⟩
      (fun b hb ↦ by
        rcases hb with hb | hb
        · revert hb; split <;> intro hb <;> cases hb
        · exact h.claimB b (.inr hb))
      h.ctrLt (fun hp ↦ by revert hp; split <;> intro hp <;> cases hp)
      (by rw [hst, dStatus_run (by decide), dStatus_run (by split <;> exact fun e ↦ by cases e)]) ?_)
  · refine words_lock (ps' := { ps with lock := 1, d := if ps.started then .publish else .spawn (c.T - 1) })
      (a' := { a with qd := 34 }) h.words hnp (fun q hq e ↦ ?_) rfl rfl rfl rfl rfl rfl h.ghost.pool h.ghost.num ?_
    · have := e.2
      dsimp only at this
      omega
    · rw [hrcx']
      rfl
  · exact hseg _ (h.dMapD hc (fun p _ ↦ hdom p)
      (fun p hp ho ↦ by rw [moveG_own_not fun hm ↦ hdr p hp hm.1]; exact ho) _) rfl hB' hJ hzf

end

end X86.Conc.Rel
