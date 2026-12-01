module

public import X86.Cfg.PoolRelDEntry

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
  refine d_lockAcq he.pd (he.noExt _ hpool) ht hpc' (fun q hq ↦ h.ghost.pool q (poolB_of hq (by decide))) hlw
    (fun _ fl hzf ↦ ?_) (fun hne ↦ absurd hrax' hne)
  have hσm : ∀ p, ¬ poolB p → (Mem.storeInt x.1.1.mem (poolA 48) 4
      (t.cpu.regs.get (.low .rcx .W32)).toInt).get? p = x.1.1.mem.get? p :=
    fun p hp ↦ get_store_pool (by decide) (by decide) hp
  have hdom : ∀ p, ((Mem.storeInt x.1.1.mem (poolA 48) 4
      (t.cpu.regs.get (.low .rcx .W32)).toInt).get? p).isSome = (x.1.1.mem.get? p).isSome := dom_store hlw
  have hchg : ∀ p, (Mem.storeInt x.1.1.mem (poolA 48) 4
      (t.cpu.regs.get (.low .rcx .W32)).toInt)[p]? ≠ x.1.1.mem[p]? → poolB p :=
    fun p hp ↦ poolB_store (o := 48) (n := 4) (by decide) (by decide) hp
  have hown := moveG_none_own x.1.2 c.i0 .shared
  have hnp : ps.d ≠ .publish := by rw [hph]; decide
  have hgh : GhostOk c { ps with lock := 1, d := if ps.started then .publish else .spawn (c.T - 1) }
      { a with qd := 34 } (x.1.1.after c.i0 t ⟨{ t.cpu with
        status := fl
        dmem := Mem.storeInt x.1.1.mem (poolA 48) 4 (t.cpu.regs.get (.low .rcx .W32)).toInt },
        Host.addrOf (c.kd + 31 + 1)⟩) (moveG x.1.2 c.i0 (fun _ ↦ False) .shared) :=
    ghost_same h.ghost hown hdom (by rw [hph]; split <;> rfl) rfl rfl fun j hj ↦ by
      by_cases e : j = c.i0
      · simp [moveG, e] at hj
      · have : x.1.2.dirty j = true := by simpa [moveG, e] using hj
        exact absurd (h.ghost.dirty j this).2.1 hnp
  refine ⟨poolStepA_site (fun p hp ↦ hU p (hchg p (by
    rw [← ExtHashMap.get?_eq_getElem?, ← ExtHashMap.get?_eq_getElem?]; exact hp))) hgh.ro rfl hgh.free, ?_⟩
  have hloc : locOf (x.1.1.after c.i0 t ⟨{ t.cpu with
        status := fl
        dmem := Mem.storeInt x.1.1.mem (poolA 48) 4 (t.cpu.regs.get (.low .rcx .W32)).toInt },
        Host.addrOf (c.kd + 31 + 1)⟩) (moveG x.1.2 c.i0 (fun _ ↦ False) .shared) c.i0
      { t with
        cpu := { t.cpu with
          status := fl
          dmem := Mem.storeInt x.1.1.mem (poolA 48) 4 (t.cpu.regs.get (.low .rcx .W32)).toInt }
        pc := Host.addrOf (c.kd + 31 + 1) } =
      locOf x.1.1 x.1.2 c.i0 { t with
        cpu := { t.cpu with
          status := fl
          dmem := Mem.storeInt x.1.1.mem (poolA 48) 4 (t.cpu.regs.get (.low .rcx .W32)).toInt }
        pc := Host.addrOf (c.kd + 31 + 1) } :=
    locOf_congr _ (fun p hp ↦ by
      have : ¬ poolB p := fun hb ↦ by rw [h.ghost.pool p hb] at hp; cases hp
      rw [← ExtHashMap.get?_eq_getElem?, ← ExtHashMap.get?_eq_getElem?]
      exact hσm p this) (fun p ↦ by rw [hown])
  refine I_act hinv (i := .disp)
    (ps' := { ps with lock := 1, d := if ps.started then .publish else .spawn (c.T - 1) })
    (by show dNext _ _ _ _; unfold dNext; rw [hph]; exact ⟨hl0, rfl⟩)
    (h.dstep hc hinv ht hbj (a' := { a with qd := 34 }) (g' := moveG x.1.2 c.i0 (fun _ ↦ False) .shared) rfl rfl rfl
      (fun p hp ↦ .inl (hchg p hp)) hdom (fun p _ _ ↦ by rw [hown]) rfl rfl rfl rfl rfl rfl rfl ?_ hgh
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
  · rw [hloc]
    exact hseg _ (h.dMapL hc _) rfl ⟨hB.rsp, hB.saved, hB.ret, hB.fs, hB.df, hB.inTask⟩ hJ hzf

end

end X86.Conc.Rel
