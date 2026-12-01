module

public import X86.Cfg.PoolRelWkCtr

/-!
# The pool's local segments: what the site lemmas take from the code

`PoolSegs c`: every walk of the pool's code between two consecutive sites that a site lemma of `PoolRel*` takes as a
hypothesis (`hseg`, `hsegD`, `hl`), for the dispatch context `c`, quantified over what the site lemma fixes (the
protocol's values, the worker, its `seen`). Each field names its site lemma. A bound a 32-bit load gives the site
lemma (`wordIs .. 4`) is a hypothesis here (`< 2 ^ 32`), as are `counter < 2 ^ 64` and a spin count of at least 1.
The thread's frame bytes are in its local memory where the walk stores or calls (the last hypotheses; `dMap`,
`wMap` in the site lemmas).

Stage 3 proves `PoolSegs c` from the code (X86/Auto walks); stage 4 (`PoolCode2R`) takes it.
-/

namespace X86.Conc.Rel

open Std X86.End X86.Conc.Pool

@[expose] public section

variable [Host]

/-- **The pool's segments** for the dispatch context `c`. -/
structure PoolSegs (c : Ctx) : Prop where
  /-- The entry lemma's dispatcher run: from `dispatch`'s entry (directive 0) to the load of `NUM_THREADS` (14), the
  registers the entry's, the arguments `n`, `fn`, `data`, `IN_TASK` clear, the window and return address the entry's. -/
  dStart : ∀ s, s.pc = dA c.toEnv 0 → s.data.regs = c.m0.regs → s.data.df = false → inTaskIs s 0 →
    rq s .rdi = BitVec.ofNat 64 c.F.n → rq s .rsi = c.F.fn.toBitVec → rq s .rdx = c.F.data →
    (∀ p, InRange (stackWin c.D c.m0) (c.D + 8) p → s.data.dmem.get? p = c.m0.dmem.get? p) →
    Eventually (lstep c.toEnv) Run.at ⟨s, dGoal c .entry 14, dW c, fun _ ↦ True⟩
  /-- `site_dEntry`: after the load of `NUM_THREADS` (15), to the inline task or the lock. -/
  dEntry : ∀ s, s.pc = dA c.toEnv 15 → DBase c 0 1 s → rq s .rbx = c.F.fn.toBitVec → rq s .r13 = c.F.data →
    rq s .r14 = BitVec.ofNat 64 c.F.n → rq s .rdi = BitVec.ofNat 64 c.F.n → rq s .r15 = BitVec.ofNat 64 c.T →
    Mapped s.data.dmem (dFrame c - 8#64) 152 →
    Eventually (lstep c.toEnv) Run.at ⟨s, dGoal c (if c.T ≤ 1 ∨ c.F.n ≤ 1 then .inlineTask else .lockAcq)
      (if c.T ≤ 1 ∨ c.F.n ≤ 1 then (if c.F.n = 0 then 197 else 26) else 31), dW c, fun _ ↦ True⟩
  /-- `site_dInline0`: after `IN_TASK`'s clear (198), to the return. -/
  dInline0 : ∀ q' s, s.pc = dA c.toEnv 198 → DBase c 0 0 s →
    Mapped s.data.dmem (dFrame c - 8#64) 152 →
    Eventually (lstep c.toEnv) Run.at ⟨s, dGoal c .done q', dW c, fun _ ↦ True⟩
  /-- `site_dInlineEnd`: from the inline task's return (27) to `dispatch`'s. -/
  dInlineEnd : ∀ q' s, s.pc = dA c.toEnv 27 → DBase c 0 1 s →
    Mapped s.data.dmem (dFrame c - 8#64) 152 →
    Eventually (lstep c.toEnv) Run.at ⟨s, dGoal c .done q', dW c, fun _ ↦ True⟩
  /-- `site_dLockAcq`: after the lock's `cmpxchg` (32), to `started`'s load. -/
  dLockAcq : 0 < c.T → ∀ (st : Bool) s, s.pc = dA c.toEnv 32 → DBase c 0 1 s → dJob c false s →
    s.data.status.zf = true →
    Mapped s.data.dmem (dFrame c - 8#64) 152 →
    Eventually (lstep c.toEnv) Run.at ⟨s, dGoal c (if st then .publish else .spawn (c.T - 1)) 34, dW c,
      fun _ ↦ True⟩
  /-- `site_dStarted`: after `started`'s load (35), to the publication or the spawn loop. -/
  dStarted : ∀ (d : DPh) (st : Bool), ((∃ k, d = .spawn k) ∧ st = false ∨ d = .publish ∧ st = true) →
    ∀ s, s.pc = dA c.toEnv 35 → DBase c 0 1 s → dJob c false s → (∀ k, d = .spawn k → k + 1 = c.T) →
      rq s .rax = BitVec.ofNat 64 (if st then 1 else 0) →
      Mapped s.data.dmem (dFrame c - 8#64) 152 →
      Eventually (lstep c.toEnv) Run.at ⟨s, dGoal c d (if st then 90 else if d = .spawn 0 then 44 else 52), dW c,
        fun _ ↦ True⟩
  /-- `site_dSpawn0`: the last `decq` of the spawn loop (44), its first step, to `started`'s store. -/
  dSpawn0 : ∀ s, dGoal c (.spawn 0) 44 s →
    Mapped s.data.dmem (dFrame c - 8#64) 152 →
    lstep c.toEnv ⟨s, dGoal c .setStarted 86, dW c, fun _ ↦ True⟩ (Eventually (lstep c.toEnv) Run.at)
  /-- `site_dAttr`: after an attr call (53, 58, 68), to the next call or the loop's head. -/
  dAttr : ∀ k q, k < c.T → (q = 52 ∧ 0 < k ∨ q = 57 ∧ 0 < k ∨ q = 67) → ∀ s, s.pc = dA c.toEnv (q + 1) →
    DBase c 0 1 s → dSpawn c (if q = 67 then k + 1 else k) s → (q = 67 → rq s .rbp = 0#64) →
    (q ≠ 67 → rq s .rax = 0#64) →
    Mapped s.data.dmem (dFrame c - 8#64) 152 →
    Eventually (lstep c.toEnv) Run.at ⟨s, dGoal c (.spawn k)
      (if q = 52 then 57 else if q = 57 then 64 else if k = 0 then 44 else 52), dW c, fun _ ↦ True⟩
  /-- `site_dCreate`: after `pthread_create` (65), to the attr's destroy. -/
  dCreate : ∀ k s, s.pc = dA c.toEnv 65 → DBase c 0 1 s → dSpawn c (k + 1) s → rq s .rax = 0#64 →
    Mapped s.data.dmem (dFrame c - 8#64) 152 →
    Eventually (lstep c.toEnv) Run.at ⟨s, dGoal c (.spawn k) 67, dW c, fun _ ↦ True⟩
  /-- `site_dSetStarted`: after `started`'s store (87), to the first job store. -/
  dSetStarted : ∀ s, s.pc = dA c.toEnv 87 → DBase c 0 1 s → dSpawn c 0 s →
    Mapped s.data.dmem (dFrame c - 8#64) 152 →
    Eventually (lstep c.toEnv) Run.at ⟨s, dGoal c .publish 90, dW c, fun _ ↦ True⟩
  /-- `site_dPubStore`: after a store of the publication (91..95, 97), to the next. -/
  dPubStore : 0 < c.T → ∀ q q', ((q = 90 ∧ q' = 91) ∨ (q = 91 ∧ q' = 92) ∨ (q = 92 ∧ q' = 93) ∨ (q = 93 ∧ q' = 94) ∨
      (q = 94 ∧ q' = 96) ∨ (q = 96 ∧ q' = 97)) →
    ∀ s, s.pc = dA c.toEnv (q + 1) → DBase c 0 1 s → dJob c false s →
      Mapped s.data.dmem (dFrame c - 8#64) 152 →
      Eventually (lstep c.toEnv) Run.at ⟨s, dGoal c .publish q', dW c, fun _ ↦ True⟩
  /-- `site_dWakeCheck`: after `sleeping`'s load (99), to the wake or the drain. -/
  dWakeCheck : ∀ sl, sl < 2 ^ 32 → ∀ s, s.pc = dA c.toEnv 99 → DBase c 0 1 s → dJob c false s →
    rq s .rax = BitVec.ofNat 64 sl →
    Mapped s.data.dmem (dFrame c - 8#64) 152 →
    Eventually (lstep c.toEnv) Run.at ⟨s, dGoal c (if sl = 0 then .observe else .wakeP)
      (if sl = 0 then 108 else 106), dW c, fun _ ↦ True⟩
  /-- `site_dWake`: after the wake of `published` (107), to `counter`'s load. -/
  dWake : ∀ s, s.pc = dA c.toEnv 107 → DBase c 0 1 s → dJob c false s →
    Mapped s.data.dmem (dFrame c - 8#64) 152 →
    Eventually (lstep c.toEnv) Run.at ⟨s, dGoal c .observe 108, dW c, fun _ ↦ True⟩
  /-- `site_dCtr`: after a load of `counter` (109, 122), to the claim or the wait for the workers. -/
  dCtr : 0 < c.T → ∀ q ctr, (q = 108 ∨ q = 121) → ctr < 2 ^ 64 → ∀ s, s.pc = dA c.toEnv (q + 1) → DBase c 0 1 s →
    dJob c (q = 121) s → (q = 121 → rq s .r12 = 1#64) → rq s .rax = BitVec.ofNat 64 ctr →
    Mapped s.data.dmem (dFrame c - 8#64) 152 →
    Eventually (lstep c.toEnv) Run.at ⟨s, dGoal c
      (if c.F.n ≤ ctr then .spinR spinLimit else .claim (batch (c.F.n - ctr) (4 * c.T)))
      (if c.F.n ≤ ctr then 162 else 142), dW c, fun _ ↦ True⟩
  /-- `site_dClaim`: after the claim's `xadd` (143), to the task's entry or the wait for the workers. -/
  dClaim : ∀ ctr b, ∀ s, s.pc = dA c.toEnv 143 → DBase c 0 1 s → dJob c true s → rq s .r12 = 1#64 →
    rq s .rsi = BitVec.ofNat 64 ctr → rq s .rax = BitVec.ofNat 64 b → 1 ≤ b → ctr + b < 2 ^ 64 →
    Mapped s.data.dmem (dFrame c - 8#64) 152 →
    Eventually (lstep c.toEnv) Run.at ⟨s, dGoal c
      (if c.F.n ≤ ctr then .spinR spinLimit else .task ctr (min (ctr + b) c.F.n))
      (if c.F.n ≤ ctr then 162 else 120), dW c, fun _ ↦ True⟩
  /-- `site_dSpin`: after `running`'s spin load (163), to the next spin or the check. -/
  dSpin : ∀ b rn, 1 ≤ b → rn < 2 ^ 32 → ∀ s, s.pc = dA c.toEnv 163 → DBase c 0 1 s →
    rq s .rax = BitVec.ofNat 64 b → b ≤ spinLimit → rq s .rcx = BitVec.ofNat 64 rn →
    Mapped s.data.dmem (dFrame c - 8#64) 152 →
    Eventually (lstep c.toEnv) Run.at ⟨s, dGoal c (if rn = 0 ∨ b ≤ 1 then .checkR else .spinR (b - 1))
      (if rn = 0 ∨ b ≤ 1 then 178 else 162), dW c, fun _ ↦ True⟩
  /-- `site_dCheck`: after `running`'s check load (179), to the release or the wait. -/
  dCheck : ∀ rn, rn < 2 ^ 32 → ∀ s, s.pc = dA c.toEnv 179 → DBase c 0 1 s → rq s .rcx = BitVec.ofNat 64 rn →
    Mapped s.data.dmem (dFrame c - 8#64) 152 →
    Eventually (lstep c.toEnv) Run.at ⟨s, dGoal c (if rn = 0 then .release else .waitR rn)
      (if rn = 0 then 182 else 176), dW c, fun _ ↦ True⟩
  /-- `site_dWait` (and `site_wWake`'s `hsegD`): from the wait's return (177) to the check load. -/
  dWait : ∀ s, s.pc = dA c.toEnv 177 → DBase c 0 1 s →
    Mapped s.data.dmem (dFrame c - 8#64) 152 →
    Eventually (lstep c.toEnv) Run.at ⟨s, dGoal c .checkR 178, dW c, fun _ ↦ True⟩
  /-- `site_dPanic`: after the panic slot's `xchg` (183), to the unlock. -/
  dPanic : ∀ s, s.pc = dA c.toEnv 183 → DBase c 0 1 s → rq s .rbx = 0#64 →
    Mapped s.data.dmem (dFrame c - 8#64) 152 →
    Eventually (lstep c.toEnv) Run.at ⟨s, dGoal c .release 184, dW c, fun _ ↦ True⟩
  /-- `site_dUnlock`: after the unlock (185), to `dispatch`'s return. -/
  dUnlock : ∀ s, s.pc = dA c.toEnv 185 → DBase c 0 1 s → rq s .rax = 1#64 → rq s .rbx = 0#64 →
    Mapped s.data.dmem (dFrame c - 8#64) 152 →
    Eventually (lstep c.toEnv) Run.at ⟨s, dGoal c .done 0, dW c, fun _ ↦ True⟩
  /-- `site_wBoot`: `start`'s first step, to the first spin load (a booting worker's `seen` is 0). -/
  wBoot : ∀ (d : WkD) q s, wGoal c d 0 .boot q s →
    Mapped s.data.dmem (d.sp - 72#64) 72 →
    NoWrap (d.sp - 72#64) 72 →
    (s.data.dmem.get? (inTaskOf d.fs)).isSome →
    lstep c.toEnv ⟨s, wGoal c d 0 (.spin spinLimit) 16, wW c.toEnv d, wFr c.toEnv d⟩
      (Eventually (lstep c.toEnv) Run.at)
  /-- `site_wSpin`: after `published`'s spin load (17), to the next spin or the check. -/
  wSpin : ∀ (d : WkD) pub (w : Wk) b, 1 ≤ b → ∀ s, wFr c.toEnv d s → s.pc = wA c.toEnv 17 →
    WBase d (seenOf pub w) 0 s → rq s .rax = BitVec.ofNat 64 b → b ≤ spinLimit →
    rq s .rcx = BitVec.ofNat 64 (pub % 2 ^ 32) →
    Eventually (lstep c.toEnv) Run.at ⟨s, wGoal c d (seenOf pub w)
      (if w.cur = false ∨ b ≤ 1 then .check else .spin (b - 1)) (if w.cur = false ∨ b ≤ 1 then 35 else 16),
      wW c.toEnv d, wFr c.toEnv d⟩
  /-- `site_wCheck`: after `published`'s check load (36), to the sleep or the pickup. -/
  wCheck : ∀ (d : WkD) pub (w : Wk), ∀ s, wFr c.toEnv d s → s.pc = wA c.toEnv 36 → WBase d (seenOf pub w) 0 s →
    rq s .rax = BitVec.ofNat 64 (pub % 2 ^ 32) →
    Eventually (lstep c.toEnv) Run.at ⟨s, wGoal c d (seenOf pub w) (if w.cur then .inc else .pickup)
      (if w.cur then 25 else 38), wW c.toEnv d, wFr c.toEnv d⟩
  /-- `site_wInc`: after `sleeping`'s increment (26), to the wait's call. -/
  wInc : ∀ (d : WkD) pub (w : Wk), ∀ s, wFr c.toEnv d s → s.pc = wA c.toEnv 26 → WBase d (seenOf pub w) 0 s →
    Mapped s.data.dmem (d.sp - 80#64) 8 →
    NoWrap (d.sp - 80#64) 8 →
    ¬ InRange (d.sp - 80#64) 8 (inTaskOf d.fs) →
    Eventually (lstep c.toEnv) Run.at ⟨s, wGoal c d (seenOf pub w) .wait 32, wW c.toEnv d, wFr c.toEnv d⟩
  /-- `site_wDec`: after `sleeping`'s decrement (34), to the check load. -/
  wDec : ∀ (d : WkD) pub (w : Wk), ∀ s, wFr c.toEnv d s → s.pc = wA c.toEnv 34 → WBase d (seenOf pub w) 0 s →
    Eventually (lstep c.toEnv) Run.at ⟨s, wGoal c d (seenOf pub w) .check 35, wW c.toEnv d, wFr c.toEnv d⟩
  /-- `site_wCtr`: after a load of `counter` (44, 56), to the claim or `fin`. -/
  wCtr : 0 < c.T → ∀ (d : WkD) pub (w : Wk) q ctr, (q = 43 ∨ q = 55) → ctr < 2 ^ 64 → ∀ s, wFr c.toEnv d s →
    s.pc = wA c.toEnv (q + 1) → WBase d (seenOf pub w) 0 s → wDrain c (q = 55) s →
    rq s .rax = BitVec.ofNat 64 ctr →
    Eventually (lstep c.toEnv) Run.at ⟨s, wGoal c d (seenOf pub w)
      (if c.F.n ≤ ctr then .fin else .claim (batch (c.F.n - ctr) (4 * c.T)))
      (if c.F.n ≤ ctr then 94 else 76), wW c.toEnv d, wFr c.toEnv d⟩
  /-- `site_wClaim`: after the claim's `xadd` (77), to the task's entry or `fin`. -/
  wClaim : ∀ (d : WkD) pub (w : Wk) ctr b, ∀ s, wFr c.toEnv d s → s.pc = wA c.toEnv 77 →
    WBase d (seenOf pub w) 0 s → wDrain c true s → rq s .rsi = BitVec.ofNat 64 ctr →
    rq s .rax = BitVec.ofNat 64 b → 1 ≤ b → ctr + b < 2 ^ 64 →
    Mapped s.data.dmem (d.sp - 80#64) 8 →
    NoWrap (d.sp - 80#64) 8 →
    ¬ InRange (d.sp - 80#64) 8 (inTaskOf d.fs) →
    Eventually (lstep c.toEnv) Run.at ⟨s, wGoal c d (seenOf pub w)
      (if c.F.n ≤ ctr then .fin else .task ctr (min (ctr + b) c.F.n))
      (if c.F.n ≤ ctr then 94 else 54), wW c.toEnv d, wFr c.toEnv d⟩
  /-- `site_wFin`: after `running`'s decrement (95), to the wake or the spin. -/
  wFin : ∀ (d : WkD) pub (w : Wk) rn, ∀ s, wFr c.toEnv d s → s.pc = wA c.toEnv 95 →
    WBase d (seenOf pub w) 0 s → s.data.status.zf = decide (rn ≤ 1) →
    Mapped s.data.dmem (d.sp - 80#64) 8 →
    NoWrap (d.sp - 80#64) 8 →
    ¬ InRange (d.sp - 80#64) 8 (inTaskOf d.fs) →
    Eventually (lstep c.toEnv) Run.at ⟨s, wGoal c d (seenOf pub w)
      (if rn ≤ 1 then .wakeR else .spin spinLimit) (if rn ≤ 1 then 101 else 16), wW c.toEnv d, wFr c.toEnv d⟩
  /-- `site_wWake`: from the wake's return (102) to the spin load. -/
  wWake : ∀ (d : WkD) pub (w : Wk), ∀ s, wFr c.toEnv d s → s.pc = wA c.toEnv 102 → WBase d (seenOf pub w) 0 s →
    Eventually (lstep c.toEnv) Run.at ⟨s, wGoal c d (seenOf pub w) (.spin spinLimit) 16, wW c.toEnv d,
      wFr c.toEnv d⟩

end

end X86.Conc.Rel
