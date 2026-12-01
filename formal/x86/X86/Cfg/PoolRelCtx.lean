module

public import X86.Cfg.PoolRelStep
public import X86.Cfg.PoolSitesD
public import X86.Cfg.ConcLiftOxPool
public import X86.Code.F.Spawn_start_32824ac5

/-!
# The hypotheses of the pool's refinement: the placement, the family, the dispatch's context

* `EnvOk e O`: the pool's code placed where `e` says, no pool instruction an external entry of `O`, a worker never at
  `dispatch`'s entry.
* `FamOk F`: a task's result keeps the callee-saved registers and DF (the workers and the dispatcher continue after
  `TileEndR` with them). Both of `DispatchKit`'s families have it (`PoolFamOk`).
* `CtxOk c`: the dispatch's context: the task's entry outside the pool's code, the counts within 64 bits, the stack
  bounds, the outputs within the whole range's, the footprint data memory at the entry and apart from the window.

Consequences: `usesFn_of_idle` (an idle worker's bytes are the pool's, its initial RSP pinned by its frame `wFr`),
`invNorm_poolM` (`InvNorm (poolM e)`), `dispatchPre_main` (the dispatcher is the main thread), `local_writes` (the
threads' local writes are in `poolU` and no output: `step_local`'s `hU`).
-/

namespace X86.Conc.Rel

open Std X86.End X86.Conc.Pool X86.Conc.SitesW

@[expose] public section

/-- **A task's result keeps the callee-saved registers and DF.** -/
def FamOk (F : TaskFamily) : Prop :=
  ∀ s e m1 m1', F.post s e m1 m1' →
    (∀ r, calleeSaved r = true → m1'.regs.get64 r = m1.regs.get64 r) ∧ m1'.df = m1.df

variable [Host]

/-- **The pool's placement** in the program, for the oracle `O`. Each field is discharged from the binary's image
(`ImageFacts`: the placements, the distinct addresses of the pool's code, `dispatch`'s entry and the external
entries). -/
structure EnvOk (e : Env) (O : Oracle) : Prop where
  pd : Placed X86.Code.F.Stable_parallel_dispatch_b14088d6.code e.kd
  pw : Placed X86.Code.F.Stable_parallel_worker_main_b52f9916.code e.kw
  ps : Placed X86.Code.F.Spawn_start_32824ac5.code e.ks
  /-- The pool's instructions are no external entry. -/
  noExt : ∀ pc, poolPc e pc → ¬ O.isExt pc
  /-- A worker's pcs are not `dispatch`'s entry. -/
  wNotD : ∀ pc o, wDepth e pc o → pc ≠ Labels.label dispatchLabel
  /-- `IN_TASK` lies in the TLS block. -/
  itIn : ∀ fs, InRange (fs - BitVec.ofNat 64 e.img.length) e.img.length (inTaskOf fs)
  /-- `POOL` is 8-aligned. -/
  poolAl : (Labels.label poolL).toBitVec.toNat % 8 = 0
  /-- `errno` lies in the TLS block (`ConcEnv`: errno in the TLS image's block). -/
  errIn : ∀ fs p, e.errno fs p → InRange (fs - BitVec.ofNat 64 e.img.length) e.img.length p
  /-- `errno` misses `IN_TASK` (`ConcEnv.errnoInTask`). -/
  errIT : ∀ fs p, e.errno fs p → p ≠ inTaskOf fs
  /-- The pool's `pthread_*` entries by label (the labels distinct). -/
  exts : binPoolExt (lab "pthread_attr_init") = some .attrInit ∧
    binPoolExt (lab "pthread_attr_setstacksize") = some .attrSetStack ∧
    binPoolExt (lab "pthread_attr_destroy") = some .attrDestroy ∧ binPoolExt (lab "pthread_create") = some .create
  /-- `dispatch`'s label is its first directive. -/
  dEnt : Labels.label dispatchLabel = dA e 0

/-- **A dispatch's context.** Where each is discharged: `fn` from the placement (the task is the program's code,
outside the pool's); `nT`, `T32` from the bridge's input-length bound and `NUM_THREADS`; `D` from the caller's stack
bound,
`stk` from the oracle's thread stack size (`pthread_attr_setstacksize`'s 2 MiB); `sub`, `outMapped`, `roMapped` and
`winApart` from `DispatchKit.Pre` (`sub`, `apart`, the footprint read by the caller at the entry); `poolApart` from
`DispatchPre.apart` (the pool's words are `usesFn`'s) and the idle pool's words (data memory); `fam` from
`PoolFamOk`; `disj`, `nro` from `TileDisjoint`; `dstk` from `DispatchPre.stack`; `winIT`, `errOut` from
`DispatchPre.apart` (`IN_TASK` and `errno` are `usesFn`'s), as `winErr`; `dal` from `DispatchPre.align`;
`errMapped` from
`PreMT`'s errno (data memory at the entry: `ConcEnv`/`ErrnoApart`, kept up to the dispatch by the single-thread run);
`ostkW` from the oracle's `stack` (`AllocModel.stack`) against `pthread_attr_setstacksize`'s 2 MiB, `ostkD` from the
caller's stack bound `D` (chosen at the dispatch's call site, as `D`'s other conditions); `extFn` from the placement
(the task is the program's code, the pool's external entries are traps); `num` from `IdleP.num` (`c.T` is
`NUM_THREADS`'s value), `numApart` from the end statement's statics (apart from the stack window and the buffers),
`statics` from its `staticsApart` and `ErrnoApart`, `outRo` from the family. -/
structure CtxOk (c : Ctx) : Prop where
  fn : ∀ pc, poolPc c.toEnv pc → pc ≠ c.F.fn
  nT : c.F.n + 4096 * c.T < 2 ^ 64
  T32 : c.T ≤ 2 ^ 32
  D : 152 + c.F.stack ≤ c.D
  stk : 88 + c.F.stack ≤ c.stk
  sub : ∀ s e p, s < e → e ≤ c.F.n → c.F.out s e c.m0 p → c.F.out 0 c.F.n c.m0 p
  outMapped : ∀ p, c.F.out 0 c.F.n c.m0 p → (c.m0.dmem.get? p).isSome
  roMapped : ∀ p, c.F.ro c.m0 p → (c.m0.dmem.get? p).isSome
  winApart : ∀ p, InRange (stackWin c.D c.m0) (c.D + 8) p → ¬ (c.F.ro c.m0 p ∨ c.F.out 0 c.F.n c.m0 p)
  poolApart : ∀ p, poolB p → ¬ (c.F.ro c.m0 p ∨ c.F.out 0 c.F.n c.m0 p) ∧ (c.m0.dmem.get? p).isSome
  fam : FamOk c.F
  disj : ∀ s1 e1 s2 e2 p, s1 < e1 → e1 ≤ s2 → s2 < e2 → e2 ≤ c.F.n → c.F.out s1 e1 c.m0 p → ¬ c.F.out s2 e2 c.m0 p
  nro : ∀ s e p, s < e → e ≤ c.F.n → c.F.out s e c.m0 p → ¬ c.F.ro c.m0 p
  dstk : StackOk c.m0 c.D
  dal : (rspOf c.m0).toNat % 16 = 8
  winIT : ¬ InRange (stackWin c.D c.m0) (c.D + 8) (inTaskOf c.m0.regs.fsBase.toBitVec)
  winErr : ∀ p, c.errno c.m0.regs.fsBase.toBitVec p → ¬ InRange (stackWin c.D c.m0) (c.D + 8) p
  errOut : ∀ p, c.errno c.m0.regs.fsBase.toBitVec p → ¬ c.F.out 0 c.F.n c.m0 p
  errMapped : ∀ p, c.errno c.m0.regs.fsBase.toBitVec p → (c.m0.dmem.get? p).isSome
  ostkW : c.ostack + 88 ≤ c.stk
  ostkD : c.ostack + 152 ≤ c.D
  extFn : ∀ pc, binPoolExt pc ≠ none → pc ≠ c.F.fn
  num : Mem.loadInt c.m0.dmem numThreadsAddr 8 = some (c.T : Int)
  numApart : ∀ p, InRange numThreadsAddr 8 p →
    ¬ InRange (stackWin c.D c.m0) (c.D + 8) p ∧ ¬ c.F.out 0 c.F.n c.m0 p
  statics : ∀ p, (p = inTaskOf c.m0.regs.fsBase.toBitVec ∨ c.errno c.m0.regs.fsBase.toBitVec p) →
    ¬ poolB p ∧ ¬ InRange numThreadsAddr 8 p
  outRo : ∀ p, c.F.out 0 c.F.n c.m0 p → ¬ c.F.ro c.m0 p

/-! ## The pool's bytes -/

/-- A worker of an idle shape, by its index. -/
theorem IdleP.wkAt {e : Env} {σ : CState} {ws : List WkD} {wk : List Wk} {pub : Nat} {qw : Nat → Nat}
    (h : IdleP e σ ws wk pub qw) {d : WkD} (hd : d ∈ ws) : ∃ (k : Nat) (w : Wk), ws[k]? = some d ∧ wk[k]? = some w := by
  obtain ⟨k, hk, hdk⟩ := List.getElem_of_mem hd
  exact ⟨k, wk[k]'(h.len ▸ hk), by rw [List.getElem?_eq_getElem hk, hdk], List.getElem?_eq_getElem _⟩

/-- An idle worker's thread: its frame pins its initial RSP and `%fs` base. -/
theorem IdleP.frame {e : Env} {σ : CState} {ws : List WkD} {wk : List Wk} {pub : Nat} {qw : Nat → Nat}
    (h : IdleP e σ ws wk pub qw) {d : WkD} (hd : d ∈ ws) :
    ∃ t o, σ.threads d.tid = some t ∧ wDepth e t.pc o ∧ d.sp = rspOf t.cpu + BitVec.ofNat 64 o ∧ d.fs = t.fs := by
  obtain ⟨k, w, hdk, hwk⟩ := h.wkAt hd
  obtain ⟨-, -, -, t, ht, -, -, -, r, hrs, -, -, -, ⟨hfs, o, hdo, hsp⟩, -⟩ := h.wks k d w hdk hwk
  rw [hrs] at hfs hdo hsp
  refine ⟨t, o, ht, hdo, ?_, hfs.symm⟩
  have : rspOf t.cpu = d.sp - BitVec.ofNat 64 o := hsp
  rw [this, BitVec.sub_add_cancel]

/-- **An idle worker's bytes are the pool's.** -/
theorem usesFn_of_idle {e : Env} {σ : CState} {ws : List WkD} {wk : List Wk} {pub : Nat} {qw : Nat → Nat}
    (h : IdleP e σ ws wk pub qw) {d : WkD} (hd : d ∈ ws) {p : BitVec 64} (hp : wRegion e d p) : usesFn e σ p := by
  obtain ⟨t, o, ht, hdo, hsp, hfs⟩ := h.frame hd
  have hne : d.tid ≠ e.i0 := fun he ↦ by
    have := h.nodup
    rw [List.nodup_cons] at this
    exact this.1 (he ▸ List.mem_map.mpr ⟨d, hd, rfl⟩)
  refine .inr (.inr ⟨d.tid, t, o, hne, ht, hdo, ?_⟩)
  rw [← hsp, ← hfs]
  exact hp

/-- **The dispatcher is the main thread.** -/
theorem dispatchPre_main {e : Env} {O : Oracle} (he : EnvOk e O) {F : TaskFamily} {D : Nat} {σ : CState} {i : Nat}
    {t : Thread} (h : DispatchPre (poolM e) F D σ i t) : i = e.i0 := by
  obtain ⟨ws, wk, pub, qw, hI⟩ := h.inv
  refine Classical.byContradiction fun hi ↦ ?_
  by_cases hw : ∃ d ∈ ws, d.tid = i
  · obtain ⟨d, hd, rfl⟩ := hw
    obtain ⟨t', o, ht', hdo, -, -⟩ := hI.frame hd
    rw [h.thread] at ht'
    cases ht'
    exact he.wNotD _ _ hdo h.pc
  · have := h.thread
    rw [hI.none i hi fun d hd e ↦ hw ⟨d, hd, e⟩] at this
    cases this

/-! ## `InvNorm` -/

omit [Host] in
theorem normT_inv {o o' : Option Thread} (h : normT o' = normT o) {t : Thread} (ht : o = some t) :
    ∃ t', o' = some t' ∧ t'.status = t.status ∧ t'.pc = t.pc ∧ t'.fs = t.fs ∧ rspOf t'.cpu = rspOf t.cpu ∧
      ∀ m, t'.view m = t.view m := by
  subst ht
  obtain ⟨d, rfl⟩ := normT_some h
  exact ⟨_, rfl, rfl, rfl, rfl, rfl, fun _ ↦ rfl⟩

theorem idleP_norm {e : Env} {σ σ' : CState} (hm : σ'.mem = σ.mem)
    (ht : ∀ j, normT (σ'.threads j) = normT (σ.threads j)) {ws : List WkD} {wk : List Wk} {pub : Nat}
    {qw : Nat → Nat} (h : IdleP e σ ws wk pub qw) : IdleP e σ' ws wk pub qw := by
  refine
    { len := h.len, nodup := h.nodup, wstk := h.wstk, lock := by rw [hm]; exact h.lock
      pubW := by rw [hm]; exact h.pubW
      sleeping := by rw [hm]; exact h.sleeping
      running := by rw [hm]; exact h.running
      panic := by rw [hm]; exact h.panic
      counter := by rw [hm]; exact h.counter
      num := by rw [hm]; exact h.num
      wmap := by rw [hm]; exact h.wmap
      wapart := h.wapart
      main := ?_, wks := ?_, none := ?_ }
  · obtain ⟨t, h1, h2, h3, h5⟩ := h.main
    obtain ⟨t', h1', h2', -, h4', -⟩ := normT_inv (ht e.i0) h1
    exact ⟨t', h1', h2'.trans h2, by rw [hm, h4']; exact h3, by rw [h4']; exact h5⟩
  · intro k d w hd hw
    obtain ⟨h1, h2, h3, t, ht1, ht2, c, hc, r, hr⟩ := h.wks k d w hd hw
    obtain ⟨t', h1', h2', -, -, -, h6'⟩ := normT_inv (ht d.tid) ht1
    exact ⟨h1, h2, h3, t', h1', h2'.trans ht2, c, hc, r, by rw [hm, h6']; exact hr.1, hr.2⟩
  · intro j hj hd
    exact normT_eq_none (ht j) (h.none j hj hd)

theorem usesFn_norm {e : Env} {σ σ' : CState} (ht : ∀ j, normT (σ'.threads j) = normT (σ.threads j))
    {p : BitVec 64} (h : usesFn e σ p) : usesFn e σ' p := by
  rcases h with h | ⟨t, h1, h2⟩ | ⟨j, t, o, hj, h1, h2, h3⟩
  · exact .inl h
  · obtain ⟨t', h1', -, -, h4', -⟩ := normT_inv (ht e.i0) h1
    exact .inr (.inl ⟨t', h1', h4' ▸ h2⟩)
  · obtain ⟨t', h1', -, h3', h4', h5', -⟩ := normT_inv (ht j) h1
    exact .inr (.inr ⟨j, t', o, hj, h1', h3' ▸ h2, by rw [h4', h5']; exact h3⟩)

/-- **The pool's model reads no thread's carried memory.** -/
theorem invNorm_poolM (e : Env) : InvNorm (poolM e) := by
  intro σ σ' hm _ ht
  refine ⟨fun ⟨ws, wk, pub, qw, h⟩ ↦ ⟨ws, wk, pub, qw, idleP_norm hm ht h⟩, fun p ↦ ?_⟩
  show usesFn e σ' p ↔ usesFn e σ p
  exact ⟨usesFn_norm fun j ↦ (ht j).symm, usesFn_norm ht⟩

/-! ## The threads' local writes -/

/-- **The threads' local writes are the pool code's** (`poolU`) **and no output**: the dispatcher's window and
`IN_TASK`, a worker of the entry's bytes (the pool's), a new worker's (not data memory at the entry). -/
theorem local_writes {c : Ctx} (hc : CtxOk c) {σ0 : CState} {t0 : Thread} (hm0 : c.m0 = dstate σ0 t0)
    (hpre : DispatchPre (poolM c.toEnv) c.F c.D σ0 c.i0 t0) {wk0 : List Wk} {pub0 : Nat} {qw0 : Nat → Nat}
    (hI0 : IdleP c.toEnv σ0 c.ws0 wk0 pub0 qw0) {x : DState} {ps : PS} {a : Aux} {f : Nat → Option Run}
    (h : RelP c x ps a f) :
    ∀ p, (dW c p ∨ ∃ d ∈ a.ws, wW c.toEnv d p) →
      poolU (poolM c.toEnv) c.F c.D σ0 t0 p ∧ ¬ c.F.out 0 c.F.n c.m0 p := by
  have hap := hpre.apart
  rw [← hm0] at hap
  have hU : ∀ p, usesFn c.toEnv σ0 p → poolU (poolM c.toEnv) c.F c.D σ0 t0 p ∧ ¬ c.F.out 0 c.F.n c.m0 p :=
    fun p hp ↦ ⟨⟨.inl hp, fun hr ↦ hap p (.inl (hm0 ▸ hr)) hp⟩, fun ho ↦ hap p (.inr (.inl ho)) hp⟩
  rintro p ((hw | hit | her) | ⟨d, hd, hw⟩)
  · refine ⟨⟨.inr (.inl (hm0 ▸ hw)), fun hr ↦ ?_⟩, fun ho ↦ hc.winApart p ?_ (.inr ho)⟩
    · exact hc.winApart p (hw.mono (Nat.le_add_right _ _)) (.inl (hm0 ▸ hr))
    · exact hw.mono (Nat.le_add_right _ _)
  · exact hU p (.inr (.inl ⟨t0, hpre.thread, .inl (by rw [hit, hm0]; rfl)⟩))
  · exact hU p (.inr (.inl ⟨t0, hpre.thread, .inr (by rw [hm0] at her; exact her)⟩))
  · rcases h.newW d hd with h0 | hn
    · exact hU p (usesFn_of_idle hI0 h0 hw)
    · have hn' := hn p hw
      refine ⟨⟨.inr (.inr (by rw [hm0] at hn'; exact hn')), fun hr ↦ ?_⟩, fun ho ↦ ?_⟩
      · have := hc.roMapped p (hm0 ▸ hr)
        rw [hn'] at this
        cases this
      · have := hc.outMapped p ho
        rw [hn'] at this
        cases this

end

end X86.Conc.Rel
