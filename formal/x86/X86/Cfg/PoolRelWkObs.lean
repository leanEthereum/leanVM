module

public import X86.Cfg.PoolRelWk

/-!
# A worker's stuttering sites: the pickup's job loads

`wk_stutter`: a worker's step at a stuttering site (the protocol state kept, the worker's position moved to a site with
fewer stuttering sites left, no shared word written, nothing moved) keeps the relation, the measure lower by its
second component. `site_wObs39` .. `site_wObs42`: the job loads (directives 39 to 42: the task's function, its data,
the task count, `NUM_THREADS` into r12, r14, r13, rbp), the worker at once at its next site.
-/

namespace X86.Conc.Rel

open Std X86.End X86.Conc.Pool X86.Conc.SitesW X86.Code.F.Stable_parallel_worker_main_b52f9916
open X86.Sym (get64_set64_ne get64_set64_self)

@[expose] public section

theorem code39 : code.drop 39 =
    .instr (.regular .W64 .W64 (.mov (.reg (.low .r12 .W64)) (.regOrMem (.mem (rip0 poolL))))) ::
      code.drop 40 := by rfl

theorem code40 : code.drop 40 =
    .instr (.regular .W64 .W64 (.mov (.reg (.low .r14 .W64)) (.regOrMem (.mem (ripAdd poolL 8))))) ::
      code.drop 41 := by rfl

theorem code41 : code.drop 41 =
    .instr (.regular .W64 .W64 (.mov (.reg (.low .r13 .W64)) (.regOrMem (.mem (ripAdd poolL 16))))) ::
      code.drop 42 := by rfl

theorem code42 : code.drop 42 =
    .instr (.regular .W64 .W64 (.mov (.reg (.low .rbp .W64)) (.regOrMem (.mem (ripAdd poolL 24))))) ::
      code.drop 43 := by rfl

/-- A sum over `0..n` lower where one term is lower and the others equal. -/
theorem sum_range_lt {f g : Nat → Nat} {k : Nat} (he : ∀ i, i ≠ k → f i = g i) (hk : f k < g k) :
    ∀ n, k < n → ((List.range n).map f).sum < ((List.range n).map g).sum := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ n ih =>
    intro h
    rw [List.range_succ, List.map_append, List.map_append, List.sum_append, List.sum_append]
    by_cases hkn : k = n
    · subst hkn
      have : ((List.range k).map f).sum = ((List.range k).map g).sum :=
        congrArg List.sum (List.map_congr_left fun i hi ↦ he i (Nat.ne_of_lt (List.mem_range.mp hi)))
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      omega
    · have := ih (by omega)
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, he n (Ne.symm hkn)]
      omega

variable [Host]

theorem words_qw {c : Ctx} {ps : PS} {a : Aux} {m : DataMem} (h : Words c ps a m) (Q : Nat → Nat) :
    Words c ps { a with qw := Q } m :=
  ⟨h.lock, h.pub, h.sleeping, h.started, h.panic, h.counter, h.running, h.fn, h.data, h.n, h.thr, h.num, h.unpub⟩

omit [Host] in
theorem hold_qw {c : Ctx} {ps : PS} {a : Aux} (h : HoldOk c ps a) (Q : Nat → Nat) : HoldOk c ps { a with qw := Q } :=
  ⟨h.sub, h.pre, h.wk, h.task, h.dtask, h.other⟩

/-- **A worker's stuttering step**: from its site, the protocol state kept, its position `q'` with fewer stuttering
sites left; the new local state `s1` over the same memory at the new site at once. -/
theorem wk_stutter {c : Ctx} (hc : CtxOk c) {U : BitVec 64 → Prop} {x : DState} {ps : PS} {a : Aux}
    {f : Nat → Option Run} (hinv : Inv c.F.n c.T ps) (h : RelP c x ps a f) {k : Nat} {d : WkD} {w : Wk}
    (hd : a.ws[k]? = some d) (hw : ps.ws[k]? = some w) {t : Thread} (ht : x.1.1.threads d.tid = some t)
    (hbj : x.2 d.tid = false) {s1 : MachineState} (hm : s1.data.dmem = x.1.1.mem) {q' : Nat}
    (hlt : stutW w.ph q' < stutW w.ph (a.qw k))
    (hfrs : wFr c.toEnv d (locOf (x.1.1.after d.tid t s1) x.1.2 d.tid { t with cpu := s1.data, pc := s1.pc }))
    (hat : wGoal c d (seenOf a.pub w) w.ph q'
      (locOf (x.1.1.after d.tid t s1) x.1.2 d.tid { t with cpu := s1.data, pc := s1.pc })) :
    PoolStepA c.F c.m0 U x.2 x.1 (x.1.1.after d.tid t s1, x.1.2) ∧
      ∃ m' f', I c ((x.1.1.after d.tid t s1, x.1.2), x.2) m' f' ∧
        ltM m' (μ c.F.n c.T ps, stut c ps a x.2) := by
  have hdm : d ∈ a.ws := List.mem_of_getElem? hd
  have hne := h.wk_ne hdm
  have hσm : (x.1.1.after d.tid t s1).mem = x.1.1.mem := hm
  let a' : Aux := { a with qw := fun k' ↦ if k' = k then q' else a.qw k' }
  refine ⟨poolStepA_quiet (σ' := x.1.1.after d.tid t s1) hm rfl (h.roB hinv h.ghost id) h.ghost.free,
    I_stut hinv (h.site (a' := a') (ps' := ps)
    (σ' := x.1.1.after d.tid t s1) (g' := x.1.2) (t' := { t with cpu := s1.data, pc := s1.pc }) hc hinv ht hbj
    (.inr ⟨d, hdm, rfl, rfl⟩) rfl rfl rfl (fun p hp ↦ absurd (by rw [hσm]) hp) (fun p ↦ by rw [hσm])
    (fun _ _ _ ↦ Iff.rfl) rfl rfl rfl rfl rfl (fun _ ↦ ⟨rfl, rfl⟩) ?_ (by rw [hσm]; exact words_qw h.words _)
    (ghost_same h.ghost rfl (fun p ↦ by rw [hσm]) rfl rfl rfl rfl h.ghost.dirty) (hold_qw h.hold _) h.claimB h.ctrLt
        h.ctr
    (r' := ⟨_, wGoal c d (seenOf a.pub w) w.ph q', wW c.toEnv d, wFr c.toEnv d⟩) rfl hfrs (.done _ hat)
    (fun he ↦ absurd he hne) ?_
    (fun k' d' w'' hd' hdj hw'' hwk p ho ↦ h.wOwn k' d' w'' hd' hw'' hwk p (by rw [hdj]; exact ho))) ?_⟩
  · intro k' d' w'' hd' hdj hw''
    have hk : k' ≠ k := fun e ↦ by subst e; rw [hd] at hd'; cases hd'; exact hdj rfl
    exact ⟨w'', hw'', rfl, rfl, by simp [a', hk]⟩
  · intro k' d' w'' hd' hdj hw''
    have hk := h.idx_unique hd hd' hdj
    subst hk
    rw [hd] at hd'
    cases hd'
    rw [hw] at hw''
    cases hw''
    obtain ⟨t0, ht0, hs0, -⟩ := h.wk _ _ w hd hw
    rw [ht] at ht0
    cases ht0
    exact ⟨hs0, by simp [a'], rfl, rfl⟩
  · unfold stut
    have hb : x.2 d.tid = false := hbj
    have hk : k < ps.ws.length := (List.getElem?_eq_some_iff.mp hw).1
    refine Nat.add_lt_add_left (sum_range_lt (k := k) (fun i hi ↦ ?_) ?_ _ hk) _
    · simp [a', hi]
    · simp [a', hd, hw, hb, hlt]

/-- **The first job load** (directive 39, `movq POOL, %r12`): the task's function, the worker at its next site
(40). -/
theorem site_wObs39 {O : Oracle} {c : Ctx} (he : EnvOk c.toEnv O) (hc : CtxOk c) {U : BitVec 64 → Prop}
    {x : DState} {ps : PS} {a : Aux} {f : Nat → Option Run} (hinv : Inv c.F.n c.T ps) (h : RelP c x ps a f)
    {k : Nat} {d : WkD} {w : Wk} (hd : a.ws[k]? = some d) (hw : ps.ws[k]? = some w) (hph : w.ph = .observe)
    (hq : a.qw k = 39) {r : Run} (hr : f d.tid = some r) (hat : r.at) :
    athreadStepR O c.errno c.F c.m0 U x d.tid fun y ↦ ∃ m' f', I c y m' f' ∧
      ltM m' (μ c.F.n c.T ps, stut c ps a x.2) := by
  obtain ⟨t, ht, hst, hbj, hg⟩ := h.wkSite hd hw hr hat
  rw [hph, hq] at hg
  obtain ⟨hB, hg⟩ := hg
  have hpc : t.pc = Host.addrOf (c.kw + 39) := by
    rcases hg with ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨-, e⟩ <;> first | exact e | cases e
  have hdm : d ∈ a.ws := List.mem_of_getElem? hd
  have hpool : poolPc c.toEnv (Host.addrOf (c.kw + 39)) := .inr (.inl ⟨39, by decide, rfl⟩)
  refine athread_site fun t1 ht1 _ ↦ ?_
  rw [ht] at ht1
  cases ht1
  refine ⟨hbj, hpc ▸ hc.fn _ hpool, hpc ▸ he.noExt _ hpool, ?_⟩
  have hdirty : x.1.2.dirty d.tid = false := by
    cases hdt : x.1.2.dirty d.tid
    · rfl
    · exact absurd (h.ghost.dirty _ hdt).1 (h.wk_ne hdm)
  have hwok := hinv.wok w (List.mem_of_getElem? hw)
  have hpo : ps.d.post = true := (WOk.of_work hwok (by rw [hph]; rfl)).1
  have ha : AddrIs (rip0 poolL) (poolA 0) := by
    unfold poolA
    rw [Int64.add_zero]
    exact addrIs_rip0 poolL
  refine dexec_load ht hpc (at_ he.pw code39) (he.noExt _ hpool) ha
    (fun q hq ↦ accOf_clean hpc (at_ he.pw code39) hdirty
      (h.ghost.pool q (poolB_of (off := 0) (n := 8) hq (by decide))))
    (h.words.fn (.inl (hinv.job hpo))) ?_
  refine wk_stutter hc hinv h hd hw ht hbj rfl (q' := 40) (by rw [hph, hq]; decide) ?_ ?_
  · exact ⟨hB.fs, 72, .inr (.inr (.inr (.inr (.inl ⟨40, by decide, rfl, rfl⟩)))),
      (get64_set64_ne _ _ (by decide)).trans hB.rsp⟩
  · rw [hph]
    refine ⟨⟨(get64_set64_ne _ _ (by decide)).trans hB.rsp, hB.fs, hB.df, hB.inTask,
      (get64_set64_ne _ _ (by decide)).trans hB.r15, (get64_set64_ne _ _ (by decide)).trans hB.rbx⟩,
      .inr (.inr (.inr (.inr (.inl ⟨rfl, rfl, ?_⟩))))⟩
    refine (get64_set64_self t.cpu.regs .r12 _).trans ?_
    rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- **The job load at 40** (`movq POOL+8, %r14`, the job's data): the worker at its next site (41). -/
theorem site_wObs40 {O : Oracle} {c : Ctx} (he : EnvOk c.toEnv O) (hc : CtxOk c) {U : BitVec 64 → Prop}
    {x : DState} {ps : PS} {a : Aux} {f : Nat → Option Run} (hinv : Inv c.F.n c.T ps) (h : RelP c x ps a f)
    {k : Nat} {d : WkD} {w : Wk} (hd : a.ws[k]? = some d) (hw : ps.ws[k]? = some w) (hph : w.ph = .observe)
    (hq : a.qw k = 40) {r : Run} (hr : f d.tid = some r) (hat : r.at) :
    athreadStepR O c.errno c.F c.m0 U x d.tid fun y ↦ ∃ m' f', I c y m' f' ∧
      ltM m' (μ c.F.n c.T ps, stut c ps a x.2) := by
  obtain ⟨t, ht, hst, hbj, hg⟩ := h.wkSite hd hw hr hat
  rw [hph, hq] at hg
  obtain ⟨hB, hg⟩ := hg
  obtain ⟨hpc, h12⟩ : t.pc = Host.addrOf (c.kw + 40) ∧ rq (locOf x.1.1 x.1.2 d.tid t) .r12 = c.F.fn.toBitVec := by
    rcases hg with h0 | h0 | h0 | h0 | h0 | h0 <;>
      first | exact absurd h0.1 (by decide) | exact ⟨h0.2.1, h0.2.2⟩
  have hdm : d ∈ a.ws := List.mem_of_getElem? hd
  have hpool : poolPc c.toEnv (Host.addrOf (c.kw + 40)) := .inr (.inl ⟨40, by decide, rfl⟩)
  refine athread_site fun t1 ht1 _ ↦ ?_
  rw [ht] at ht1
  cases ht1
  refine ⟨hbj, hpc ▸ hc.fn _ hpool, hpc ▸ he.noExt _ hpool, ?_⟩
  have hdirty : x.1.2.dirty d.tid = false := by
    cases hdt : x.1.2.dirty d.tid
    · rfl
    · exact absurd (h.ghost.dirty _ hdt).1 (h.wk_ne hdm)
  have hwok := hinv.wok w (List.mem_of_getElem? hw)
  have hpo : ps.d.post = true := (WOk.of_work hwok (by rw [hph]; rfl)).1
  refine w_load he.pw code40 (he.noExt _ hpool) ht hpc hdirty
    (fun q hq ↦ h.ghost.pool q (poolB_of hq (by decide))) (h.words.data (.inl (hinv.job hpo))) ?_
  refine wk_stutter hc hinv h hd hw ht hbj rfl (q' := 41) (by rw [hph, hq]; decide) ?_ ?_
  · exact ⟨hB.fs, 72, .inr (.inr (.inr (.inr (.inl ⟨41, by decide, rfl, rfl⟩)))),
      (get64_set64_ne _ _ (by decide)).trans hB.rsp⟩
  · rw [hph]
    refine ⟨⟨(get64_set64_ne _ _ (by decide)).trans hB.rsp, hB.fs, hB.df, hB.inTask,
      (get64_set64_ne _ _ (by decide)).trans hB.r15, (get64_set64_ne _ _ (by decide)).trans hB.rbx⟩,
      .inr (.inr (.inr (.inl ⟨rfl, rfl, (get64_set64_ne _ _ (by decide)).trans h12, ?_⟩)))⟩
    refine (get64_set64_self t.cpu.regs .r14 _).trans ?_
    rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- **The job load at 41** (`movq POOL+16, %r13`, the job's task count): the worker at its next site (42). -/
theorem site_wObs41 {O : Oracle} {c : Ctx} (he : EnvOk c.toEnv O) (hc : CtxOk c) {U : BitVec 64 → Prop}
    {x : DState} {ps : PS} {a : Aux} {f : Nat → Option Run} (hinv : Inv c.F.n c.T ps) (h : RelP c x ps a f)
    {k : Nat} {d : WkD} {w : Wk} (hd : a.ws[k]? = some d) (hw : ps.ws[k]? = some w) (hph : w.ph = .observe)
    (hq : a.qw k = 41) {r : Run} (hr : f d.tid = some r) (hat : r.at) :
    athreadStepR O c.errno c.F c.m0 U x d.tid fun y ↦ ∃ m' f', I c y m' f' ∧
      ltM m' (μ c.F.n c.T ps, stut c ps a x.2) := by
  obtain ⟨t, ht, hst, hbj, hg⟩ := h.wkSite hd hw hr hat
  rw [hph, hq] at hg
  obtain ⟨hB, hg⟩ := hg
  obtain ⟨hpc, h12, h14⟩ : t.pc = Host.addrOf (c.kw + 41) ∧
      rq (locOf x.1.1 x.1.2 d.tid t) .r12 = c.F.fn.toBitVec ∧ rq (locOf x.1.1 x.1.2 d.tid t) .r14 = c.F.data := by
    rcases hg with h0 | h0 | h0 | h0 | h0 | h0 <;>
      first | exact absurd h0.1 (by decide) | exact ⟨h0.2.1, h0.2.2⟩
  have hdm : d ∈ a.ws := List.mem_of_getElem? hd
  have hpool : poolPc c.toEnv (Host.addrOf (c.kw + 41)) := .inr (.inl ⟨41, by decide, rfl⟩)
  refine athread_site fun t1 ht1 _ ↦ ?_
  rw [ht] at ht1
  cases ht1
  refine ⟨hbj, hpc ▸ hc.fn _ hpool, hpc ▸ he.noExt _ hpool, ?_⟩
  have hdirty : x.1.2.dirty d.tid = false := by
    cases hdt : x.1.2.dirty d.tid
    · rfl
    · exact absurd (h.ghost.dirty _ hdt).1 (h.wk_ne hdm)
  have hwok := hinv.wok w (List.mem_of_getElem? hw)
  have hpo : ps.d.post = true := (WOk.of_work hwok (by rw [hph]; rfl)).1
  refine w_load he.pw code41 (he.noExt _ hpool) ht hpc hdirty
    (fun q hq ↦ h.ghost.pool q (poolB_of hq (by decide))) (h.words.n (.inl (hinv.job hpo))) ?_
  refine wk_stutter hc hinv h hd hw ht hbj rfl (q' := 42) (by rw [hph, hq]; decide) ?_ ?_
  · exact ⟨hB.fs, 72, .inr (.inr (.inr (.inr (.inl ⟨42, by decide, rfl, rfl⟩)))),
      (get64_set64_ne _ _ (by decide)).trans hB.rsp⟩
  · rw [hph]
    refine ⟨⟨(get64_set64_ne _ _ (by decide)).trans hB.rsp, hB.fs, hB.df, hB.inTask,
      (get64_set64_ne _ _ (by decide)).trans hB.r15, (get64_set64_ne _ _ (by decide)).trans hB.rbx⟩,
      .inr (.inr (.inl ⟨rfl, rfl, (get64_set64_ne _ _ (by decide)).trans h12,
      (get64_set64_ne _ _ (by decide)).trans h14, ?_⟩))⟩
    refine (get64_set64_self t.cpu.regs .r13 _).trans ?_
    rw [BitVec.ofInt_natCast]

/-- **The job load at 42** (`movq POOL+24, %rbp`, the job's thread count): the worker at its next site (43). -/
theorem site_wObs42 {O : Oracle} {c : Ctx} (he : EnvOk c.toEnv O) (hc : CtxOk c) {U : BitVec 64 → Prop}
    {x : DState} {ps : PS} {a : Aux} {f : Nat → Option Run} (hinv : Inv c.F.n c.T ps) (h : RelP c x ps a f)
    {k : Nat} {d : WkD} {w : Wk} (hd : a.ws[k]? = some d) (hw : ps.ws[k]? = some w) (hph : w.ph = .observe)
    (hq : a.qw k = 42) {r : Run} (hr : f d.tid = some r) (hat : r.at) :
    athreadStepR O c.errno c.F c.m0 U x d.tid fun y ↦ ∃ m' f', I c y m' f' ∧
      ltM m' (μ c.F.n c.T ps, stut c ps a x.2) := by
  obtain ⟨t, ht, hst, hbj, hg⟩ := h.wkSite hd hw hr hat
  rw [hph, hq] at hg
  obtain ⟨hB, hg⟩ := hg
  obtain ⟨hpc, h12, h14, h13⟩ : t.pc = Host.addrOf (c.kw + 42) ∧
      rq (locOf x.1.1 x.1.2 d.tid t) .r12 = c.F.fn.toBitVec ∧ rq (locOf x.1.1 x.1.2 d.tid t) .r14 = c.F.data ∧
      rq (locOf x.1.1 x.1.2 d.tid t) .r13 = BitVec.ofNat 64 c.F.n := by
    rcases hg with h0 | h0 | h0 | h0 | h0 | h0 <;>
      first | exact absurd h0.1 (by decide) | exact ⟨h0.2.1, h0.2.2⟩
  have hdm : d ∈ a.ws := List.mem_of_getElem? hd
  have hpool : poolPc c.toEnv (Host.addrOf (c.kw + 42)) := .inr (.inl ⟨42, by decide, rfl⟩)
  refine athread_site fun t1 ht1 _ ↦ ?_
  rw [ht] at ht1
  cases ht1
  refine ⟨hbj, hpc ▸ hc.fn _ hpool, hpc ▸ he.noExt _ hpool, ?_⟩
  have hdirty : x.1.2.dirty d.tid = false := by
    cases hdt : x.1.2.dirty d.tid
    · rfl
    · exact absurd (h.ghost.dirty _ hdt).1 (h.wk_ne hdm)
  have hwok := hinv.wok w (List.mem_of_getElem? hw)
  have hpo : ps.d.post = true := (WOk.of_work hwok (by rw [hph]; rfl)).1
  refine w_load he.pw code42 (he.noExt _ hpool) ht hpc hdirty
    (fun q hq ↦ h.ghost.pool q (poolB_of hq (by decide))) (h.words.thr (.inl (hinv.job hpo))) ?_
  refine wk_stutter hc hinv h hd hw ht hbj rfl (q' := 43) (by rw [hph, hq]; decide) ?_ ?_
  · exact ⟨hB.fs, 72, .inr (.inr (.inr (.inr (.inl ⟨43, by decide, rfl, rfl⟩)))),
      (get64_set64_ne _ _ (by decide)).trans hB.rsp⟩
  · rw [hph]
    refine ⟨⟨(get64_set64_ne _ _ (by decide)).trans hB.rsp, hB.fs, hB.df, hB.inTask,
      (get64_set64_ne _ _ (by decide)).trans hB.r15, (get64_set64_ne _ _ (by decide)).trans hB.rbx⟩,
      .inr (.inl ⟨rfl, rfl, (get64_set64_ne _ _ (by decide)).trans h12,
      (get64_set64_ne _ _ (by decide)).trans h14, (get64_set64_ne _ _ (by decide)).trans h13, ?_⟩)⟩
    refine (get64_set64_self t.cpu.regs .rbp _).trans ?_
    rw [BitVec.ofInt_natCast]; rfl

end

end X86.Conc.Rel
