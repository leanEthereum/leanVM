module

public import X86.Cfg.PoolRelDLoad2

/-!
# The dispatcher's entry and its load of `started`

`RelP.dstut`: a dispatcher's step writing nothing that keeps its control point (a stuttering site), its position
`q'` new with the same `publish` stores done. `site_dEntry` (14, the load of `NUM_THREADS`, an input): to the inline
task (`T <= 1` or `n <= 1`) or to the lock. `site_dStarted` (34, `movzbl started`): in `spawn` to the first attr call
(52), in `publish` to the job's first store (90).
-/

namespace X86.Conc.Rel

open Std X86.End X86.Conc.Pool X86.Conc.SitesW X86.Conc.SitesD X86.Code.F.Stable_parallel_dispatch_b14088d6
open X86.Sym (get64_set64_ne get64_set64_self)

@[expose] public section

theorem dcode14 : code.drop 14 =
    .instr (.regular .W64 .W64 (.mov (.reg (.low .r15 .W64)) (.regOrMem (.mem (rip0 numThreadsLabel))))) ::
      code.drop 15 := by rfl

theorem dcode34 : code.drop 34 =
    .instr (.regular .W64 .W32 (.movzx (w' := .W8) (.reg (.low .rax .W32)) (.mem (ripAdd poolL 64)))) ::
      code.drop 35 := by rfl

theorem ite_iff {α : Sort _} {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) (u v : α) :
    (if P then u else v) = (if Q then u else v) := by
  by_cases hp : P
  · have hq := h.mp hp
    simp [hp, hq]
  · have hq : ¬ Q := fun hq ↦ hp (h.mpr hq)
    simp [hp, hq]

variable [Host]

/-- **A dispatcher's stuttering step writing nothing**: its control point kept, its position `q'`. -/
theorem RelP.dstut {c : Ctx} (hc : CtxOk c) {x : DState} {ps : PS} {a : Aux} {f : Nat → Option Run}
    (hinv : Inv c.F.n c.T ps) (h : RelP c x ps a f) {t : Thread} (ht : x.1.1.threads c.i0 = some t)
    (hbj : x.2 c.i0 = false) {q' : Nat} (hq' : q' ≠ 34)
    (hwq : ∀ q, 90 ≤ q → ((ps.d = .publish ∧ q < q') ↔ (ps.d = .publish ∧ q < a.qd)))
    {s1 : MachineState} (hm : s1.data.dmem = x.1.1.mem)
    (hev : Eventually (lstep c.toEnv) Run.at
      ⟨locOf (x.1.1.after c.i0 t s1) x.1.2 c.i0 { t with cpu := s1.data, pc := s1.pc }, dGoal c ps.d q', dW c,
        fun _ ↦ True⟩) :
    RelP c ((x.1.1.after c.i0 t s1, x.1.2), x.2) ps { a with qd := q' }
      (upd f c.i0 (some ⟨locOf (x.1.1.after c.i0 t s1) x.1.2 c.i0 { t with cpu := s1.data, pc := s1.pc },
        dGoal c ps.d q', dW c, fun _ ↦ True⟩)) := by
  have hσm : (x.1.1.after c.i0 t s1).mem = x.1.1.mem := hm
  have hw := h.words
  obtain ⟨t0, ht0, hs0, -⟩ := h.disp
  rw [ht] at ht0
  cases ht0
  refine h.dstep hc hinv ht hbj (t' := { t with cpu := s1.data, pc := s1.pc }) rfl rfl rfl
    (fun p hp ↦ absurd (by rw [hσm]) hp) (fun p ↦ by rw [hσm]) (fun _ _ _ ↦ Iff.rfl) rfl rfl rfl rfl rfl rfl rfl
    (by
      rw [hσm]
      exact
        { hw with
          counter := by
            show wordIs _ 32 8 (if ps.d = .publish ∧ 94 < q' then 0 else ps.counter)
            rw [ite_iff (hwq 94 (by decide))]; exact hw.counter
          running := by
            show wordIs _ 60 4 (if ps.d = .publish ∧ 96 < q' then c.T - 1 else ps.running)
            rw [ite_iff (hwq 96 (by decide))]; exact hw.running
          fn := fun e ↦ hw.fn (e.imp id fun e ↦ (hwq 90 (by decide)).mp e)
          data := fun e ↦ hw.data (e.imp id fun e ↦ (hwq 91 (by decide)).mp e)
          n := fun e ↦ hw.n (e.imp id fun e ↦ (hwq 92 (by decide)).mp e)
          thr := fun e ↦ hw.thr (e.imp id fun e ↦ (hwq 93 (by decide)).mp e) })
    (ghost_same h.ghost rfl (fun p ↦ by rw [hσm]) rfl rfl rfl rfl fun j hj ↦
      ⟨(h.ghost.dirty j hj).1, (h.ghost.dirty j hj).2.1, hq'⟩)
    ⟨h.hold.sub, h.hold.pre, h.hold.wk, h.hold.task, h.hold.dtask, h.hold.other⟩ h.claimB h.ctrLt
    h.ctr hs0 hev

/-- **The dispatcher's entry** (directive 14, `movq NUM_THREADS, %r15`): to the inline task when `T <= 1` or
`n <= 1` (its entry at `F.fn` from the call at 26, or 197 when `n = 0`), else to the lock (31). -/
theorem site_dEntry {O : Oracle} {c : Ctx} (he : EnvOk c.toEnv O) (hc : CtxOk c) {U : BitVec 64 → Prop}
    {x : DState} {ps : PS} {a : Aux} {f : Nat → Option Run} (hinv : Inv c.F.n c.T ps) (h : RelP c x ps a f)
    (hph : ps.d = .entry) {r : Run} (hr : f c.i0 = some r) (hat : r.at)
    (hseg : ∀ s, dMap c s → s.pc = dA c.toEnv 15 → DBase c 0 1 s → rq s .rbx = c.F.fn.toBitVec → rq s .r13 = c.F.data →
      rq s .r14 = BitVec.ofNat 64 c.F.n → rq s .rdi = BitVec.ofNat 64 c.F.n → rq s .r15 = BitVec.ofNat 64 c.T →
      Eventually (lstep c.toEnv) Run.at ⟨s, dGoal c (if c.T ≤ 1 ∨ c.F.n ≤ 1 then .inlineTask else .lockAcq)
        (if c.T ≤ 1 ∨ c.F.n ≤ 1 then (if c.F.n = 0 then 197 else 26) else 31), dW c, fun _ ↦ True⟩) {m2 : Nat} :
    athreadStepR O c.errno c.F c.m0 U x c.i0 fun y ↦ ∃ m' f', I c y m' f' ∧ ltM m' (μ c.F.n c.T ps, m2) := by
  obtain ⟨t, ht, hst, hbj, hg⟩ := h.dSite hr hat
  rw [hph] at hg hst
  obtain ⟨hpc, hB, h1, h2, h3, h4⟩ := hg
  have hpool : poolPc c.toEnv (Host.addrOf (c.kd + 14)) := .inl ⟨14, by decide, rfl⟩
  refine athread_site fun t1 ht1 _ ↦ ?_
  rw [ht] at ht1
  cases ht1
  have hpc' : t.pc = Host.addrOf (c.kd + 14) := hpc
  refine ⟨hbj, hpc' ▸ hc.fn _ hpool, hpc' ▸ he.noExt _ hpool, ?_⟩
  refine dexec_load ht hpc' (at_ he.pd dcode14) (he.noExt _ hpool) (addrIs_rip0 _)
    (fun q hq ↦ .inr (.inl (h.ghost.num q hq))) h.words.num ⟨poolStepA_quiet rfl rfl (h.roB hinv h.ghost id)
        h.ghost.free, ?_⟩
  refine I_act hinv (i := .disp) (ps' := { ps with d := if c.T ≤ 1 ∨ c.F.n ≤ 1 then .inlineTask else .lockAcq })
    (by show dNext _ _ _ _; unfold dNext; rw [hph])
    (h.dquiet hc hinv ht hbj (q' := if c.T ≤ 1 ∨ c.F.n ≤ 1 then (if c.F.n = 0 then 197 else 26) else 31)
      (by rw [hph]; split <;> rfl) (by rw [hph]; split <;> rfl) (by rw [hph]; decide) (by split <;> decide)
          (by rw [hph]; rfl) (by split <;> rfl)
      (fun b hb ↦ by split at hb <;> cases hb) (fun hp ↦ by split at hp <;> cases hp)
      (by rw [hst, dStatus_run (by decide), dStatus_run (by split <;> decide)]) rfl ?_)
  exact hseg _ (h.dMapE hc rfl _) rfl
      ⟨(get64_set64_ne _ _ (by decide)).trans hB.rsp, hB.saved, hB.ret, hB.fs, hB.df, hB.inTask⟩
    ((get64_set64_ne _ _ (by decide)).trans h1) ((get64_set64_ne _ _ (by decide)).trans h2)
    ((get64_set64_ne _ _ (by decide)).trans h3) ((get64_set64_ne _ _ (by decide)).trans h4)
    ((get64_set64_self _ .r15 _).trans (by rw [BitVec.ofInt_natCast]))

/-- **The load of `started`** (directive 34, `movzbl started, %eax`), a stuttering site: in `spawn k` (`started`
clear, `k + 1 = T`) to the first attr call (52), or to the loop's `decq` (44) when `k = 0`; in `publish` (`started`
set) to the job's first store (90). -/
theorem site_dStarted {O : Oracle} {c : Ctx} (he : EnvOk c.toEnv O) (hc : CtxOk c) {U : BitVec 64 → Prop}
    {x : DState} {ps : PS} {a : Aux} {f : Nat → Option Run} (hinv : Inv c.F.n c.T ps) (h : RelP c x ps a f)
    (hph : (∃ k, ps.d = .spawn k) ∨ ps.d = .publish) (hq : a.qd = 34) {r : Run} (hr : f c.i0 = some r)
    (hat : r.at)
    (hseg : ∀ s, dMap c s → s.pc = dA c.toEnv 35 → DBase c 0 1 s → dJob c false s →
      (∀ k, ps.d = .spawn k → k + 1 = c.T) →
      rq s .rax = BitVec.ofNat 64 (if ps.started then 1 else 0) →
      Eventually (lstep c.toEnv) Run.at ⟨s, dGoal c ps.d
        (if ps.started then 90 else if ps.d = .spawn 0 then 44 else 52), dW c, fun _ ↦ True⟩) :
    athreadStepR O c.errno c.F c.m0 U x c.i0 fun y ↦ ∃ m' f', I c y m' f' ∧
      ltM m' (μ c.F.n c.T ps, stut c ps a x.2) := by
  obtain ⟨t, ht, hst, hbj, hg⟩ := h.dSite hr hat
  obtain ⟨hpc, hB, hJ, hkT⟩ : t.pc = Host.addrOf (c.kd + 34) ∧ DBase c 0 1 (locOf x.1.1 x.1.2 c.i0 t) ∧
      dJob c false (locOf x.1.1 x.1.2 c.i0 t) ∧ (∀ k, ps.d = .spawn k → k + 1 = c.T) := by
    rcases hph with ⟨k, hk⟩ | hk <;> rw [hk, hq] at hg
    · rcases hg with ⟨-, hkt, h1, h2, h3⟩ | ⟨e, -⟩ | ⟨-, e, -⟩ | ⟨-, e, -⟩ | ⟨-, e, -⟩ | ⟨-, e, -⟩
      · exact ⟨h1, h2, h3, fun k' hk' ↦ by rw [hk] at hk'; cases hk'; exact hkt⟩
      all_goals exact absurd e (by decide)
    · obtain ⟨h2, h3, ⟨-, h1⟩ | ⟨e, -⟩ | ⟨e, -⟩⟩ := hg
      · exact ⟨h1, h2, h3, fun k' hk' ↦ by rw [hk] at hk'; cases hk'⟩
      · simp at e
      · exact absurd e (by decide)
  have hpool : poolPc c.toEnv (Host.addrOf (c.kd + 34)) := .inl ⟨34, by decide, rfl⟩
  refine athread_site fun t1 ht1 _ ↦ ?_
  rw [ht] at ht1
  cases ht1
  refine ⟨hbj, hpc ▸ hc.fn _ hpool, hpc ▸ he.noExt _ hpool, ?_⟩
  have hdirty : x.1.2.dirty c.i0 = false := by
    cases hdt : x.1.2.dirty c.i0
    · rfl
    · exact absurd hq (h.ghost.dirty _ hdt).2.2
  refine dexec_loadZx ht hpc (at_ he.pd dcode34) (he.noExt _ hpool) (addrIs_pool 64)
    (fun q hq ↦ accOf_clean hpc (at_ he.pd dcode34) hdirty (h.ghost.pool q (poolB_of hq (by decide))))
    h.words.started ⟨poolStepA_quiet rfl rfl (h.roB hinv h.ghost id) h.ghost.free, ?_⟩
  have hspub : ps.started = true ↔ ps.d = .publish := by
    rcases hph with ⟨k, hk⟩ | hk
    · rw [(hinv.spawn k hk).1, hk]; simp
    · rw [hinv.stPost (.inl hk), hk]; simp
  refine I_stut hinv (h.dstut hc hinv ht hbj
    (q' := if ps.started then 90 else if ps.d = .spawn 0 then 44 else 52) (by split <;> (try split) <;> decide)
    (fun q hq9 ↦ ?_) rfl (hseg _ (h.dMapE hc rfl _) rfl
      ⟨(get64_set64_ne _ _ (by decide)).trans hB.rsp, hB.saved, hB.ret, hB.fs, hB.df,
      hB.inTask⟩ ⟨(get64_set64_ne _ _ (by decide)).trans hJ.1, (get64_set64_ne _ _ (by decide)).trans hJ.2.1,
      (get64_set64_ne _ _ (by decide)).trans hJ.2.2.1, (get64_set64_ne _ _ (by decide)).trans hJ.2.2.2⟩ hkT ?_)) ?_
  · rw [hq]
    constructor <;> rintro ⟨e, hlt⟩ <;> refine ⟨e, ?_⟩
    · have : ps.started = true := hspub.mpr e
      simp only [this, ite_true] at hlt
      omega
    · omega
  · refine (get64_set64_self _ .rax _).trans ?_
    cases ps.started <;> rfl
  · unfold stut
    have hb : x.2 c.i0 = false := hbj
    simp only [hb, hq]
    refine Nat.add_lt_add_right ?_ _
    rcases hph with ⟨k, hk⟩ | hk
    · have hs : ps.started = false := (hinv.spawn k hk).1
      rw [hk, hs]
      unfold stutD
      by_cases k0 : k = 0
      · subst k0; simp
      · simp [k0]
    · rw [hk, hinv.stPost (.inl hk)]
      decide

end

end X86.Conc.Rel
