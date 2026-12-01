module

public import X86.Cfg.PoolRelWk

/-!
# A worker's pickup: `seen = published`

`hold_wk2`, `wk_quiet2`: `PoolRelWk`'s `hold_wk` and `wk_quiet` for an action that may enter the drain (no task
pending after it, no claim) and may change the worker's `seen` (its run's site reads the new one). `site_wPickup`
(directive 38, `movl published, %ebx`): `pickup` to `observe`, the worker current, at once at its next site (39).
-/

namespace X86.Conc.Rel

open Std X86.End X86.Conc.Pool X86.Conc.SitesW X86.Code.F.Stable_parallel_worker_main_b52f9916
open X86.Sym (get64_set64_ne get64_set64_self)

@[expose] public section

theorem code38 : code.drop 38 =
    .instr (.regular .W64 .W32 (.mov (.reg (.low .rbx .W32)) (.regOrMem (.mem (ripAdd poolL 52))))) ::
      code.drop 39 := by rfl

/-- **The held ranges** after a worker's action from outside its drain to no pending task. -/
theorem hold_wk2 {c : Ctx} {ps : PS} {a a' : Aux} (h : HoldOk c ps a) {k : Nat} {w w' : Wk} {d : WkD}
    (hw : ps.ws[k]? = some w) (hd : a.ws[k]? = some d) (hwk : w.ph.work = false) (htk : w'.ph.task? = none)
    (hhold : a'.hold = a.hold) (hws : a'.ws = a.ws) : HoldOk c { ps with ws := ps.ws.set k w' } a' := by
  have ht : w'.ph.task? = w.ph.task? := by rw [WPh.task?_none_of_work hwk, htk]
  have hpend : Pool.pend { ps with ws := ps.ws.set k w' } = Pool.pend ps := by
    unfold Pool.pend
    exact congrArg _ (filterMap_set hw ht)
  have hnil : a.hold d.tid = [] := by
    refine Classical.byContradiction fun hne ↦ ?_
    rw [h.wk k d w hd hw hne] at hwk
    cases hwk
  refine
    { sub := fun j r hr ↦ by rw [hpend]; exact h.sub j r (hhold ▸ hr)
      pre := fun hp j ↦ by rw [hhold]; exact h.pre hp j
      wk := fun k' d' w'' hd' hw'' hne ↦ ?_
      task := fun k' d' w'' s e hd' hw'' hph ↦ ?_
      dtask := fun s e hs ↦ by rw [hhold]; exact h.dtask s e hs
      other := fun j hj hn ↦ by rw [hhold]; exact h.other j hj (hws ▸ hn) }
  · rw [hws] at hd'
    rw [hhold] at hne
    by_cases hk : k' = k
    · subst hk
      rw [hd] at hd'
      cases hd'
      exact absurd hnil hne
    · rw [getElem?_set_ne' hk] at hw''
      exact h.wk k' d' w'' hd' hw'' hne
  · rw [hws] at hd'
    rw [hhold]
    by_cases hk : k' = k
    · subst hk
      rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hw).1] at hw''
      cases hw''
      rw [hph] at htk
      cases htk
    · rw [getElem?_set_ne' hk] at hw''
      exact h.task k' d' w'' s e hd' hw'' hph

variable [Host]

/-- **A worker's quiet action**, the general form: from its site outside its drain, the shared state kept, its
control point `w'` with no pending task nor claim, `sleeping` and `running` kept; the new local state `s1` over the
same memory, a run from it to the site of `w'` (with `w'`'s `seen`) at position `q'`. -/
theorem wk_quiet2 {c : Ctx} (hc : CtxOk c) {x : DState} {ps : PS} {a : Aux} {f : Nat → Option Run}
    (hinv : Inv c.F.n c.T ps) (h : RelP c x ps a f) {k : Nat} {d : WkD} {w w' : Wk} (hd : a.ws[k]? = some d)
    (hw : ps.ws[k]? = some w) {t : Thread} (ht : x.1.1.threads d.tid = some t) (hbj : x.2 d.tid = false)
    (hn : wNext c.F.n ps w w' ps) (hwk : w.ph.work = false) (htk : w'.ph.task? = none)
    (hcl : wClaim w'.ph = false) (hs : w'.ph.sleep = w.ph.sleep) (howes : w'.owes = w.owes) (hst : t.status = .run)
    (hst' : wStatus w'.ph = .run) {s1 : MachineState} (hm : s1.data.dmem = x.1.1.mem) {q' : Nat}
    (hfrs : wFr c.toEnv d (locOf (x.1.1.after d.tid t s1) x.1.2 d.tid { t with cpu := s1.data, pc := s1.pc }))
    (hev : Eventually (lstep c.toEnv) Run.at
      ⟨locOf (x.1.1.after d.tid t s1) x.1.2 d.tid { t with cpu := s1.data, pc := s1.pc },
        wGoal c d (seenOf a.pub w') w'.ph q', wW c.toEnv d, wFr c.toEnv d⟩) {m2 : Nat} :
    ∃ m' f', I c ((x.1.1.after d.tid t s1, x.1.2), x.2) m' f' ∧ ltM m' (μ c.F.n c.T ps, m2) := by
  have hdm : d ∈ a.ws := List.mem_of_getElem? hd
  have hne := h.wk_ne hdm
  have hσm : (x.1.1.after d.tid t s1).mem = x.1.1.mem := hm
  have hcl0 : wClaim w.ph = false := wClaim_of_work hwk
  let a' : Aux := { a with qw := fun k' ↦ if k' = k then q' else a.qw k' }
  refine I_act hinv (act_wk hw hn) (h.site (a' := a') (ps' := { ps with ws := ps.ws.set k w' })
    (σ' := x.1.1.after d.tid t s1) (g' := x.1.2) (t' := { t with cpu := s1.data, pc := s1.pc }) hc hinv ht hbj
    (.inr ⟨d, hdm, rfl, rfl⟩) rfl rfl rfl
    (fun p hp ↦ absurd (by rw [hσm]) hp) (fun p ↦ by rw [hσm]) (fun _ _ _ ↦ Iff.rfl) rfl (List.length_set ..) rfl
    rfl rfl (fun _ ↦ ⟨rfl, rfl⟩) ?_ (by rw [hσm]; exact words_wk h.words hw hs howes rfl rfl)
    (ghost_same h.ghost rfl (fun p ↦ by rw [hσm]) rfl rfl rfl rfl h.ghost.dirty) (hold_wk2 h.hold hw hd hwk htk rfl rfl)
    ?_ h.ctrLt ?_ (r' := ⟨_, wGoal c d (seenOf a.pub w') w'.ph q', wW c.toEnv d, wFr c.toEnv d⟩) rfl hfrs hev
    (fun he ↦ absurd he hne) ?_ (h.wOwnSet hd hw fun _ ↦ ⟨hwk, fun _ ↦ id⟩))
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
    exact ⟨by rw [hst]; exact hst'.symm, by simp [a'], rfl, rfl⟩

/-- **The pickup** (directive 38, `movl published, %ebx`): the worker's `seen` is `published`, its control point
`observe`, at once at its next site (39, the first job load). -/
theorem site_wPickup {O : Oracle} {c : Ctx} (he : EnvOk c.toEnv O) (hc : CtxOk c) {U : BitVec 64 → Prop}
    {x : DState} {ps : PS} {a : Aux} {f : Nat → Option Run} (hinv : Inv c.F.n c.T ps) (h : RelP c x ps a f)
    {k : Nat} {d : WkD} {w : Wk} (hd : a.ws[k]? = some d) (hw : ps.ws[k]? = some w) (hph : w.ph = .pickup)
    {r : Run} (hr : f d.tid = some r) (hat : r.at) {m2 : Nat} :
    athreadStepR O c.errno c.F c.m0 U x d.tid fun y ↦ ∃ m' f', I c y m' f' ∧ ltM m' (μ c.F.n c.T ps, m2) := by
  obtain ⟨t, ht, hst, hbj, hg⟩ := h.wkSite hd hw hr hat
  rw [hph] at hg hst
  obtain ⟨hpc, hB⟩ := hg
  have hdm : d ∈ a.ws := List.mem_of_getElem? hd
  have hpool : poolPc c.toEnv (Host.addrOf (c.kw + 38)) := .inr (.inl ⟨38, by decide, rfl⟩)
  refine athread_site fun t1 ht1 _ ↦ ?_
  rw [ht] at ht1
  cases ht1
  have hpc' : t.pc = Host.addrOf (c.kw + 38) := hpc
  refine ⟨hbj, hpc' ▸ hc.fn _ hpool, hpc' ▸ he.noExt _ hpool, ?_⟩
  have hdirty : x.1.2.dirty d.tid = false := by
    cases hdt : x.1.2.dirty d.tid
    · rfl
    · exact absurd (h.ghost.dirty _ hdt).1 (h.wk_ne hdm)
  refine w_load he.pw code38 (he.noExt _ hpool) ht hpc' hdirty
    (fun q hq ↦ h.ghost.pool q (poolB_of hq (by decide))) h.words.pub ⟨poolStepA_quiet rfl rfl (h.roB hinv h.ghost id)
      h.ghost.free, ?_⟩
  have hv : a.pub % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hcur : w.cur = false := by
    rcases (hinv.wok w (List.mem_of_getElem? hw)).cls with ⟨-, hi | ⟨-, hi⟩⟩ | ⟨-, hc0, -⟩
    · rw [hph] at hi; cases hi
    · rw [hph] at hi; cases hi
    · exact hc0
  refine wk_quiet2 hc hinv h hd hw ht hbj (w' := ⟨.observe, true⟩) (q' := 39) (by simp [wNext, hph])
    (by rw [hph]; rfl) rfl rfl (by rw [hph]; rfl) (by simp [Wk.owes, hcur, hph, WPh.work]) (by rw [hst]; rfl) rfl
    rfl ?_ ?_
  · exact ⟨hB.fs, 72, .inr (.inr (.inr (.inr (.inl ⟨39, by decide, rfl, rfl⟩)))),
      (get64_set64_ne _ _ (by decide)).trans hB.rsp⟩
  · refine .done _ ⟨⟨(get64_set64_ne _ _ (by decide)).trans hB.rsp, hB.fs, hB.df, hB.inTask,
      (get64_set64_ne _ _ (by decide)).trans hB.r15, (get64_set64_self t.cpu.regs .rbx _).trans ?_⟩,
      .inr (.inr (.inr (.inr (.inr ⟨rfl, rfl⟩))))⟩
    rw [zext_ofInt hv]
    simp [seenOf]

end

end X86.Conc.Rel
