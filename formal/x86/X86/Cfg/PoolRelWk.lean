module

public import X86.Cfg.PoolRelSiteKit
public import X86.Sym.Lemmas

/-!
# A worker's quiet sites

`wk_quiet`: a worker's action that changes no shared word, moves no byte and keeps it outside its drain (its `seen`,
its sleep and its work kept) keeps the relation, the protocol's rank lower: the loads of `published` at `spin` (16) and
`check` (35). `site_wSpin`, `site_wCheck`: the loads, from `SitesW.w_load`, each with its next segment's run a
hypothesis (`hseg`, stage 3's walk).
-/

namespace X86.Conc.Rel

open Std X86.End X86.Conc.Pool X86.Conc.SitesW X86.Code.F.Stable_parallel_worker_main_b52f9916
open X86.Sym (get64_set64_ne get64_set64_self)

@[expose] public section

theorem code16 : code.drop 16 =
    .instr (.regular .W64 .W32 (.mov (.reg (.low .rcx .W32)) (.regOrMem (.mem (ripAdd poolL 52))))) ::
      code.drop 17 := by rfl

theorem code35 : code.drop 35 =
    .instr (.regular .W64 .W32 (.mov (.reg (.low .rax .W32)) (.regOrMem (.mem (ripAdd poolL 52))))) ::
      code.drop 36 := by rfl

theorem zext_ofInt {n : Nat} (hn : n < 2 ^ 32) :
    (BitVec.ofInt 32 (n : Int)).zeroExtend 64 = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofInt, BitVec.toNat_ofNat]
  omega

theorem wClaim_of_work {p : WPh} (h : p.work = false) : wClaim p = false := by
  cases p <;> simp_all [WPh.work, wClaim]

variable [Host]

/-- A worker is not the main thread. -/
theorem RelP.wk_ne {c : Ctx} {x : DState} {ps : PS} {a : Aux} {f : Nat → Option Run} (h : RelP c x ps a f)
    {d : WkD} (hd : d ∈ a.ws) : d.tid ≠ c.i0 := fun he ↦ by
  have := h.nodup
  rw [List.nodup_cons] at this
  exact this.1 (he ▸ List.mem_map.mpr ⟨d, hd, rfl⟩)

/-- A worker's thread has one index. -/
theorem RelP.idx_unique {c : Ctx} {x : DState} {ps : PS} {a : Aux} {f : Nat → Option Run} (h : RelP c x ps a f)
    {k k' : Nat} {d d' : WkD} (hd : a.ws[k]? = some d) (hd' : a.ws[k']? = some d') (he : d'.tid = d.tid) :
    k' = k := by
  have hn := (List.nodup_cons.mp h.nodup).2
  have h1 : (a.ws.map WkD.tid)[k]? = some d.tid := by rw [List.getElem?_map, hd]; rfl
  have h2 : (a.ws.map WkD.tid)[k']? = some d.tid := by rw [List.getElem?_map, hd']; simp [he]
  have hk : k' < (a.ws.map WkD.tid).length := (List.getElem?_eq_some_iff.mp h2).1
  exact (hn.getElem?_inj hk).mp (h2.trans h1.symm)

/-- **`RelP.site`'s ownership premise for worker `k`** set to `w'`: when `w'` is outside its drain, `w` was too and
the worker gained no byte. -/
theorem RelP.wOwnSet {c : Ctx} {x : DState} {ps : PS} {a : Aux} {f : Nat → Option Run} (h : RelP c x ps a f)
    {k : Nat} {d : WkD} {w w' : Wk} (hd : a.ws[k]? = some d) (hw : ps.ws[k]? = some w) {g' : Ghost}
    (hph : w'.ph.work = false → w.ph.work = false ∧ ∀ p, g'.own p = .thread d.tid → x.1.2.own p = .thread d.tid) :
    ∀ (k' : Nat) (d' : WkD) (w'' : Wk), a.ws[k']? = some d' → d'.tid = d.tid → (ps.ws.set k w')[k']? = some w'' →
      w''.ph.work = false → ∀ p, g'.own p = .thread d.tid → wRegion c.toEnv d' p := by
  intro k' d' w'' hd' hdj hw'' hwk p ho
  obtain rfl := h.idx_unique hd hd' hdj
  rw [hd] at hd'
  cases hd'
  rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hw).1] at hw''
  cases hw''
  obtain ⟨h1, h2⟩ := hph hwk
  exact h.wOwn _ _ w hd hw h1 p (h2 p ho)

/-- **`RelP.site`'s ownership premise for the dispatcher**: no worker is the main thread. -/
theorem RelP.wOwnD {c : Ctx} {x : DState} {ps : PS} {a : Aux} {f : Nat → Option Run} (h : RelP c x ps a f)
    {ps' : PS} {g' : Ghost} : ∀ (k : Nat) (d : WkD) (w' : Wk), a.ws[k]? = some d → d.tid = c.i0 → ps'.ws[k]? = some w' →
      w'.ph.work = false → ∀ p, g'.own p = .thread c.i0 → wRegion c.toEnv d p :=
  fun _ _ _ hd hdj ↦ absurd hdj (h.wk_ne (List.mem_of_getElem? hd))

omit [Host] in
/-- **A step that writes no memory**: its frame. -/
theorem poolStepA_quiet {F : TaskFamily} {m0 : MachineData} {U : BitVec 64 → Prop} {σ σ' : CState} {g : Ghost}
    (hm : σ'.mem = σ.mem) (hlive : σ'.live = σ.live) {b : Nat → Bool} (hro : RoOwnB F m0 b g)
    (hfree : ∀ p, σ.mem.get? p = none → g.own p = .free) : PoolStepA F m0 U b (σ, g) (σ', g) :=
  poolStepA_site (fun p hp ↦ absurd (by rw [hm]) hp) hro hlive (fun p hn ↦ hfree p (hm ▸ hn))

/-- **A worker's quiet action**: from its site, the shared state kept, its control point `w'` outside its drain with
the same `seen` and sleep; the new local state `s1` over the same memory, a run from it to the site of `w'` at
position `q'`. -/
theorem wk_quiet {c : Ctx} (hc : CtxOk c) {x : DState} {ps : PS} {a : Aux} {f : Nat → Option Run}
    (hinv : Inv c.F.n c.T ps) (h : RelP c x ps a f) {k : Nat} {d : WkD} {w w' : Wk} (hd : a.ws[k]? = some d)
    (hw : ps.ws[k]? = some w) {t : Thread} (ht : x.1.1.threads d.tid = some t) (hbj : x.2 d.tid = false)
    (hn : wNext c.F.n ps w w' ps) (hwk : w.ph.work = false) (hwk' : w'.ph.work = false)
    (hs : w'.ph.sleep = w.ph.sleep) (hcur : w'.cur = w.cur) (hst : t.status = .run) (hst' : wStatus w'.ph = .run)
    {s1 : MachineState} (hm : s1.data.dmem = x.1.1.mem) {q' : Nat}
    (hfrs : wFr c.toEnv d (locOf (x.1.1.after d.tid t s1) x.1.2 d.tid { t with cpu := s1.data, pc := s1.pc }))
    (hev : Eventually (lstep c.toEnv) Run.at
      ⟨locOf (x.1.1.after d.tid t s1) x.1.2 d.tid { t with cpu := s1.data, pc := s1.pc },
        wGoal c d (seenOf a.pub w) w'.ph q', wW c.toEnv d, wFr c.toEnv d⟩) {m2 : Nat} :
    ∃ m' f', I c ((x.1.1.after d.tid t s1, x.1.2), x.2) m' f' ∧ ltM m' (μ c.F.n c.T ps, m2) := by
  have hdm : d ∈ a.ws := List.mem_of_getElem? hd
  have hne := h.wk_ne hdm
  have hσm : (x.1.1.after d.tid t s1).mem = x.1.1.mem := hm
  have hcl : wClaim w'.ph = false := wClaim_of_work hwk'
  have hcl0 : wClaim w.ph = false := wClaim_of_work hwk
  have howes : w'.owes = w.owes := by simp [Wk.owes, hcur, hwk, hwk']
  let a' : Aux := { a with qw := fun k' ↦ if k' = k then q' else a.qw k' }
  refine I_act hinv (act_wk hw hn) (h.site (a' := a') (ps' := { ps with ws := ps.ws.set k w' })
    (σ' := x.1.1.after d.tid t s1) (g' := x.1.2) (t' := { t with cpu := s1.data, pc := s1.pc }) hc hinv ht hbj
    (.inr ⟨d, hdm, rfl, rfl⟩) rfl rfl rfl
    (fun p hp ↦ absurd (by rw [hσm]) hp) (fun p ↦ by rw [hσm]) (fun _ _ _ ↦ Iff.rfl) rfl (List.length_set ..) rfl
    rfl rfl (fun _ ↦ ⟨rfl, rfl⟩) ?_ (by rw [hσm]; exact words_wk h.words hw hs howes rfl rfl)
    (ghost_same h.ghost rfl (fun p ↦ by rw [hσm]) rfl rfl rfl rfl h.ghost.dirty) (hold_wk h.hold hw hd hwk hwk' rfl rfl)
    ?_ h.ctrLt ?_ (r' := ⟨_, wGoal c d (seenOf a.pub w) w'.ph q', wW c.toEnv d, wFr c.toEnv d⟩) rfl hfrs hev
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
    refine ⟨by rw [hst]; exact hst'.symm, ?_, rfl, rfl⟩
    simp [a', seenOf, hcur]

/-- **A worker's load at `spin`** (directive 16, `movl published, %ecx`): its run continues to `check` (35) when
`published` moved or the spin is spent, else to `spin (b - 1)` (16), `ecx` the word. -/
theorem site_wSpin {O : Oracle} {c : Ctx} (he : EnvOk c.toEnv O) (hc : CtxOk c) {U : BitVec 64 → Prop}
    {x : DState} {ps : PS} {a : Aux} {f : Nat → Option Run} (hinv : Inv c.F.n c.T ps) (h : RelP c x ps a f)
    {k : Nat} {d : WkD} {w : Wk} {b : Nat} (hd : a.ws[k]? = some d) (hw : ps.ws[k]? = some w) (hph : w.ph = .spin b)
    {r : Run} (hr : f d.tid = some r) (hat : r.at)
    (hseg : ∀ s, wFr c.toEnv d s → s.pc = wA c.toEnv 17 → WBase d (seenOf a.pub w) 0 s →
      rq s .rax = BitVec.ofNat 64 b → b ≤ spinLimit → rq s .rcx = BitVec.ofNat 64 (a.pub % 2 ^ 32) →
      Eventually (lstep c.toEnv) Run.at ⟨s, wGoal c d (seenOf a.pub w)
        (if w.cur = false ∨ b ≤ 1 then .check else .spin (b - 1)) (if w.cur = false ∨ b ≤ 1 then 35 else 16),
        wW c.toEnv d, wFr c.toEnv d⟩) {m2 : Nat} :
    athreadStepR O c.errno c.F c.m0 U x d.tid fun y ↦ ∃ m' f', I c y m' f' ∧ ltM m' (μ c.F.n c.T ps, m2) := by
  obtain ⟨t, ht, hst, hbj, hg⟩ := h.wkSite hd hw hr hat
  rw [hph] at hg hst
  obtain ⟨hpc, hB, hax, hbl⟩ := hg
  have hdm : d ∈ a.ws := List.mem_of_getElem? hd
  have hpool : poolPc c.toEnv (Host.addrOf (c.kw + 16)) := .inr (.inl ⟨16, by decide, rfl⟩)
  refine athread_site fun t1 ht1 _ ↦ ?_
  rw [ht] at ht1
  cases ht1
  have hpc' : t.pc = Host.addrOf (c.kw + 16) := hpc
  refine ⟨hbj, hpc' ▸ hc.fn _ hpool, hpc' ▸ he.noExt _ hpool, ?_⟩
  have hdirty : x.1.2.dirty d.tid = false := by
    cases hdt : x.1.2.dirty d.tid
    · rfl
    · exact absurd (h.ghost.dirty _ hdt).1 (h.wk_ne hdm)
  refine w_load he.pw code16 (he.noExt _ hpool) ht hpc' hdirty
    (fun q hq ↦ h.ghost.pool q (poolB_of hq (by decide))) h.words.pub ⟨poolStepA_quiet rfl rfl (h.roB hinv h.ghost id)
      h.ghost.free, ?_⟩
  have hv : a.pub % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hb1 : 1 ≤ b := (hinv.wok w (List.mem_of_getElem? hw)).spin b hph
  refine wk_quiet hc hinv h hd hw ht hbj (w' := ⟨if w.cur = false ∨ b ≤ 1 then .check else .spin (b - 1), w.cur⟩)
    (by simp [wNext, hph]) (by rw [hph]; rfl) (by split <;> rfl) (by rw [hph]; split <;> rfl) rfl
    (by rw [hst]; rfl) (by split <;> rfl) rfl ?_ (hseg _ ?_ rfl ?_ ?_ hbl ?_)
  · exact ⟨hB.fs, 72, .inr (.inr (.inr (.inr (.inl ⟨17, by decide, rfl, rfl⟩)))),
      (get64_set64_ne _ _ (by decide)).trans hB.rsp⟩
  · exact ⟨hB.fs, 72, .inr (.inr (.inr (.inr (.inl ⟨17, by decide, rfl, rfl⟩)))),
      (get64_set64_ne _ _ (by decide)).trans hB.rsp⟩
  · exact ⟨(get64_set64_ne _ _ (by decide)).trans hB.rsp, hB.fs, hB.df, hB.inTask,
      (get64_set64_ne _ _ (by decide)).trans hB.r15, (get64_set64_ne _ _ (by decide)).trans hB.rbx⟩
  · exact (get64_set64_ne _ _ (by decide)).trans hax
  · refine (get64_set64_self t.cpu.regs .rcx _).trans ?_
    exact zext_ofInt hv

/-- **A worker's load at `check`** (directive 35, `movl published, %eax`): its run continues to `inc` (25) when
`published` is its `seen`, else to `pickup` (38), `eax` the word. -/
theorem site_wCheck {O : Oracle} {c : Ctx} (he : EnvOk c.toEnv O) (hc : CtxOk c) {U : BitVec 64 → Prop}
    {x : DState} {ps : PS} {a : Aux} {f : Nat → Option Run} (hinv : Inv c.F.n c.T ps) (h : RelP c x ps a f)
    {k : Nat} {d : WkD} {w : Wk} (hd : a.ws[k]? = some d) (hw : ps.ws[k]? = some w) (hph : w.ph = .check)
    {r : Run} (hr : f d.tid = some r) (hat : r.at)
    (hseg : ∀ s, wFr c.toEnv d s → s.pc = wA c.toEnv 36 → WBase d (seenOf a.pub w) 0 s →
      rq s .rax = BitVec.ofNat 64 (a.pub % 2 ^ 32) →
      Eventually (lstep c.toEnv) Run.at ⟨s, wGoal c d (seenOf a.pub w) (if w.cur then .inc else .pickup)
        (if w.cur then 25 else 38), wW c.toEnv d, wFr c.toEnv d⟩) {m2 : Nat} :
    athreadStepR O c.errno c.F c.m0 U x d.tid fun y ↦ ∃ m' f', I c y m' f' ∧ ltM m' (μ c.F.n c.T ps, m2) := by
  obtain ⟨t, ht, hst, hbj, hg⟩ := h.wkSite hd hw hr hat
  rw [hph] at hg hst
  obtain ⟨hpc, hB⟩ := hg
  have hdm : d ∈ a.ws := List.mem_of_getElem? hd
  have hpool : poolPc c.toEnv (Host.addrOf (c.kw + 35)) := .inr (.inl ⟨35, by decide, rfl⟩)
  refine athread_site fun t1 ht1 _ ↦ ?_
  rw [ht] at ht1
  cases ht1
  have hpc' : t.pc = Host.addrOf (c.kw + 35) := hpc
  refine ⟨hbj, hpc' ▸ hc.fn _ hpool, hpc' ▸ he.noExt _ hpool, ?_⟩
  have hdirty : x.1.2.dirty d.tid = false := by
    cases hdt : x.1.2.dirty d.tid
    · rfl
    · exact absurd (h.ghost.dirty _ hdt).1 (h.wk_ne hdm)
  refine w_load he.pw code35 (he.noExt _ hpool) ht hpc' hdirty
    (fun q hq ↦ h.ghost.pool q (poolB_of hq (by decide))) h.words.pub ⟨poolStepA_quiet rfl rfl (h.roB hinv h.ghost id)
      h.ghost.free, ?_⟩
  have hv : a.pub % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  refine wk_quiet hc hinv h hd hw ht hbj (w' := ⟨if w.cur then .inc else .pickup, w.cur⟩)
    (by simp [wNext, hph]) (by rw [hph]; rfl) (by split <;> rfl) (by rw [hph]; split <;> rfl) rfl
    (by rw [hst]; rfl) (by split <;> rfl) rfl ?_ (hseg _ ?_ rfl ?_ ?_)
  · exact ⟨hB.fs, 72, .inr (.inr (.inr (.inr (.inl ⟨36, by decide, rfl, rfl⟩)))),
      (get64_set64_ne _ _ (by decide)).trans hB.rsp⟩
  · exact ⟨hB.fs, 72, .inr (.inr (.inr (.inr (.inl ⟨36, by decide, rfl, rfl⟩)))),
      (get64_set64_ne _ _ (by decide)).trans hB.rsp⟩
  · exact ⟨(get64_set64_ne _ _ (by decide)).trans hB.rsp, hB.fs, hB.df, hB.inTask,
      (get64_set64_ne _ _ (by decide)).trans hB.r15, (get64_set64_ne _ _ (by decide)).trans hB.rbx⟩
  · refine (get64_set64_self t.cpu.regs .rax _).trans ?_
    exact zext_ofInt hv

end

end X86.Conc.Rel
