module

public import X86.Cfg.PoolRunKit
public import X86.Cfg.PoolRelCtx

/-!
# The pool's composition: the relation at `dispatch`'s entry

`entry_I`: at `dispatch`'s entry (`DispatchPre`), with an idle pool (`IdleP`, the workers `c.ws0`) and the entry
ghost's owners (`EntryOwn`), the relation holds with the protocol at `entry` (`entryPS`: nothing done, the workers
as `IdleP` has them), the dispatcher's run from its entry to the load of `NUM_THREADS` (`PoolSegs.dStart`), each
worker's run `IdleP`'s (`entryRuns`). The owners give each worker exactly its bytes (`entry_own`), so a worker's
local state is `IdleP`'s view (`entry_loc`).
-/

namespace X86.Conc.Rel

open Std X86.End X86.Conc.Pool

@[expose] public section

/-- A worker's index is determined by its thread. -/
theorem idx_inj {ws : List WkD} (h : (ws.map WkD.tid).Nodup) {k k' : Nat} {d d' : WkD} (hk : ws[k]? = some d)
    (hk' : ws[k']? = some d') (he : d.tid = d'.tid) : k = k' := by
  obtain ⟨hk1, rfl⟩ := List.getElem?_eq_some_iff.mp hk
  obtain ⟨hk2, rfl⟩ := List.getElem?_eq_some_iff.mp hk'
  have hp := List.pairwise_iff_getElem.mp h
  refine Classical.byContradiction fun hne ↦ ?_
  rcases Nat.lt_or_gt_of_ne hne with hl | hl
  · exact hp k k' (by simpa using hk1) (by simpa using hk2) hl (by simp only [List.getElem_map]; exact he)
  · exact hp k' k (by simpa using hk2) (by simpa using hk1) hl (by simp only [List.getElem_map]; exact he.symm)

/-- Two workers with the same thread are the same. -/
theorem wk_inj {ws : List WkD} (h : (ws.map WkD.tid).Nodup) {d d' : WkD} (hd : d ∈ ws) (hd' : d' ∈ ws)
    (he : d.tid = d'.tid) : d = d' := by
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hd
  obtain ⟨k', hk'⟩ := List.mem_iff_getElem?.mp hd'
  rw [idx_inj h hk hk' he, hk'] at hk
  exact (Option.some.inj hk).symm

theorem nodup_tail {i0 : Nat} {ws : List WkD} (h : (i0 :: ws.map WkD.tid).Nodup) : (ws.map WkD.tid).Nodup :=
  (List.nodup_cons.mp h).2

theorem tid_ne {i0 : Nat} {ws : List WkD} (h : (i0 :: ws.map WkD.tid).Nodup) {d : WkD} (hd : d ∈ ws) : d.tid ≠ i0 :=
  fun e ↦ (List.nodup_cons.mp h).1 (e ▸ List.mem_map.mpr ⟨d, hd, rfl⟩)

variable [Host]

/-- An idle worker's site reads only the environment. -/
theorem wGoal_env {c c' : Ctx} (he : c.toEnv = c'.toEnv) {ph : WPh} (hi : ph.idle = true) (d : WkD) (s q : Nat) :
    wGoal c d s ph q = wGoal c' d s ph q := by
  obtain ⟨e, F, m0, L0, T, D, ws0⟩ := c
  obtain ⟨e', F', m0', L0', T', D', ws0'⟩ := c'
  dsimp only at he
  subst he
  cases ph <;> first | rfl | simp [WPh.idle] at hi

/-- **The entry ghost gives each worker exactly its mapped bytes.** -/
theorem entry_own {e : Env} {σ : CState} {g : Ghost} {ws : List WkD}
    (hown : EntryOwn e σ g ws) (hnd : (e.i0 :: ws.map WkD.tid).Nodup) {d : WkD} (hd : d ∈ ws) {p : BitVec 64}
    (hp : (σ.mem.get? p).isSome) : g.own p = .thread d.tid ↔ wRegion e d p := by
  obtain ⟨h1, h2, h4, h5⟩ := hown.1 p hp
  refine ⟨fun ho ↦ Classical.byContradiction fun hw ↦ ?_, h4 d hd⟩
  by_cases hb : poolB p
  · rw [h1 hb] at ho; cases ho
  by_cases hn : InRange numThreadsAddr 8 p
  · rw [h2 hn] at ho; cases ho
  by_cases hx : ∃ d' ∈ ws, wRegion e d' p
  · obtain ⟨d', hd', hw'⟩ := hx
    rw [h4 d' hd' hw'] at ho
    have := wk_inj (nodup_tail hnd) hd' hd (Owner.thread.inj ho)
    exact hw (this ▸ hw')
  · rw [h5 hb hn fun d' hd' hw' ↦ hx ⟨d', hd', hw'⟩] at ho
    exact tid_ne hnd hd (Owner.thread.inj ho).symm

/-- **No byte of data memory is `free`** under the owners between dispatches. -/
theorem EntryOwn.nfree {e : Env} {σ : CState} {g : Ghost} {ws : List WkD} (hown : EntryOwn e σ g ws) {p : BitVec 64}
    (hp : (σ.mem.get? p).isSome) : g.own p ≠ .free := by
  obtain ⟨h1, h2, h4, h5⟩ := hown.1 p hp
  by_cases hb : poolB p
  · rw [h1 hb]; exact fun e ↦ by cases e
  by_cases hn : InRange numThreadsAddr 8 p
  · rw [h2 hn]; exact fun e ↦ by cases e
  by_cases hx : ∃ d ∈ ws, wRegion e d p
  · obtain ⟨d, hd, hw⟩ := hx
    rw [h4 d hd hw]; exact fun e ↦ by cases e
  · rw [h5 hb hn fun d hd hw ↦ hx ⟨d, hd, hw⟩]; exact fun e ↦ by cases e

/-- **A worker's local state at the entry** is its view over its bytes. -/
theorem entry_loc {e : Env} {σ : CState} {g : Ghost} {ws : List WkD}
    (hown : EntryOwn e σ g ws) (hnd : (e.i0 :: ws.map WkD.tid).Nodup) {d : WkD} (hd : d ∈ ws) (t' : Thread) :
    locOf σ g d.tid t' = t'.view (restrictTo σ.mem (wRegion e d)) := by
  unfold locOf
  congr 1
  refine mem_ext fun p ↦ ?_
  by_cases hp : (σ.mem.get? p).isSome
  · by_cases hw : wRegion e d p
    · rw [rget_of ((entry_own hown hnd hd hp).mpr hw), rget_of hw]
    · rw [rget_not (fun h ↦ hw ((entry_own hown hnd hd hp).mp h)), rget_not hw]
  · have hn : σ.mem.get? p = none := Option.not_isSome_iff_eq_none.mp hp
    have r1 : ∀ A : BitVec 64 → Prop, (restrictTo σ.mem A).get? p = none := fun A ↦ by
      by_cases hA : A p
      · rw [rget_of hA, hn]
      · rw [rget_not hA]
    rw [r1, r1]

/-- **The protocol at `dispatch`'s entry**: `counter` `v`, unlocked, `started` `st`, no job, the workers `wk`,
nothing done, the budget the threads'. -/
def entryPS (c : Ctx) (σ : CState) (wk : List Wk) (v : Nat) (st : Bool) : PS :=
  ⟨v, 0, st, false, .entry, wk, [], spurSum σ (c.i0 :: c.ws0.map WkD.tid)⟩

/-- The extra state at the entry. -/
def entryAux (c : Ctx) (pub : Nat) (qw : Nat → Nat) : Aux :=
  ⟨c.ws0, pub, 14, qw, fun _ ↦ [], fun _ ↦ (c.m0, c.m0)⟩

/-- A worker's run at the entry: thread `j` is worker `k`, its run from its local state to its site. -/
def WkRun (c : Ctx) (σ : CState) (g : Ghost) (wk : List Wk) (pub : Nat) (qw : Nat → Nat) (j : Nat) (r : Run) :
    Prop :=
  ∃ k d w t', c.ws0[k]? = some d ∧ wk[k]? = some w ∧ d.tid = j ∧ σ.threads j = some t' ∧
    r = ⟨locOf σ g j t', wGoal c d (seenOf pub w) w.ph (qw k), wW c.toEnv d, wFr c.toEnv d⟩

open Classical in
/-- **The runs at the entry**: the dispatcher's from its entry, each worker's `WkRun`. -/
noncomputable def entryRuns (c : Ctx) (σ : CState) (g : Ghost) (wk : List Wk) (pub : Nat) (qw : Nat → Nat)
    (t : Thread) (j : Nat) : Option Run :=
  if j = c.i0 then some ⟨locOf σ g c.i0 t, dGoal c .entry 14, dW c, fun _ ↦ True⟩ else
    if h : ∃ r, WkRun c σ g wk pub qw j r then some (Classical.choose h) else none

theorem wkRun_uniq {c : Ctx} {σ : CState} {g : Ghost} {wk : List Wk} {pub : Nat} {qw : Nat → Nat}
    (hnd : (c.i0 :: c.ws0.map WkD.tid).Nodup) {j : Nat} {r r' : Run} (h : WkRun c σ g wk pub qw j r)
    (h' : WkRun c σ g wk pub qw j r') : r = r' := by
  obtain ⟨k, d, w, t1, hk, hw, hj, ht, rfl⟩ := h
  obtain ⟨k', d', w', t2, hk', hw', hj', ht', rfl⟩ := h'
  obtain rfl := idx_inj (nodup_tail hnd) hk hk' (hj.trans hj'.symm)
  rw [hk] at hk'
  rw [hw] at hw'
  rw [ht] at ht'
  cases hk'
  cases hw'
  cases ht'
  rfl

/-- The protocol's invariant at the entry of an idle pool. -/
theorem inv_entryPS {c : Ctx} {σ : CState} {wk : List Wk} {pub : Nat} {qw : Nat → Nat} (v : Nat) {st : Bool}
    (hI : IdleP c.toEnv σ c.ws0 wk pub qw) (hstT : st = true → c.ws0.length + 1 = c.T)
    (hstF : st = false → c.ws0 = []) : Inv c.F.n c.T (entryPS c σ wk v st) := by
  have hwk : ∀ w ∈ wk, w.cur = true ∧ w.ph.idle = true ∧ ∀ b, w.ph = .spin b → 1 ≤ b := fun w hw ↦ by
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hw
    obtain ⟨hk1, -⟩ := List.getElem?_eq_some_iff.mp hk
    have hk2 : k < c.ws0.length := by rw [hI.len]; exact hk1
    obtain ⟨h1, h2, h3, -⟩ := hI.wks k _ w (List.getElem?_eq_getElem hk2) hk
    exact ⟨h1, h2, h3⟩
  exact
    { lock := by simp [entryPS, DPh.locked, DPh.post]
      wok := fun w hw ↦ by
        obtain ⟨h1, h2, h3⟩ := hwk w hw
        exact ⟨.inl ⟨h1, .inl h2⟩, h3, fun b hb ↦ by rw [hb] at h2; cases h2⟩
      job := fun h ↦ by simp [entryPS, DPh.post] at h
      stale := fun w hw _ hc ↦ by rw [(hwk w hw).1] at hc; cases hc
      dblk := fun h ↦ nomatch h
      lockT := fun h ↦ nomatch h
      spawn := fun _ h ↦ nomatch h
      setSt := fun h ↦ nomatch h
      stPost := fun h ↦ by simp [entryPS, DPh.post] at h
      started := fun h ↦ by
        show wk.length + 1 = c.T
        rw [← hI.len]
        exact hstT h
      fresh := fun h _ ↦ by
        have he : c.ws0 = [] := hstF h
        show wk = []
        have := hI.len
        rw [he] at this
        exact List.eq_nil_of_length_eq_zero this.symm
      pre := fun _ _ ↦ rfl
      cover := fun h ↦ by simp [entryPS, DPh.post] at h
      drained := fun h ↦ by simp [entryPS, DPh.drained] at h
      waitR := fun _ h ↦ nomatch h
      spinR := fun _ h ↦ nomatch h
      claimD := fun _ h ↦ nomatch h
      rel := fun h ↦ nomatch h
      fin := fun h ↦ nomatch h }

/-- An idle shape's workers are current and idle, their spins positive. -/
theorem IdleP.wkF {e : Env} {σ : CState} {ws : List WkD} {wk : List Wk} {pub : Nat} {qw : Nat → Nat}
    (hI : IdleP e σ ws wk pub qw) {w : Wk} (hw : w ∈ wk) :
    w.cur = true ∧ w.ph.idle = true ∧ ∀ b, w.ph = .spin b → 1 ≤ b := by
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hw
  obtain ⟨hk1, -⟩ := List.getElem?_eq_some_iff.mp hk
  have hk2 : k < ws.length := by rw [hI.len]; exact hk1
  obtain ⟨h1, h2, h3, -⟩ := hI.wks k _ w (List.getElem?_eq_getElem hk2) hk
  exact ⟨h1, h2, h3⟩

omit [Host] in
theorem idle_work {p : WPh} (h : p.idle = true) : p.work = false ∧ (∀ b, p ≠ .claim b) ∧ ∀ s e, p ≠ .task s e := by
  cases p <;> simp_all [WPh.idle, WPh.work]

omit [Host] in
theorem isSome_of_loadIntR {d : DataMem} {a q : BitVec 64} {n : Nat} {i : Int} (h : Mem.loadInt d a n = some i)
    (hq : InRange a n q) : (d.get? q).isSome := by
  have := mem_of_loadInt h hq
  rwa [ExtHashMap.get?_eq_getElem?, ← ExtHashMap.mem_iff_isSome_getElem?]

omit [Host] in
theorem mapped_inR {d : DataMem} {a q : BitVec 64} {n : Nat} (h : Mapped d a n) (hq : InRange a n q) :
    (d.get? q).isSome := by
  have hs := h _ hq
  have hq' : a + BitVec.ofNat 64 (q - a).toNat = q := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  rwa [hq'] at hs

theorem entryRuns_d (c : Ctx) (σ : CState) (g : Ghost) (wk : List Wk) (pub : Nat) (qw : Nat → Nat) (t : Thread) :
    entryRuns c σ g wk pub qw t c.i0 = some ⟨locOf σ g c.i0 t, dGoal c .entry 14, dW c, fun _ ↦ True⟩ := by
  simp [entryRuns]

theorem entryRuns_none {c : Ctx} {σ : CState} {g : Ghost} {wk : List Wk} {pub : Nat} {qw : Nat → Nat}
    {t : Thread} {j : Nat} (hj : j ≠ c.i0) (hn : ¬ ∃ r, WkRun c σ g wk pub qw j r) :
    entryRuns c σ g wk pub qw t j = none := by
  unfold entryRuns
  split
  · exact absurd ‹j = c.i0› hj
  · rfl

theorem entryRuns_wk {c : Ctx} {σ : CState} {g : Ghost} {wk : List Wk} {pub : Nat} {qw : Nat → Nat}
    {t : Thread} (hnd : (c.i0 :: c.ws0.map WkD.tid).Nodup) {j : Nat} {r : Run} (hj : j ≠ c.i0)
    (hW : WkRun c σ g wk pub qw j r) : entryRuns c σ g wk pub qw t j = some r := by
  unfold entryRuns
  split
  · exact absurd ‹j = c.i0› hj
  · split
    · rename_i h
      exact congrArg some (wkRun_uniq hnd (Classical.choose_spec h) hW)
    · rename_i h
      exact absurd ⟨r, hW⟩ h

/-- **The relation at `dispatch`'s entry**: from `DispatchPre`, an idle pool with the workers `c.ws0` and the entry
ghost's owners, the dispatcher at its entry with the registry `c.L0` and `c.m0` its state. -/
theorem entry_I {O : Oracle} {c : Ctx} (he : EnvOk c.toEnv O) (hc : CtxOk c) (hs : PoolSegs c) {σ : CState}
    {t : Thread} {g : Ghost} {wk : List Wk} {pub : Nat} {qw : Nat → Nat} (hm0 : c.m0 = dstate σ t)
    (hL : c.L0 = σ.live) (hpre : DispatchPre (poolM c.toEnv) c.F c.D σ c.i0 t)
    (hI : IdleP c.toEnv σ c.ws0 wk pub qw) (hown : EntryOwn c.toEnv σ g c.ws0) :
    ∃ m f, I c ((σ, g), fun _ ↦ false) m f := by
  obtain ⟨v, hv, hctr⟩ := hI.counter
  have hnd := hI.nodup
  have hfs : c.m0.regs.fsBase.toBitVec = t.fs := by rw [hm0]; rfl
  have hmem : c.m0.dmem = σ.mem := by rw [hm0]; rfl
  have hap : ∀ p, c.F.ro c.m0 p ∨ c.F.out 0 c.F.n c.m0 p ∨ InRange (stackWin c.D c.m0) (c.D + 8) p →
      ¬ usesFn c.toEnv σ p := by rw [hm0]; exact hpre.apart
  have hnum : Mem.loadInt σ.mem numThreadsAddr 8 = some (c.T : Int) := by rw [← hmem]; exact hc.num
  obtain ⟨t0, ht0, -, hit0, hitw⟩ := hI.main
  rw [hpre.thread] at ht0
  cases ht0
  have hUit : usesFn c.toEnv σ (inTaskOf t.fs) := .inr (.inl ⟨t, hpre.thread, .inl rfl⟩)
  have hUer : ∀ p, c.errno t.fs p → usesFn c.toEnv σ p := fun p h ↦ .inr (.inl ⟨t, hpre.thread, .inr h⟩)
  have hwex : ∀ p, ¬ usesFn c.toEnv σ p → ∀ d ∈ c.ws0, ¬ wRegion c.toEnv d p :=
    fun p hu d hd hw ↦ hu (usesFn_of_idle hI hd hw)
  have hi0 : ∀ p, (σ.mem.get? p).isSome → ¬ poolB p → ¬ InRange numThreadsAddr 8 p →
      (∀ d ∈ c.ws0, ¬ wRegion c.toEnv d p) → g.own p = .thread c.i0 := fun p hp h1 h2 h4 ↦
    (hown.1 p hp).2.2.2 h1 h2 h4
  have hwinO : ∀ p, InRange (stackWin c.D c.m0) (c.D + 8) p → g.own p = .thread c.i0 := fun p hp ↦
    hi0 p (by rw [← hmem]; exact mapped_inR hc.dstk.2.2 hp) (fun hb ↦ hap p (.inr (.inr hp)) (.inl hb))
      (fun hn ↦ (hc.numApart p hn).1 hp) (hwex p (hap p (.inr (.inr hp))))
  have hitO : g.own (inTaskOf t.fs) = .thread c.i0 := by
    have hst := hc.statics (inTaskOf t.fs) (.inl (by rw [hfs]))
    exact hi0 _ (by rw [hit0]; rfl) hst.1 hst.2 fun d hd ↦ (hitw d hd).1
  have herO : ∀ p, c.errno t.fs p → g.own p = .thread c.i0 := fun p hp ↦ by
    have hp' : c.errno c.m0.regs.fsBase.toBitVec p := by rw [hfs]; exact hp
    have hst := hc.statics p (.inr hp')
    exact hi0 p (by rw [← hmem]; exact hc.errMapped p hp') hst.1 hst.2 fun d hd ↦ (hitw d hd).2 p hp
  have houtO : ∀ p, c.F.out 0 c.F.n c.m0 p → g.own p = .thread c.i0 := fun p hp ↦
    hi0 p (by rw [← hmem]; exact hc.outMapped p hp) (fun hb ↦ (hc.poolApart p hb).1 (.inr hp))
      (fun hn ↦ (hc.numApart p hn).2 hp) (hwex p (hap p (.inr (.inl hp))))
  -- the dispatcher's run
  have hEv : Eventually (lstep c.toEnv) Run.at ⟨locOf σ g c.i0 t, dGoal c .entry 14, dW c, fun _ ↦ True⟩ := by
    refine hs.dStart _ ?_ ?_ hpre.df ?_ hpre.n ?_ hpre.data ?_
    · show t.pc = _
      rw [hpre.pc]
      exact he.dEnt
    · show t.cpu.regs = c.m0.regs
      rw [hm0]
      rfl
    · show (restrictTo σ.mem (ownOf g c.i0)).get? (inTaskOf t.fs) = some 0
      rw [rget_of (A := ownOf g c.i0) hitO]
      exact hit0
    · show t.cpu.regs.get64 .rsi = c.F.fn.toBitVec
      rw [← hpre.fn]
      rfl
    · intro p hp
      show (restrictTo σ.mem (ownOf g c.i0)).get? p = _
      rw [rget_of (A := ownOf g c.i0) (hwinO p hp), hmem]
  -- the workers' runs
  have hwkR : ∀ k d w, c.ws0[k]? = some d → wk[k]? = some w → ∃ t', σ.threads d.tid = some t' ∧
      t'.status = wStatus w.ph ∧ entryRuns c σ g wk pub qw t d.tid =
        some ⟨locOf σ g d.tid t', wGoal c d (seenOf pub w) w.ph (qw k), wW c.toEnv d, wFr c.toEnv d⟩ ∧
      wFr c.toEnv d (locOf σ g d.tid t') ∧ Eventually (lstep c.toEnv) Run.at
        ⟨locOf σ g d.tid t', wGoal c d (seenOf pub w) w.ph (qw k), wW c.toEnv d, wFr c.toEnv d⟩ := by
    intro k d w hk hw
    obtain ⟨-, hidle, -, t', ht', hst', c', hc', r, hrs, hrg, hrW, hrf, hfr, hev⟩ := hI.wks k d w hk hw
    have hd : d ∈ c.ws0 := List.mem_of_getElem? hk
    have hr : r = ⟨locOf σ g d.tid t', wGoal c d (seenOf pub w) w.ph (qw k), wW c.toEnv d, wFr c.toEnv d⟩ := by
      obtain ⟨s, gl, W, fr⟩ := r
      simp only at hrs hrg hrW hrf
      rw [hrs, hrg, hrW, hrf, entry_loc hown hnd hd, wGoal_env hc' hidle]
    subst hr
    exact ⟨t', ht', hst', entryRuns_wk hnd (tid_ne hnd hd) ⟨k, d, w, t', hk, hw, rfl, ht', rfl⟩, hfr, hev⟩
  -- the protocol
  obtain ⟨T', st, -, hT', hstw, hstT, hstF⟩ := hI.num
  have hTT : c.T = T' := by
    rw [hnum] at hT'
    exact_mod_cast Option.some.inj hT'
  have hinv := inv_entryPS (c := c) v hI (fun h ↦ hTT ▸ hstT h) fun h ↦ (hstF h).1
  have h0 : wk.countP Wk.owes = 0 := List.countP_eq_zero.mpr fun w hw ↦ by
    obtain ⟨h1, h2, -⟩ := hI.wkF hw
    simp [Wk.owes, h1, (idle_work h2).1]
  refine ⟨_, entryRuns c σ g wk pub qw t, entryPS c σ wk v st, entryAux c pub qw, hinv, ?_, rfl⟩
  exact
    { words :=
        { lock := hI.lock
          pub := hI.pubW
          sleeping := hI.sleeping
          started := hstw
          panic := hI.panic
          counter := by simpa [entryPS, entryAux] using hctr
          running := by simpa [entryPS, entryAux, PS.running, h0] using hI.running
          fn := fun h ↦ by simp [entryPS] at h
          data := fun h ↦ by simp [entryPS] at h
          n := fun h ↦ by simp [entryPS] at h
          thr := fun h ↦ by simp [entryPS] at h
          num := hnum
          unpub := fun h ↦ (hstF h).2 }
      len := hI.len
      nodup := hnd
      disp := ⟨t, hpre.thread, by simp [dStatus, entryPS, hpre.run],
        fun _ ↦ ⟨_, entryRuns_d c σ g wk pub qw t, rfl, rfl, rfl, rfl, trivial, hEv⟩, fun hb ↦ by cases hb⟩
      wk := fun k d w hk hw ↦ by
        obtain ⟨t', ht', hst', hf, hfr, hev⟩ := hwkR k d w hk hw
        exact ⟨t', ht', hst', fun _ ↦ ⟨_, hf, rfl, rfl, rfl, rfl, hfr, hev⟩, fun hb ↦ by cases hb⟩
      none := fun j hj hd ↦ ⟨hI.none j hj hd,
        entryRuns_none hj fun ⟨_, k, d, _, _, hk, _, hdj, _⟩ ↦ hd d (List.mem_of_getElem? hk) hdj, rfl⟩
      budget := rfl
      busyD := fun hb ↦ by cases hb
      busyW := fun _ _ _ _ _ hb ↦ by cases hb
      ghost :=
        { pool := fun p hp ↦ (hown.1 p (by rw [← hmem]; exact (hc.poolApart p hp).2)).1 hp
          num := fun p hp ↦ (hown.1 p (isSome_of_loadIntR hnum hp)).2.1 hp
          ro := fun p hp ↦ hi0 p (by rw [← hmem]; exact hp.2.1) (fun hb ↦ hap p (.inl hp.1) (.inl hb)) hp.2.2
            (hwex p (hap p (.inl hp.1)))
          out := fun p hp _ ↦ ⟨fun h ↦ by simp [entryPS, DPh.post] at h, fun _ ↦ houtO p hp⟩
          held := fun _ _ _ hr ↦ (List.not_mem_nil hr).elim
          wk := fun d hd p hp ↦ (hown.1 p (hI.wmap d hd p hp)).2.2.1 d hd hp
          disp := fun p hp ↦ by
            rcases hp with hw | hit | her
            · exact hwinO p hw
            · rw [hit, hfs]; exact hitO
            · exact herO p (by rw [← hfs]; exact her)
          free := hown.2.1
          dirty := fun j h ↦ by rw [hown.2.2 j] at h; cases h
          cls := fun p hp ↦ ⟨hown.nfree hp, fun h1 h2 h4 _ ↦ hi0 p hp h1 h2 h4⟩ }
      hold :=
        { sub := fun _ _ hr ↦ (List.not_mem_nil hr).elim
          pre := fun _ _ ↦ rfl
          wk := fun _ _ _ _ _ h ↦ absurd rfl h
          task := fun k d w s e _ hw hph ↦
            absurd hph ((idle_work (hI.wkF (List.mem_of_getElem? hw)).2.1).2.2 s e)
          dtask := fun _ _ h ↦ by simp [entryPS] at h
          other := fun _ _ _ ↦ rfl }
      join :=
        { run := fun _ hr ↦ (List.not_mem_nil hr).elim
          fresh := fun _ hr ↦ (List.not_mem_nil hr).elim
          apart := fun _ hr ↦ (List.not_mem_nil hr).elim
          ro := fun p _ ↦ by rw [hmem]
          live := fun q h ↦ absurd (by rw [hL]) h }
      claimB := fun b h ↦ by
        rcases h with h | ⟨w, hw, hph⟩
        · simp [entryPS] at h
        · exact absurd hph ((idle_work (hI.wkF hw).2.1).2.1 b)
      ctrLt := hv
      ctr := fun h ↦ by simp [entryPS, DPh.post] at h
      mapped := fun p h ↦ by rw [hmem] at h; exact h
      frame := fun p _ _ _ _ ↦ by rw [hmem]
      apartW := fun _ _ _ hr ↦ (List.not_mem_nil hr).elim
      newW := fun d hd ↦ .inl hd
      wOut := fun p hp ↦ by
        have hu : InRange (stackWin c.D c.m0) c.D p ∨ usesFn c.toEnv σ p := by
          rcases hp with (hw | hit | her) | ⟨d, hd, hw⟩
          · exact .inl hw
          · exact .inr (by rw [hit, hfs]; exact hUit)
          · exact .inr (hUer p (by rw [← hfs]; exact her))
          · exact .inr (usesFn_of_idle hI hd hw)
        rcases hu with hw | hu
        · have hw' : InRange (stackWin c.D c.m0) (c.D + 8) p := hw.mono (Nat.le_add_right _ _)
          exact ⟨fun hr ↦ hc.winApart p hw' (.inl hr), fun ho ↦ hc.winApart p hw' (.inr ho)⟩
        · exact ⟨fun hr ↦ hap p (.inl hr) hu, fun ho ↦ hap p (.inr (.inl ho)) hu⟩
      outKeep := fun p _ _ ↦ by rw [hmem]
      wStk := hI.wstk
      wOwn := fun k d w hk _ _ p ho ↦ by
        have hdm : d ∈ c.ws0 := List.mem_of_getElem? hk
        by_cases hm : (σ.mem.get? p).isSome
        · exact (entry_own hown hnd hdm hm).mp ho
        · rw [hown.2.1 p (Option.not_isSome_iff_eq_none.mp hm)] at ho
          cases ho
      ownT := fun p j ho ↦ by
        by_cases hm : (σ.mem.get? p).isSome
        · obtain ⟨h1, h2, h4, h5⟩ := hown.1 p hm
          by_cases hb : poolB p
          · rw [h1 hb] at ho; cases ho
          by_cases hn : InRange numThreadsAddr 8 p
          · rw [h2 hn] at ho; cases ho
          by_cases hx : ∃ d ∈ c.ws0, wRegion c.toEnv d p
          · obtain ⟨d, hd, hw⟩ := hx
            rw [h4 d hd hw] at ho
            exact .inr ⟨d, hd, Owner.thread.inj ho⟩
          · rw [h5 hb hn fun d hd hw ↦ hx ⟨d, hd, hw⟩] at ho
            exact .inl (Owner.thread.inj ho).symm
        · rw [hown.2.1 p (Option.not_isSome_iff_eq_none.mp hm)] at ho
          cases ho }

/-- **`IA` at `dispatch`'s entry.** -/
theorem entry_IA {O : Oracle} {c : Ctx} (he : EnvOk c.toEnv O) (hc : CtxOk c) (hs : PoolSegs c) {σ : CState}
    {t : Thread} {g : Ghost} {wk : List Wk} {pub : Nat} {qw : Nat → Nat} (hm0 : c.m0 = dstate σ t)
    (hL : c.L0 = σ.live) (hpre : DispatchPre (poolM c.toEnv) c.F c.D σ c.i0 t)
    (hI : IdleP c.toEnv σ c.ws0 wk pub qw) (hown : EntryOwn c.toEnv σ g c.ws0) :
    ∃ m f, IA c ((σ, g), fun _ ↦ false) m f := by
  obtain ⟨m, f, h⟩ := entry_I he hc hs hm0 hL hpre hI hown
  exact ⟨m, f, .inl h⟩

end

end X86.Conc.Rel
