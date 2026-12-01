module

public import X86.Cfg.PoolRunEntry

/-!
# The pool's composition: the goal at `dispatch`'s return

`done_post`: when the protocol is at `done` and the dispatcher's run at its site (`dGoal .done`), the machine meets
`DispatchPostA` and no thread is inside a task. The idle pool is rebuilt from the relation (`IdleP`: each worker's run
over exactly its bytes, given that it owns no other byte, `hwo`), the join from `JoinOk` and the tiling `Inv.fin`, the
frame from `RelP.frame`.
-/

namespace X86.Conc.Rel

open Std X86.End X86.Conc.Pool

@[expose] public section

variable [Host]

omit [Host] in
theorem rget_some {m : DataMem} {A : BitVec 64 → Prop} {p : BitVec 64} {v : UInt8}
    (h : (restrictTo m A).get? p = some v) : m.get? p = some v := by
  by_cases hA : A p
  · rwa [rget_of hA] at h
  · rw [rget_not hA] at h
    cases h

omit [Host] in
/-- A thread that owns exactly the mapped bytes of `B` has the view over `B` as its local state. -/
theorem locOf_exact {σ : CState} {g : Ghost} {j : Nat} {B : BitVec 64 → Prop}
    (hB : ∀ p, (σ.mem.get? p).isSome → (g.own p = .thread j ↔ B p)) (t : Thread) :
    locOf σ g j t = t.view (restrictTo σ.mem B) := by
  unfold locOf
  congr 1
  refine mem_ext fun p ↦ ?_
  by_cases hp : (σ.mem.get? p).isSome
  · by_cases hw : B p
    · rw [rget_of ((hB p hp).mpr hw), rget_of hw]
    · rw [rget_not (fun h ↦ hw ((hB p hp).mp h)), rget_not hw]
  · have hn : σ.mem.get? p = none := Option.not_isSome_iff_eq_none.mp hp
    have r1 : ∀ A : BitVec 64 → Prop, (restrictTo σ.mem A).get? p = none := fun A ↦ by
      by_cases hA : A p
      · rw [rget_of hA, hn]
      · rw [rget_not hA]
    rw [r1, r1]

/-- **At `done`, no thread is inside a task.** -/
theorem done_idle {c : Ctx} {x : DState} {ps : PS} {a : Aux} {f : Nat → Option Run} (hinv : Inv c.F.n c.T ps)
    (h : RelP c x ps a f) (hd : ps.d = .done) : ∀ j, x.2 j = false := by
  intro j
  cases hb : x.2 j
  · rfl
  exfalso
  by_cases hj : j = c.i0
  · subst hj
    rcases h.busyD hb with ⟨_, _, e⟩ | ⟨e, _⟩ <;> rw [hd] at e <;> cases e
  · by_cases hw : ∃ d ∈ a.ws, d.tid = j
    · obtain ⟨d, hdm, rfl⟩ := hw
      obtain ⟨k, w, hk, hwk⟩ := h.wkAt hdm
      obtain ⟨s, e, hph⟩ := h.busyW k d w hk hwk hb
      have hwok := hinv.wok w (List.mem_of_getElem? hwk)
      rw [hd] at hwok
      have := (idle_of_post_false hwok).2
      rw [hph] at this
      cases this
    · rw [(h.none j hj fun d hd e ↦ hw ⟨d, hd, e⟩).2.2] at hb
      cases hb

/-- **The goal at `dispatch`'s return.** `hwo`: each worker owns no byte outside its own. -/
theorem done_post {c : Ctx} (hc : CtxOk c) {σ0 : CState} {t0 : Thread} (hm0 : c.m0 = dstate σ0 t0)
    (hL : c.L0 = σ0.live) (hpre : DispatchPre (poolM c.toEnv) c.F c.D σ0 c.i0 t0) {wk0 : List Wk} {pub0 : Nat}
    {qw0 : Nat → Nat} (hI0 : IdleP c.toEnv σ0 c.ws0 wk0 pub0 qw0) {x : DState} {ps : PS} {a : Aux}
    {f : Nat → Option Run} {r : Run} (hinv : Inv c.F.n c.T ps) (h : RelP c x ps a f) (hd : ps.d = .done)
    (hr : f c.i0 = some r) (hat : r.at)
    (hwo : ∀ d ∈ a.ws, ∀ p, x.1.2.own p = .thread d.tid → wRegion c.toEnv d p) :
    (DispatchPostA (poolM c.toEnv) c.F c.D σ0 c.i0 t0 x.1.1 ∧ IdleP c.toEnv x.1.1 a.ws ps.ws a.pub a.qw) ∧
      ∀ j, x.2 j = false := by
  have hidle := done_idle hinv h hd
  refine ⟨?_, hidle⟩
  obtain ⟨⟨σ', g⟩, busy⟩ := x
  have hmem : c.m0.dmem = σ0.mem := by rw [hm0]; rfl
  have hfs0 : c.m0.regs.fsBase.toBitVec = t0.fs := by rw [hm0]; rfl
  -- the dispatcher at its return
  obtain ⟨t', ht', hst', hrun⟩ := h.disp
  obtain ⟨r', hr', hs', hg', -⟩ := hrun.1 (hidle c.i0)
  rw [hr] at hr'
  cases hr'
  have hgo : dGoal c .done a.qd (locOf σ' g c.i0 t') := by
    rw [← hd, ← hg', ← hs']
    exact hat
  obtain ⟨hpc, hrsp, hcs, hfs, hdf, hit⟩ := hgo
  have hfs' : t'.fs = t0.fs := by
    show t'.cpu.regs.fsBase.toBitVec = _
    rw [← hfs0]
    exact congrArg _ hfs
  -- the workers own exactly their bytes
  have hex : ∀ d ∈ a.ws, ∀ p, (σ'.mem.get? p).isSome → (g.own p = .thread d.tid ↔ wRegion c.toEnv d p) :=
    fun d hd p _ ↦ ⟨hwo d hd p, h.ghost.wk d hd p⟩
  -- the main thread's IN_TASK and errno, data memory at the entry
  obtain ⟨tm, htm, -, hitm, hitw⟩ := hI0.main
  rw [hpre.thread] at htm
  cases htm
  have hitM : (c.m0.dmem.get? (inTaskOf t0.fs)).isSome := by rw [hmem, hitm]; rfl
  -- the idle pool
  have hIdle : IdleP c.toEnv σ' a.ws ps.ws a.pub a.qw := by
    have hl0 : ps.lock = 0 := by simpa [hd, DPh.locked, DPh.post] using hinv.lock
    have hwok : ∀ w ∈ ps.ws, WOk false w := by simpa [hd, DPh.post] using hinv.wok
    have hnp : ¬ (ps.d = .publish ∧ 96 < a.qd) := fun ⟨e, _⟩ ↦ by rw [hd] at e; cases e
    have hnp' : ¬ (ps.d = .publish ∧ 94 < a.qd) := fun ⟨e, _⟩ ↦ by rw [hd] at e; cases e
    have hrun0 : ps.ws.countP Wk.owes = 0 := List.countP_eq_zero.mpr fun w hw ↦ by
      obtain ⟨h1, h2⟩ := idle_of_post_false (hwok w hw)
      simp [Wk.owes, h1, (idle_work h2).1]
    refine
      { len := h.len
        nodup := h.nodup
        lock := by rw [← hl0]; exact h.words.lock
        pubW := h.words.pub
        sleeping := h.words.sleeping
        running := by
          have := h.words.running
          simp only [hnp, ite_false] at this
          rw [show ps.running = 0 from hrun0] at this
          exact this
        panic := h.words.panic
        counter := ⟨ps.counter, h.ctrLt, by
          have := h.words.counter
          simp only [hnp', ite_false] at this
          exact this⟩
        num := ⟨c.T, ps.started, hc.T32, h.words.num, h.words.started,
          fun hs ↦ by rw [h.len]; exact hinv.started hs, fun hs ↦ ⟨by
            have := hinv.fresh hs (by simp [hd, DPh.locked, DPh.post])
            rw [← List.length_eq_zero_iff, h.len, this]
            rfl, h.words.unpub hs⟩⟩
        main := ⟨t', ht', by rw [hst', hd]; rfl, by
            have := rget_some hit
            rw [show (locOf σ' g c.i0 t').data.regs.fsBase = t'.cpu.regs.fsBase from rfl] at this
            exact this, fun d hd' ↦ by
            rw [hfs']
            rcases h.newW d hd' with h0 | hn
            · exact hitw d h0
            · refine ⟨fun hw ↦ ?_, fun p hp hw ↦ ?_⟩
              · have := hn _ hw
                rw [this] at hitM
                cases hitM
              · have hp' : c.errno c.m0.regs.fsBase.toBitVec p := by rw [hfs0]; exact hp
                have := hc.errMapped p hp'
                rw [hn p hw] at this
                cases this⟩
        wks := fun k d w hk hw ↦ by
          obtain ⟨h1, h2⟩ := idle_of_post_false (hwok w (List.mem_of_getElem? hw))
          obtain ⟨tw, htw, hstw, hrw⟩ := h.wk k d w hk hw
          have hdm : d ∈ a.ws := List.mem_of_getElem? hk
          obtain ⟨rw, hfw, hsw, hgw, hWw, hfrw, hfrs, hevw⟩ := hrw.1 (hidle d.tid)
          refine ⟨h1, h2, (hwok w (List.mem_of_getElem? hw)).spin, tw, htw, hstw, c, rfl, rw, ?_, hgw, hWw, hfrw,
            hfrw ▸ hfrs, hevw⟩
          rw [hsw]
          exact locOf_exact (hex d hdm) tw
        none := fun j hj hd' ↦ (h.none j hj hd').1
        wstk := h.wStk
        wmap := fun d hd' p hp ↦ (h.wreg hd' p hp).2
        wapart := fun d hd' p hp ↦ by
          have ho := h.ghost.wk d hd' p hp
          refine ⟨fun hb ↦ ?_, fun hn ↦ ?_, fun d' hd'' hp' ↦ ?_⟩
          · rw [h.ghost.pool p hb] at ho; cases ho
          · rw [h.ghost.num p hn] at ho; cases ho
          · rw [h.ghost.wk d' hd'' p hp'] at ho; exact Owner.thread.inj ho }
  refine ⟨⟨t', ht', by rw [hst', hd]; rfl, ?_, ?_, ?_, ?_, ⟨_, _, _, _, hIdle⟩, ?_, ?_, ?_⟩, hIdle⟩
  · rw [← hm0]; exact hpc
  · rw [hm0] at hrsp; exact hrsp
  · intro rg hrg
    have := hcs rg hrg
    rw [hm0] at this
    exact this
  · rw [hpre.df]; exact hdf
  · -- the join
    refine ⟨⟨ps.done, hinv.fin hd, a.runs, fun t ht ↦ ?_, fun t ht t' ht' hne p ↦ ?_⟩, fun p hp ↦ ?_⟩
    · obtain ⟨h1, h2, h3⟩ := h.join.run t ht
      rw [← hm0]
      exact ⟨h1, h2, h3⟩
    · exact h.join.apart t ht t' ht' hne p
    · rw [← hm0] at hp
      show σ'.mem.get? p = σ0.mem.get? p
      rw [← hmem]
      exact h.join.ro p hp
  · intro q hq
    rw [← hmem]
    exact h.join.live q (by rw [hL]; exact hq)
  · intro p hp hn
    rw [← hmem] at hp
    show σ'.mem.get? p = σ0.mem.get? p
    rw [← hmem]
    refine h.frame p hp (fun ho ↦ hn (.inl (by rw [← hm0]; exact ho)))
      (fun hw ↦ hn (.inr (.inl (by rw [← hm0]; exact hw)))) fun hu ↦ ?_
    rcases hu with hb | hit' | her | ⟨d, hd', hw⟩
    · exact hn (.inr (.inr (.inl (.inl hb))))
    · exact hn (.inr (.inr (.inl (.inr (.inl ⟨t0, hpre.thread, .inl (by rw [hit', hfs0])⟩)))))
    · exact hn (.inr (.inr (.inl (.inr (.inl ⟨t0, hpre.thread, .inr (by rw [← hfs0]; exact her)⟩)))))
    · exact hn (.inr (.inr (.inr (usesFn_of_idle hIdle hd' hw))))


/-- **The owners at `done`** are those between dispatches, for the workers `a.ws`. -/
theorem RelP.entryOwn_done {c : Ctx} {x : DState} {ps : PS} {a : Aux} {f : Nat → Option Run} (h : RelP c x ps a f)
    (hd : ps.d = .done) : EntryOwn c.toEnv x.1.1 x.1.2 a.ws := by
  have hg := h.ghost
  refine ⟨fun p hp ↦ ⟨hg.pool p, hg.num p, fun d hd' hw ↦ hg.wk d hd' p hw,
    fun hb hn hw ↦ (hg.cls p hp).2 hb hn hw (by rw [hd]; rfl)⟩, hg.free, fun j ↦ ?_⟩
  cases e : x.1.2.dirty j
  · rfl
  · have := (hg.dirty j e).2.1
    rw [hd] at this
    cases this

end

end X86.Conc.Rel
