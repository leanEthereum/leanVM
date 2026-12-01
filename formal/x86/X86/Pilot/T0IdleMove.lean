module

public import X86.Pilot.T0IdleDefs

/-!
# A worker's move between dispatches

`idle_move`: a move of one idle worker that writes only its bytes and `sleeping`, keeps the domain of memory, the
registry, the owners and the other threads, and puts the worker at a new idle control point with a run to its site,
keeps thread 0's relation (`Rel0`, the same view state) and the measured idle workers, the worker's run replaced.
`meas_lt`, `meas_eq`: the measure after it, by the worker's rank.
-/

namespace X86.Pilot.T0Idle

open Std X86 X86.End X86.Conc X86.Conc.Rel X86.Conc.Pool X86.Conc.SitesW X86.Pilot.PoolEnd X86.Pilot.T0Rel

@[expose] public section

section
variable {σ σ' : CState} {ws : List WkD} {wk : List Wk} {k : Nat} {d : WkD} {w w' : Wk} {t t' : Thread}

/-- The other workers' ranks after worker `k`'s move. -/
theorem rankAt_other (hn : (ws.map WkD.tid).Nodup) (hd : ws[k]? = some d)
    (hthr : σ'.threads = setThread σ.threads d.tid t') {k' : Nat} (hk : k' ≠ k) :
    rankAt σ' ws (wk.set k w') k' = rankAt σ ws wk k' := by
  unfold rankAt
  rw [getElem?_set_ne' hk]
  cases hd' : ws[k']? with
  | none => rfl
  | some d' =>
    have hne : d'.tid ≠ d.tid := fun he ↦ hk (idx_eq hn hd hd' he)
    have e : spurOf σ' d'.tid = spurOf σ d'.tid := by unfold spurOf; rw [hthr]; simp [setThread, hne]
    cases wk[k']? <;> simp only [e]

theorem rankAt_self (hd : ws[k]? = some d) (hw : wk[k]? = some w)
    (hthr : σ'.threads = setThread σ.threads d.tid t') :
    rankAt σ' ws (wk.set k w') k = 5 * t'.spur + phRank w'.ph := by
  unfold rankAt spurOf
  rw [hd, List.getElem?_set_self (List.getElem?_eq_some_iff.mp hw).1, hthr]
  simp [setThread]

theorem rankAt_old (hd : ws[k]? = some d) (hw : wk[k]? = some w) (ht : σ.threads d.tid = some t) :
    rankAt σ ws wk k = 5 * t.spur + phRank w.ph := by
  simp [rankAt, spurOf, hd, hw, ht]

/-- **The measure drops** with the worker's rank. -/
theorem meas_lt (hn : (ws.map WkD.tid).Nodup) (hd : ws[k]? = some d) (hw : wk[k]? = some w)
    (ht : σ.threads d.tid = some t) (hthr : σ'.threads = setThread σ.threads d.tid t')
    (hlt : 5 * t'.spur + phRank w'.ph < 5 * t.spur + phRank w.ph) :
    measOf σ' ws (wk.set k w') < measOf σ ws wk := by
  unfold measOf
  rw [List.length_set]
  exact sum_range_lt (fun i hi ↦ rankAt_other hn hd hthr hi)
    (by rw [rankAt_self hd hw hthr, rankAt_old hd hw ht]; exact hlt) _ (List.getElem?_eq_some_iff.mp hw).1

/-- **The measure is kept** with the worker's rank. -/
theorem meas_eq (hn : (ws.map WkD.tid).Nodup) (hd : ws[k]? = some d) (hw : wk[k]? = some w)
    (ht : σ.threads d.tid = some t) (hthr : σ'.threads = setThread σ.threads d.tid t')
    (heq : 5 * t'.spur + phRank w'.ph = 5 * t.spur + phRank w.ph) :
    measOf σ' ws (wk.set k w') = measOf σ ws wk := by
  unfold measOf
  rw [List.length_set]
  congr 1
  refine List.map_congr_left fun i _ ↦ ?_
  by_cases hi : i = k
  · subst hi
    rw [rankAt_self hd hw hthr, rankAt_old hd hw ht, heq]
  · exact rankAt_other hn hd hthr hi

end

section
variable [Host]

/-- **A worker's run kept** by a move that keeps its thread and bytes. -/
theorem irun_keep {e : Env} {σ σ' : CState} {pub q : Nat} {d : WkD} {w : Wk} {r : Run} (h : IRun e σ pub q d w r)
    (hth : σ'.threads d.tid = σ.threads d.tid) (hm : ∀ p, wRegion e d p → σ'.mem[p]? = σ.mem[p]?) :
    IRun e σ' pub q d w r := by
  obtain ⟨t, ht, hs, hg, hW, hfr, hfs, hev⟩ := h
  exact ⟨t, by rw [hth]; exact ht, by rw [restrict_congr hm]; exact hs, hg, hW, hfr, hfs, hev⟩

end

section
variable [Host] [AllocModel]

/-- **A worker's move from an idle state.** -/
theorem idle_move {e : Env} (hf : WDepthFun e) {fs : BitVec 64} {N : DataMem} {V : BitVec 64 → Prop} {s : MachineState}
    {σ σ' : CState} {g g' : Ghost} (hR : Rel0 e fs N V s (σ, g)) {ws : List WkD} {wk : List Wk} {pub : Nat}
    {qw : Nat → Nat} {f : Nat → Option Run} (hI : IdleP e σ ws wk pub qw) (hO : EntryOwn e σ g ws)
    (hRu : Runs e σ ws wk pub qw f) {k : Nat} {d : WkD} {w w' : Wk} (hd : ws[k]? = some d) (hw : wk[k]? = some w)
    {t' : Thread} (hthr : σ'.threads = setThread σ.threads d.tid t') (hlive : σ'.live = σ.live)
    (hmem : ∀ p, σ'.mem.get? p ≠ σ.mem.get? p → wRegion e d p ∨ InRange (poolA 56) 4 p)
    (hdom : ∀ p, (σ'.mem.get? p).isSome = (σ.mem.get? p).isSome)
    (hown : ∀ p, g'.own p = g.own p) (hdirty : ∀ j, g'.dirty j = false)
    (hsl : wordIs σ'.mem 56 4 ((wk.set k w').countP fun w ↦ w.ph.sleep))
    (hcur : w'.cur = true) (hidle : w'.ph.idle = true) (hspin : ∀ b, w'.ph = .spin b → 1 ≤ b)
    (hst : t'.status = wStatus w'.ph) {q' : Nat} {r' : Run} (hr' : IRun e σ' pub q' d w' r') :
    Rel0 e fs N V s (σ', g') ∧ IdleW e (σ', g') (measOf σ' ws (wk.set k w')) (upd f d.tid (some r')) := by
  have hdm : d ∈ ws := List.mem_of_getElem? hd
  obtain ⟨t0, d0, ht0, hrun0, hs, hvw, hI0⟩ := hR
  have hi0 : e.i0 = 0 := hI0.i0
  have hne : d.tid ≠ 0 := hi0 ▸ idle_ne0 hI hdm
  have hth : ∀ j, j ≠ d.tid → σ'.threads j = σ.threads j := fun j hj ↦ by rw [hthr]; simp [setThread, hj]
  have ht' : σ'.threads d.tid = some t' := by rw [hthr]; simp [setThread]
  have hkeep : ∀ p, ¬ wRegion e d p → ¬ InRange (poolA 56) 4 p → σ'.mem.get? p = σ.mem.get? p := fun p h1 h2 ↦
    Classical.byContradiction fun hne ↦ (hmem p hne).elim h1 h2
  have hkeepI : ∀ p, ¬ wRegion e d p → ¬ InRange (poolA 56) 4 p → σ'.mem[p]? = σ.mem[p]? := fun p h1 h2 ↦ by
    rw [← ExtHashMap.get?_eq_getElem?, ← ExtHashMap.get?_eq_getElem?]; exact hkeep p h1 h2
  have hpb : ∀ p, ¬ poolB p → ¬ InRange (poolA 56) 4 p := fun p hb h ↦ hb (poolB_of h (by decide))
  have hwb : ∀ p, poolB p → ¬ wRegion e d p := fun p hb hw ↦ (hI.wapart d hdm p hw).1 hb
  have hpw : ∀ (off : Int64) (n : Nat), off.toBitVec.toNat + n ≤ 65 →
      ((56 : Int64).toBitVec.toNat + 4 ≤ off.toBitVec.toNat ∨ off.toBitVec.toNat + n ≤ (56 : Int64).toBitVec.toNat) →
      ∀ q, InRange (poolA off) n q → σ'.mem[q]? = σ.mem[q]? := fun off n ho ha q hq ↦
    hkeepI q (hwb q (poolB_of hq ho)) (poolA_apart ha (by decide) ho hq)
  have hnum : ∀ q, InRange numThreadsAddr 8 q → σ'.mem[q]? = σ.mem[q]? := fun q hq ↦
    hkeepI q (fun hw ↦ (hI.wapart d hdm q hw).2.1 hq) fun h ↦ hI0.mt.poolNum q (poolB_of h (by decide)) hq
  -- the other workers
  have hoth : ∀ k' d'', ws[k']? = some d'' → k' ≠ k →
      σ'.threads d''.tid = σ.threads d''.tid ∧ ∀ p, wRegion e d'' p → σ'.mem[p]? = σ.mem[p]? := by
    intro k' d'' hd'' hk
    have hne' : d''.tid ≠ d.tid := fun he ↦ hk (idx_eq (idle_tids hI) hd hd'' he)
    refine ⟨hth _ hne', fun p hp ↦ hkeepI p (fun hp' ↦ hne' ?_) ?_⟩
    · exact ((hI.wapart d'' (List.mem_of_getElem? hd'') p hp).2.2 d hdm hp').symm
    · exact hpb p (hI.wapart d'' (List.mem_of_getElem? hd'') p hp).1
  let qw' : Nat → Nat := fun k'' ↦ if k'' = k then q' else qw k''
  have hruns : Runs e σ' ws (wk.set k w') pub qw' (upd f d.tid (some r')) := by
    refine ⟨fun k' d'' w'' hd'' hw'' ↦ ?_, fun j hj ↦ ?_⟩
    · by_cases hk : k' = k
      · subst hk
        rw [hd] at hd''
        cases hd''
        rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hw).1] at hw''
        cases hw''
        exact ⟨r', by simp [upd], by simp only [qw', ite_true]; exact hr'⟩
      · rw [getElem?_set_ne' hk] at hw''
        obtain ⟨r, hr, hir⟩ := hRu.1 k' d'' w'' hd'' hw''
        have hne' : d''.tid ≠ d.tid := fun he ↦ hk (idx_eq (idle_tids hI) hd hd'' he)
        obtain ⟨h1, h2⟩ := hoth k' d'' hd'' hk
        exact ⟨r, by simp [upd, hne', hr], by simp only [qw', hk, ite_false]; exact irun_keep hir h1 h2⟩
    · have hj' : j ≠ d.tid := fun he ↦ hj d hdm he.symm
      simp only [upd, hj', ite_false]
      exact hRu.2 j hj
  obtain ⟨T, st, hT, hl, hw64, h1, h2⟩ := hI.num
  obtain ⟨v, hv, hcw⟩ := hI.counter
  have hI' : IdleP e σ' ws (wk.set k w') pub qw' := by
    refine
      { len := by rw [List.length_set]; exact hI.len, nodup := hI.nodup, wstk := hI.wstk, wapart := hI.wapart
        lock := wordIs_congr (by decide) (hpw 48 4 (by decide) (by decide)) hI.lock
        pubW := wordIs_congr (by decide) (hpw 52 4 (by decide) (by decide)) hI.pubW
        sleeping := hsl
        running := wordIs_congr (by decide) (hpw 60 4 (by decide) (by decide)) hI.running
        panic := wordIs_congr (by decide) (hpw 40 8 (by decide) (by decide)) hI.panic
        counter := ⟨v, hv, wordIs_congr (by decide) (hpw 32 8 (by decide) (by decide)) hcw⟩
        num := ⟨T, st, hT, by rw [loadInt_agree (by decide) hnum]; exact hl,
          wordIs_congr (by decide) (hpw 64 1 (by decide) (by decide)) hw64, h1, h2⟩
        wmap := fun d'' hd'' p hp ↦ by rw [hdom]; exact hI.wmap d'' hd'' p hp
        main := ?_, wks := ?_, none := ?_ }
    · obtain ⟨u, hu, hrun, hit, hws⟩ := hI.main
      have hu0 : e.i0 ≠ d.tid := fun he ↦ hne (he ▸ hi0)
      refine ⟨u, by rw [hth _ hu0]; exact hu, hrun, ?_, hws⟩
      have hfs : u.fs = fs := hI0.mt.fsEq u hu
      rw [hkeep _ ((hws d hdm).1) (hpb _ (hI0.mt.statics _ (.inl (by rw [hfs]))).1)]
      exact hit
    · intro k' d'' w'' hd'' hw''
      by_cases hk : k' = k
      · subst hk
        rw [hd] at hd''
        cases hd''
        rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hw).1] at hw''
        cases hw''
        obtain ⟨u, hu, hrs, ⟨c, hc, hrg⟩, hrW, hrf, hfr, hev⟩ := hr'
        rw [ht'] at hu
        cases hu
        exact ⟨hcur, hidle, hspin, t', ht', hst, c, hc, r', hrs, by simp only [qw', ite_true]; exact hrg, hrW, hrf,
          hfr, hev⟩
      · rw [getElem?_set_ne' hk] at hw''
        obtain ⟨hc1, hc2, hc3, u, hu, hus, -⟩ := hI.wks k' d'' w'' hd'' hw''
        obtain ⟨r, -, hir⟩ := hRu.1 k' d'' w'' hd'' hw''
        obtain ⟨h1', h2'⟩ := hoth k' d'' hd'' hk
        obtain ⟨u', hu', hrs, ⟨c, hc, hrg⟩, hrW, hrf, hfr, hev⟩ := irun_keep hir h1' h2'
        rw [h1', hu] at hu'
        cases hu'
        exact ⟨hc1, hc2, hc3, u, by rw [h1']; exact hu, hus, c, hc, r, hrs,
          by simp only [qw', hk, ite_false]; exact hrg, hrW, hrf, hfr, hev⟩
    · intro j hj hjw
      have hj' : j ≠ d.tid := fun he ↦ hjw d hdm he.symm
      rw [hth j hj']
      exact hI.none j hj hjw
  have hO' : EntryOwn e σ' g' ws := by
    refine ⟨fun p hp ↦ ?_, fun p hp ↦ ?_, hdirty⟩
    · rw [hdom] at hp
      simp only [hown]
      exact hO.1 p hp
    · rw [hown]
      exact hO.2.1 p (none_of_dom (hdom p) hp)
  refine ⟨⟨t0, d0, by rw [hth 0 (Ne.symm hne)]; exact ht0, hrun0, hs, ⟨fun p hr ↦ ?_, fun q ↦ ?_⟩, ?_⟩,
    ws, wk.set k w', pub, qw', hI', hO', hruns, rfl⟩
  · have hVk : ∀ p, V p → σ'.mem[p]? = σ.mem[p]? := fun p hv ↦ by
      have hu := (hI0.v p hv).2.1
      exact hkeepI p (fun hw ↦ hu (usesFn_of_idle hI hdm hw)) (fun h ↦ hu (.inl (poolB_of h (by decide))))
    rw [restrict_congr hVk]
    exact hvw.mem p hr
  · rw [hvw.live, hlive]
  · have hfsK : ∀ u, σ'.threads e.i0 = some u → ∃ u0, σ.threads e.i0 = some u0 ∧ u0.fs = u.fs := fun u hu ↦
      ⟨u, by rw [← hth e.i0 (fun he ↦ hne (he ▸ hi0))]; exact hu, rfl⟩
    refine ⟨hi0, ⟨⟨ws, wk.set k w', pub, qw', hI'⟩, fun p hb ↦ by rw [hdom]; exact hI0.mt.poolMapped p hb,
      hI0.mt.poolNum, fun u hu ↦ ?_, hI0.mt.statics, fun p hp ↦ by rw [hdom]; exact hI0.mt.errMapped p hp⟩,
      ⟨ws, wk.set k w', pub, qw', hI', hO'⟩, fun p hv ↦ ?_, ⟨fun p hp ↦ ?_, fun p hr hN ↦ ?_⟩,
      fun p hr hN hu' ↦ ?_⟩
    · rw [hth e.i0 (fun he ↦ hne (he ▸ hi0))] at hu
      exact hI0.mt.fsEq u hu
    · obtain ⟨hm, hu, hn, hr⟩ := hI0.v p hv
      refine ⟨by rw [hdom]; exact hm, fun hu' ↦ ?_, hn, hr⟩
      rcases usesFn_done hf hI hI' (fun d'' hd'' ↦ .inl hd'') hfsK hu' with h | h
      · exact hu h
      · rw [h] at hm
        cases hm
    · have := hnum p hp
      rw [← ExtHashMap.get?_eq_getElem?, ← ExtHashMap.get?_eq_getElem?] at this
      rw [this]
      exact hI0.fix.1 p hp
    · rw [hdom]
      exact hI0.fix.2 p hr hN
    · rcases usesFn_done hf hI hI' (fun d'' hd'' ↦ .inl hd'') hfsK hu' with h | h
      · exact hI0.reg p hr hN h
      · have hm := hI0.fix.2 p hr hN
        rw [h] at hm
        cases hm

end

end

end X86.Pilot.T0Idle
