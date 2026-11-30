module

public import X86.Cfg.TsoRed3Mov

/-!
# The reduction's kit: a replayed step transported (`RStep.transport`)

A replayed step of thread `i` from `w` is also a replayed step from any `v` where the thread (up to its carried
memory), its ghost and the bytes of its view agree with `w`'s; a shared byte of the view may differ when the step is
a plain `mov` store, which reads no memory (`mov_outcome`), as long as it is mapped alike. The step appends the same
entry and leaves the thread in the same state up to its carried memory. This is what commuting replayed steps of
different threads, and moving a replay across another thread's step, needs.
-/

namespace X86.Conc

open Std

@[expose] public section

theorem normThreads_some_at {ts ts' : Nat → Option Thread} {j : Nat} (h : normThreads ts j = normThreads ts' j)
    {t : Thread} (ht : ts' j = some t) : ∃ t', ts j = some t' ∧ t' = t.withDmem t'.cpu.dmem := by
  simp only [normThreads, ht, Option.map_some] at h
  cases ht' : ts j with
  | none => rw [ht'] at h; cases h
  | some t' =>
    rw [ht', Option.map_some, Option.some.injEq] at h
    exact ⟨t', rfl, Thread.eq_of_norm h⟩

variable [Host]

/-- **A replayed step transported** to a state `v` agreeing with `w` on what the step sees. -/
theorem RStep.transport (hS : KrakenStores) {O : Oracle} {i : Nat} {e : Entry} {w w1 v : CState × Ghost}
    (h : RStep O i e w w1) (hv : normThreads v.1.threads i = normThreads w.1.threads i)
    (hg : v.2.own = w.2.own) (hd : v.2.dirty i = w.2.dirty i)
    (hm : ∀ t p, w.1.threads i = some t → accOf w.2 i t p → v.1.mem[p]? = w.1.mem[p]? ∨
      (movStoreAt t.pc = true ∧ w.2.own p = .shared ∧ (p ∈ v.1.mem ↔ p ∈ w.1.mem))) :
    ∃ v1, RStep O i e v v1 ∧ normThreads v1.1.threads i = normThreads w1.1.threads i ∧
      (∀ j, j ≠ i → v1.1.threads j = v.1.threads j) ∧ v1.1.live = v.1.live ∧ v1.2.own = v.2.own ∧
      v1.2.dirty i = w1.2.dirty i ∧ ∀ j, j ≠ i → v1.2.dirty j = v.2.dirty j := by
  obtain ⟨t, s0, ht, hs, hx, hl, ho, rfl, rfl⟩ := h
  obtain ⟨tv, htv, htv'⟩ := normThreads_some_at hv ht
  have hacc : accOf v.2 i tv = accOf w.2 i t := by
    rw [htv']
    show accOf v.2 i t = accOf w.2 i t
    unfold accOf
    rw [hg, hd]
  have hm' := fun p ↦ hm t p ht
  obtain ⟨s1, ho1, hpc, hdat, hent⟩ : ∃ s1, Outcome (t.view (restrictTo v.1.mem (accOf w.2 i t))) s1 ∧
      s1.pc = s0.pc ∧ { s0.data with dmem := s1.data.dmem } = s1.data ∧
      entryOf t (restrictTo v.1.mem (accOf w.2 i t)) s1.data.dmem =
        entryOf t (restrictTo w.1.mem (accOf w.2 i t)) s0.data.dmem := by
    by_cases hmov : movStoreAt t.pc = true
    · have hdst : ∀ p, storesAt t p → p ∈ restrictTo v.1.mem (accOf w.2 i t) := fun p hp ↦ by
        have hw := (ho.2 _ (hS t _ _ ho.1).1).2 p (written_of_storesAt hp)
        have ha : (accOf w.2 i t) p := Classical.byContradiction fun ha ↦ by
          rw [ExtHashMap.mem_iff_isSome_getElem?, getElem?_restrictTo_of_not ha] at hw
          cases hw
        rw [ExtHashMap.mem_iff_isSome_getElem?, getElem?_restrictTo_of ha] at hw ⊢
        rcases hm' p ha with he | ⟨_, _, hiff⟩
        · rw [he]; exact hw
        · exact ExtHashMap.mem_iff_isSome_getElem?.mp (hiff.mpr (ExtHashMap.mem_iff_isSome_getElem?.mpr hw))
      obtain ⟨s1, ho1, hpc, hdat, hd1, hn1⟩ := mov_outcome hS hmov hdst ho
      exact ⟨s1, ho1, hpc, hdat, entryOf_mov (fun p hp ↦ hd1 p hp) hn1 (mov_nondest hS hmov ho)⟩
    · have heq : restrictTo v.1.mem (accOf w.2 i t) = restrictTo w.1.mem (accOf w.2 i t) := by
        apply ExtHashMap.ext_getElem?
        intro p
        by_cases ha : (accOf w.2 i t) p
        · rw [getElem?_restrictTo_of ha, getElem?_restrictTo_of ha]
          rcases hm' p ha with he | ⟨hmv, _⟩
          · exact he
          · exact absurd hmv hmov
        · rw [getElem?_restrictTo_of_not ha, getElem?_restrictTo_of_not ha]
      exact ⟨s0, by rw [heq]; exact ho, rfl, rfl, by rw [heq]⟩
  refine ⟨(v.1.after i tv ⟨{ s1.data with dmem := liftView v.1.mem (accOf v.2 i tv) s1.data.dmem }, s1.pc⟩,
    { v.2 with dirty := dexec.setDirty v.2 i tv (entryOf t (restrictTo w.1.mem (accOf w.2 i t)) s0.data.dmem) }),
    ⟨tv, s1, htv, ?_, ?_, ?_, ?_, ?_, rfl⟩, ?_, fun j hj ↦ ?_, rfl, rfl, ?_, fun j hj ↦ ?_⟩
  · rw [htv']; exact hs
  · rw [htv']; exact hx
  · rw [htv']; exact hl
  · rw [hacc, htv']; exact ho1
  · rw [hacc, htv']; exact hent.symm
  · show Option.map Thread.norm (setThread v.1.threads i _ i) = Option.map Thread.norm (setThread w.1.threads i _ i)
    simp only [setThread, ↓reduceIte, Option.map_some]
    rw [htv', ← hdat, hpc]
    rfl
  · show setThread v.1.threads i _ j = v.1.threads j
    simp [setThread, hj]
  · show dexec.setDirty v.2 i tv _ i = dexec.setDirty w.2 i t _ i
    simp only [dexec.setDirty, ↓reduceIte, hd, hg]
    exact congrArg (w.2.dirty i || ·) (decide_eq_decide.mpr Iff.rfl)
  · show dexec.setDirty v.2 i tv _ j = v.2.dirty j
    simp [dexec.setDirty, hj]

end

end X86.Conc
