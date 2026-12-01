module

public import X86.Cfg.ConcLiftRKit
public import X86.Sym.FsBase

/-!
# The lifting theorem for allocating families: a task's instruction

`stutterR`: `ConcLiftDStep.stutterD` with the run's fresh bytes. A real step of a busy thread at an instruction, run
on the thread's real view, is its run's step (Kraken's frame property); every byte it changes or names as stored to is
one the task holds (`heldR`: private, or fresh), so the thread's under the real ghost. The two-phase machine and both
ghosts stand still.
-/

namespace X86.Conc

open Std X86.End

@[expose] public section

section
variable [Host] {stack : Nat} {ext : Int64 → Option AllocFn}
  {errno : BitVec 64 → BitVec 64 → Prop} {F : TaskFamily} {m0 : MachineData}
  {R0 : MachineData → Reg} {x : DState} {σr : CState} {gr : Ghost} {pf : Nat → Option PendRun} {N : Nat}

omit [Host] in
/-- A byte the task may write and its run has is one it holds. -/
theorem held_of_taskW {F : TaskFamily} {m0 : MachineData} {q : PendRun} {p : BitVec 64} (hw : taskW F m0 q.1 p)
    (hm : (q.2.1.data.dmem.get? p).isSome) : heldR F m0 q p := by
  cases h1 : q.1.dmem.get? p with
  | none => exact .inr ⟨h1, hm⟩
  | some v =>
    have h1' : (q.1.dmem.get? p).isSome := by rw [h1]; rfl
    rcases hw with (h | h) | h
    · exact .inl ⟨.inl h, h1'⟩
    · exact .inl ⟨.inr (inRange_succ8 h), h1'⟩
    · rw [h1] at h; cases h

/-- **A task's instruction**, on the disciplined machine. -/
theorem stutterR {O : Oracle} (hK : KrakenFrame) (hD : KrakenSameDom) (hS : KrakenStores) (hX : ExtTraps O)
    (hTD : TileDisjoint F) (hd : F.dpre m0) (hrel : RelR stack ext errno F m0 R0 x σr gr pf N) {k : Nat} {q : PendRun}
    {tr : Thread} (hk : pf k = some q) (htr : σr.threads k = some tr) {mid : PendRun → Prop}
    (hst : ∀ p, storesOf q.2.1 p → taskW F m0 q.1 p)
    (hw : stepW Oracle1.none (taskW F m0 q.1) q.2.1 fun s' ↦ mid (q.1, (s', q.2.2))) :
    ¬ O.isExt tr.pc ∧
    step1 Host.exe (tr.view (restrictTo σr.mem (accOf gr k tr))) fun s' ↦
      (∀ p, s'.data.dmem.get? p ≠ (restrictTo σr.mem (accOf gr k tr)).get? p → gr.own p = .thread k) ∧
      OwnedEntry gr k (entryOf tr (restrictTo σr.mem (accOf gr k tr)) s'.data.dmem) ∧
      ∃ y, mid y ∧ (Eventually (pstepR stack ext F m0) (pQR F) y →
        RelR stack ext errno F m0 R0 x
          (σr.after k tr ⟨{ s'.data with dmem := liftView σr.mem (accOf gr k tr) s'.data.dmem }, s'.pc⟩) gr
          (upd pf k (some y)) N) := by
  obtain ⟨ta, tr', hp⟩ := hrel.pend k q hk
  obtain rfl : tr' = tr := by have := hp.htr; rw [htr] at this; exact (Option.some.inj this).symm
  have h1 := hw.2 fun h ↦ h
  refine ⟨fun he ↦ hX q.2.1 _ (by rw [← hp.rpc]; exact he) h1, ?_⟩
  have hq2 : tr'.view q.2.1.data.dmem = q.2.1 := by
    show (⟨{ tr'.cpu with dmem := q.2.1.data.dmem }, tr'.pc⟩ : MachineState) = q.2.1
    rw [hp.rcpu, hp.rpc]
  have h2 := (hS tr' q.2.1.data.dmem _ (by rw [hq2]; exact X86.Sym.step1_fs Host.exe h1)).1
  have hvw := hrel.view hTD hd hk hp
  have hsub : ∀ p, (q.2.1.data.dmem.get? p).isSome →
      (restrictTo σr.mem (accOf gr k tr')).get? p = q.2.1.data.dmem.get? p := fun p hp' ↦ by
    obtain ⟨e1, e2⟩ := hvw p hp'
    rw [rget_of e2]; exact e1
  refine step1_imp (view_step hK hD (s := tr'.view q.2.1.data.dmem) hsub h2) ?_
  rintro s' ⟨s0, ⟨⟨⟨hso, hmid⟩, hfs0⟩, hwr⟩, hdom, hpcs, hdata, hmem0⟩
  have hmem : ∀ p, s'.data.dmem.get? p = if (q.2.1.data.dmem.get? p).isSome then s0.data.dmem.get? p
      else (restrictTo σr.mem (accOf gr k tr')).get? p := hmem0
  have hA : ∀ p, (q.2.1.data.dmem.get? p).isSome → accOf gr k tr' p := fun p h ↦ (hvw p h).2
  have hchg : ∀ p, (q.2.1.data.dmem.get? p).isSome → s0.data.dmem.get? p ≠ q.2.1.data.dmem.get? p →
      heldR F m0 q p := fun p hq hne ↦
    held_of_taskW (Classical.byContradiction fun hn ↦ hne (hso p hn)) hq
  have hR1 : ∀ p, (q.2.1.data.dmem.get? p).isSome →
      (liftView σr.mem (accOf gr k tr') s'.data.dmem).get? p = s0.data.dmem.get? p := fun p hq ↦ by
    rw [liftView_of (hA p hq), hmem p]; simp only [hq, ↓reduceIte]
  have hR2 : ∀ p, ¬ (q.2.1.data.dmem.get? p).isSome →
      (liftView σr.mem (accOf gr k tr') s'.data.dmem).get? p = σr.mem.get? p := fun p hq ↦ by
    by_cases ha : accOf gr k tr' p
    · rw [liftView_of ha, hmem p]; simp only [hq, Bool.false_eq_true, ↓reduceIte]; exact rget_of ha
    · refine liftView_not ha ?_
      rw [hmem p]; simp only [hq, Bool.false_eq_true, ↓reduceIte]; exact rget_not ha
  have heq : ∀ p, ¬ heldR F m0 q p →
      (liftView σr.mem (accOf gr k tr') s'.data.dmem).get? p = σr.mem.get? p := by
    intro p hpd
    by_cases hq : (q.2.1.data.dmem.get? p).isSome
    · rw [hR1 p hq, (hvw p hq).1]
      exact Classical.byContradiction fun hne ↦ hpd (hchg p hq hne)
    · exact hR2 p hq
  let y : PendRun := (q.1, (s0, q.2.2))
  have hfr : ∀ p, freshR y p ↔ freshR q p := fun p ↦ by
    unfold freshR; exact and_congr Iff.rfl (hdom p)
  have hheld : ∀ p, heldR F m0 y p ↔ heldR F m0 q p := fun p ↦ or_congr Iff.rfl (hfr p)
  refine ⟨fun p hne ↦ ?_, fun p hpe ↦ ?_, y, hmid, fun hev ↦ ?_⟩
  · by_cases hq : (q.2.1.data.dmem.get? p).isSome
    · rw [hmem p] at hne
      simp only [hq, ↓reduceIte] at hne
      rw [hsub p hq] at hne
      exact hrel.held_own hk (hchg p hq hne)
    · rw [hmem p] at hne
      simp only [hq, Bool.false_eq_true, ↓reduceIte] at hne
      exact absurd rfl hne
  · have hwt := written_of_mem_entry hpe
    rw [written_eq] at hwt
    rcases Bool.or_eq_true_iff.mp hwt with hn | hc
    · have hin := hwr p (by rw [written_eq, hn, Bool.true_or])
      have hq : (q.2.1.data.dmem.get? p).isSome := isSome_iff_mem.mpr hin
      exact hrel.held_own hk (held_of_taskW (hst p (storesOf_of_named hp.rpc hp.rcpu hn)) hq)
    · have hne : s'.data.dmem.get? p ≠ (restrictTo σr.mem (accOf gr k tr')).get? p := by
        rw [ExtHashMap.get?_eq_getElem?, ExtHashMap.get?_eq_getElem?]; exact of_decide_eq_true hc
      by_cases hq : (q.2.1.data.dmem.get? p).isSome
      · rw [hmem p] at hne
        simp only [hq, ↓reduceIte] at hne
        rw [hsub p hq] at hne
        exact hrel.held_own hk (hchg p hq hne)
      · rw [hmem p] at hne
        simp only [hq, Bool.false_eq_true, ↓reduceIte] at hne
        exact absurd rfl hne
  have hkey : ∀ j a, upd pf k (some y) j = some a → ∃ a', pf j = some a' ∧ a.1 = a'.1 ∧ a.2.2 = a'.2.2 ∧
      ∀ p, heldR F m0 a p ↔ heldR F m0 a' p := by
    intro j a ha
    by_cases hjk : j = k
    · subst hjk; rw [upd_self] at ha; cases ha; exact ⟨q, hk, rfl, rfl, hheld⟩
    · rw [upd_ne _ _ hjk] at ha; exact ⟨a, ha, rfl, rfl, fun _ ↦ Iff.rfl⟩
  have hkey' : ∀ j a', pf j = some a' → ∃ a, upd pf k (some y) j = some a ∧ a.1 = a'.1 ∧ a.2.2 = a'.2.2 ∧
      ∀ p, heldR F m0 a p ↔ heldR F m0 a' p := by
    intro j a' ha'
    by_cases hjk : j = k
    · subst hjk; rw [hk] at ha'; cases ha'; exact ⟨y, upd_self _ _ _, rfl, rfl, hheld⟩
    · exact ⟨a', by rw [upd_ne _ _ hjk]; exact ha', rfl, rfl, fun _ ↦ Iff.rfl⟩
  refine ⟨fun j hj ↦ ?_, fun j ↦ ?_, fun j hj ↦ ?_, fun j a ha ↦ ?_, fun p hno hne ↦ ?_, fun r ↦ ?_, fun p ↦ ?_,
    hrel.dirty, hrel.ro, hrel.roOwn, fun j a ha ↦ ?_, fun p k' hn ↦ ?_, hrel.nozero, fun j a p k' ha hf ↦ ?_,
    hrel.entry, fun j a ha p hp ↦ ?_,
    fun j a ha ↦ ?_, fun j a ha p he ↦ ?_⟩
  · have hjk : j ≠ k := fun h ↦ by subst h; rw [hrel.bound _ hj] at hk; cases hk
    rw [upd_ne _ _ hjk]; exact hrel.bound j hj
  · by_cases hjk : j = k
    · subst hjk; rw [upd_self, hrel.busy, hk]; rfl
    · rw [upd_ne _ _ hjk]; exact hrel.busy j
  · have hjk : j ≠ k := fun h ↦ by subst h; rw [upd_self] at hj; cases hj
    rw [upd_ne _ _ hjk] at hj
    rw [threads_after_ne hjk]; exact hrel.thr j hj
  · by_cases hjk : j = k
    · subst hjk; rw [upd_self] at ha; cases ha
      refine ⟨ta, _, ⟨hp.hta, hp.run, hp.pc, hp.cpu, hp.lt, hp.le, hp.view, threads_after_self, ?_, hpcs.symm,
        hdata, hev, fun p h ↦ (hdom p).mpr (hp.dom p h), fun p hpr hm ↦ ?_, fun p hpd ↦ ⟨?_, (hp.priv p hpd).2⟩,
        fun p hf ↦ ?_, fun r hr ↦ (hdom r).mpr (hp.rdom r hr), hp.rreal, hp.rns, hp.rx⟩⟩
      · rw [← hp.same]
      · have hm2 := hp.dom p hm
        rw [← hp.keep p hpr hm]
        exact Classical.byContradiction fun hne ↦ by
          rcases hchg p hm2 hne with h | h
          · exact hpr h.1
          · rw [h.1] at hm; cases hm
      · exact hR1 p (hp.dom p hpd.2)
      · have hf' := (hfr p).mp hf
        exact ⟨hR1 p hf'.2, (hp.fresh p hf').2⟩
    · rw [upd_ne _ _ hjk] at ha
      obtain ⟨ta', tr'', hp'⟩ := hrel.pend j a ha
      refine ⟨ta', tr'', { hp' with
        htr := by rw [threads_after_ne hjk]; exact hp'.htr
        priv := fun p hpd ↦ ⟨?_, (hp'.priv p hpd).2⟩
        fresh := fun p hf ↦ ⟨?_, (hp'.fresh p hf).2⟩ }⟩
      · show (liftView σr.mem (accOf gr k tr') s'.data.dmem).get? p = _
        rw [heq p (hrel.held_disj hjk ha hk p (.inl hpd))]; exact (hp'.priv p hpd).1
      · show (liftView σr.mem (accOf gr k tr') s'.data.dmem).get? p = _
        rw [heq p (hrel.held_disj hjk ha hk p (.inr hf))]; exact (hp'.fresh p hf).1
  · show (liftView σr.mem (accOf gr k tr') s'.data.dmem).get? p = _
    have hn : ∀ j a', pf j = some a' → ¬ heldR F m0 a' p := fun j a' ha' h ↦ by
      obtain ⟨a, ha, -, -, hh⟩ := hkey' j a' ha'
      exact hno j a ha ((hh p).mpr h)
    rw [heq p (hn k q hk)]
    refine hrel.out p hn fun j a' ha' he ↦ ?_
    obtain ⟨a, ha, h1, -, -⟩ := hkey' j a' ha'
    exact hne j a ha (by unfold runFs; rw [h1]; exact he)
  · rcases hrel.live r with e | ⟨j, a', ha', hne⟩
    · exact .inl e
    · obtain ⟨a, ha, h1, h2, -⟩ := hkey' j a' ha'
      exact .inr ⟨j, a, ha, by rw [h1, h2]; exact hne⟩
  · rcases hrel.own p with e | ⟨h1, h2, h3 | ⟨j, a', ha', hj⟩⟩
    · exact .inl e
    · exact .inr ⟨h1, h2, .inl h3⟩
    · obtain ⟨a, ha, -⟩ := hkey' j a' ha'
      exact .inr ⟨h1, h2, .inr ⟨j, a, ha, hj⟩⟩
  · obtain ⟨a', ha', -⟩ := hkey j a ha
    exact hrel.clean j a' ha'
  · refine hrel.ufree p k' ?_
    show σr.mem.get? p = none
    change (liftView σr.mem (accOf gr k tr') s'.data.dmem).get? p = none at hn
    by_cases hq : (q.2.1.data.dmem.get? p).isSome
    · rw [hR1 p hq] at hn
      have := (hdom p).mpr hq; rw [hn] at this; cases this
    · rw [hR2 p hq] at hn; exact hn
  · obtain ⟨a', ha', h1, -, -⟩ := hkey j a ha
    by_cases hjk : j = k
    · subst hjk; rw [upd_self] at ha; cases ha; rw [hk] at ha'; cases ha'
      exact hrel.fown j q p k' hk ((hfr p).mp hf)
    · rw [upd_ne _ _ hjk] at ha; exact hrel.fown j a p k' ha hf
  · obtain ⟨a', ha', h1, -, -⟩ := hkey j a ha
    rw [h1]
    exact hrel.vmem j a' ha' p (by unfold privR at hp ⊢; rw [← h1]; exact hp)

  · by_cases hjk : j = k
    · subst hjk; rw [upd_self] at ha; cases ha
      exact hfs0.trans (hrel.vfs j q hk)
    · rw [upd_ne _ _ hjk] at ha; exact hrel.vfs j a ha
  · obtain ⟨a', ha', h1, -, -⟩ := hkey j a ha
    have he' : errno (runFs a') p := by unfold runFs; rw [← h1]; exact he
    obtain ⟨e1, e2, e3, e4, e5⟩ := hrel.errB j a' ha' p he'
    refine ⟨e1, ?_, e3, by rw [h1]; exact e4, ?_⟩
    · show ((liftView σr.mem (accOf gr k tr') s'.data.dmem).get? p).isSome
      rw [heq p (hrel.err_not_held ha' hk he')]; exact e2
    · by_cases hjk : j = k
      · subst hjk; rw [upd_self] at ha; cases ha; rw [hk] at ha'; cases ha'
        cases h : s0.data.dmem.get? p with
        | none => rfl
        | some v =>
          have h' : (q.2.1.data.dmem.get? p).isSome := (hdom p).mp (by rw [h]; rfl)
          rw [e5] at h'; cases h'
      · rw [upd_ne _ _ hjk] at ha; rw [ha] at ha'; cases ha'; exact e5
end

end

end X86.Conc
