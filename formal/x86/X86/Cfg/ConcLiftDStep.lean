module

public import X86.Cfg.ConcLiftDKit

/-!
# The lifting theorem carrying the ghost: a step of a task in progress

`stutterD`: a real step of a thread whose task is in progress, run as the disciplined machine runs it (Kraken's step
on the thread's view `accOf`), is a step of its run on its own view (Kraken's frame property with the rest of the
thread's view as the frame). Every byte it changes or names as stored to is private to the task, so owned by the
thread: the step meets both of `dexec`'s arms (a locked one with the ghost kept, an unlocked one with an owned entry).
The two-phase machine stands still.
-/

namespace X86.Conc

open Std X86.End

@[expose] public section

section
variable [Host]

/-- A byte of an instruction's entry is one it wrote. -/
theorem written_of_mem_entry {t : Thread} {V D : DataMem} {p : BitVec 64} (h : p ∈ (entryOf t V D).bytes) :
    written t V D p = true := by
  have h' := ExtHashMap.mem_iff_isSome_getElem?.mp h
  refine Classical.byContradiction fun hw ↦ ?_
  rw [Bool.not_eq_true] at hw
  simp [entryOf, ExtHashMap.getElem?_filter', hw] at h'

omit [Host] in
/-- An entry of bytes thread `k` owns leaves the dirty flags as they were. -/
theorem setDirty_owned {g : Ghost} {k : Nat} {t : Thread} {e : Entry} (h : OwnedEntry g k e) :
    dexec.setDirty g k t e = g.dirty := by
  funext j
  unfold dexec.setDirty
  by_cases hj : j = k
  · subst hj
    have : ¬ ∃ p, p ∈ e.bytes ∧ g.own p = .shared := fun ⟨p, hp, hs⟩ ↦ by rw [h p hp] at hs; cases hs
    simp [this]
  · simp [hj]

variable {F : TaskFamily} {m0 : MachineData} {x : DState} {σr : CState} {pf : Nat → Option Pend} {N : Nat}

/-- **A step of a task in progress**, on the disciplined machine. -/
theorem stutterD {O : Oracle} (hK : KrakenFrame) (hD : KrakenSameDom) (hS : KrakenStores) (hX : ExtTraps O)
    (hTD : TileDisjoint F) (hd : F.dpre m0) (hrel : RelD F m0 x σr pf N) {k : Nat} {q : Pend} {tr : Thread}
    (hk : pf k = some q) (htr : σr.threads k = some tr) {mid : Pend → Prop} (hs : pstepS F m0 q mid) :
    ¬ O.isExt tr.pc ∧
    step1 Host.exe (tr.view (restrictTo σr.mem (accOf x.1.2 k tr))) fun s' ↦
      (∀ p, s'.data.dmem.get? p ≠ (restrictTo σr.mem (accOf x.1.2 k tr)).get? p → x.1.2.own p = .thread k) ∧
      OwnedEntry x.1.2 k (entryOf tr (restrictTo σr.mem (accOf x.1.2 k tr)) s'.data.dmem) ∧
      ∃ y, mid y ∧ (Eventually (pstepS F m0) (pQ F) y →
        RelD F m0 x (σr.after k tr ⟨{ s'.data with dmem := liftView σr.mem (accOf x.1.2 k tr) s'.data.dmem }, s'.pc⟩)
          (upd pf k (some y)) N) := by
  obtain ⟨ta, tr', hp⟩ := hrel.pend k q hk
  obtain rfl : tr' = tr := by have := hp.htr; rw [htr] at this; exact (Option.some.inj this).symm
  obtain ⟨hst, hw⟩ := hs
  have h1 := hw.2 fun h ↦ h
  refine ⟨fun he ↦ hX q.2 _ (by rw [← hp.rpc]; exact he) h1, ?_⟩
  have hq2 : tr'.view q.2.data.dmem = q.2 := by
    show (⟨{ tr'.cpu with dmem := q.2.data.dmem }, tr'.pc⟩ : MachineState) = q.2
    rw [hp.rcpu, hp.rpc]
  have h2 := (hS tr' q.2.data.dmem _ (by rw [hq2]; exact h1)).1
  have hsub : ∀ p, (q.2.data.dmem.get? p).isSome →
      (restrictTo σr.mem (accOf x.1.2 k tr')).get? p = q.2.data.dmem.get? p := fun p hp' ↦ by
    obtain ⟨e1, e2⟩ := hrel.view hTD hd hp p hp'
    rw [rget_of e2]; exact e1
  refine step1_imp (view_step hK hD (s := tr'.view q.2.data.dmem) hsub h2) ?_
  rintro s' ⟨s0, ⟨⟨hso, hmid⟩, hwr⟩, hdom, hpcs, hdata, hmem0⟩
  have hmem : ∀ p, s'.data.dmem.get? p = if (q.2.data.dmem.get? p).isSome then s0.data.dmem.get? p
      else (restrictTo σr.mem (accOf x.1.2 k tr')).get? p := hmem0
  have hdom1 : ∀ p, (s0.data.dmem.get? p).isSome ↔ (q.1.dmem.get? p).isSome := fun p ↦ (hdom p).trans (hp.dom p)
  have hA : ∀ p, (q.2.data.dmem.get? p).isSome → accOf x.1.2 k tr' p := fun p h ↦ (hrel.view hTD hd hp p h).2
  have hW : ∀ p, taskW F m0 q.1 p → (q.1.dmem.get? p).isSome → privD F m0 q p := by
    intro p hw hm
    rcases hw with (h | h) | h
    · exact ⟨.inl h, hm⟩
    · exact ⟨.inr (inRange_succ8 h), hm⟩
    · rw [h] at hm; cases hm
  have hchg : ∀ p, (q.2.data.dmem.get? p).isSome → s0.data.dmem.get? p ≠ q.2.data.dmem.get? p →
      privD F m0 q p := fun p hq hne ↦
    hW p (Classical.byContradiction fun hn ↦ hne (hso p hn)) ((hp.dom p).mp hq)
  have hR1 : ∀ p, (q.2.data.dmem.get? p).isSome →
      (liftView σr.mem (accOf x.1.2 k tr') s'.data.dmem).get? p = s0.data.dmem.get? p := fun p hq ↦ by
    rw [liftView_of (hA p hq), hmem p]; simp only [hq, ↓reduceIte]
  have hR2 : ∀ p, ¬ (q.2.data.dmem.get? p).isSome →
      (liftView σr.mem (accOf x.1.2 k tr') s'.data.dmem).get? p = σr.mem.get? p := fun p hq ↦ by
    by_cases ha : accOf x.1.2 k tr' p
    · rw [liftView_of ha, hmem p]; simp only [hq, Bool.false_eq_true, ↓reduceIte]; exact rget_of ha
    · refine liftView_not ha ?_
      rw [hmem p]; simp only [hq, Bool.false_eq_true, ↓reduceIte]; exact rget_not ha
  have hkeep : ∀ p, ¬ privOf F m0 q.1 p → s0.data.dmem.get? p = q.1.dmem.get? p :=
    keep_of_stepW hdom1 hso hp.keep
  have heq : ∀ p, ¬ privD F m0 q p →
      (liftView σr.mem (accOf x.1.2 k tr') s'.data.dmem).get? p = σr.mem.get? p := by
    intro p hpd
    by_cases hq : (q.2.data.dmem.get? p).isSome
    · have hm := (hp.dom p).mp hq
      have hpr : ¬ privOf F m0 q.1 p := fun h ↦ hpd ⟨h, hm⟩
      rw [hR1 p hq, hkeep p hpr, (hrel.view hTD hd hp p hq).1, hp.keep p hpr]
    · exact hR2 p hq
  refine ⟨fun p hne ↦ ?_, fun p hpe ↦ ?_, (q.1, s0), hmid, fun hev ↦ ?_⟩
  · by_cases hq : (q.2.data.dmem.get? p).isSome
    · rw [hmem p] at hne
      simp only [hq, ↓reduceIte] at hne
      rw [hsub p hq] at hne
      exact (hp.priv p (hchg p hq hne)).2.2
    · rw [hmem p] at hne
      simp only [hq, Bool.false_eq_true, ↓reduceIte] at hne
      exact absurd rfl hne
  · have hwt := written_of_mem_entry hpe
    rw [written_eq] at hwt
    rcases Bool.or_eq_true_iff.mp hwt with hn | hc
    · have hin := hwr p (by rw [written_eq, hn, Bool.true_or])
      have hq : (q.2.data.dmem.get? p).isSome := isSome_iff_mem.mpr hin
      exact (hp.priv p (hW p (hst p (storesOf_of_named hp.rpc hp.rcpu hn)) ((hp.dom p).mp hq))).2.2
    · have hne : s'.data.dmem.get? p ≠ (restrictTo σr.mem (accOf x.1.2 k tr')).get? p := by
        rw [ExtHashMap.get?_eq_getElem?, ExtHashMap.get?_eq_getElem?]; exact of_decide_eq_true hc
      by_cases hq : (q.2.data.dmem.get? p).isSome
      · rw [hmem p] at hne
        simp only [hq, ↓reduceIte] at hne
        rw [hsub p hq] at hne
        exact (hp.priv p (hchg p hq hne)).2.2
      · rw [hmem p] at hne
        simp only [hq, Bool.false_eq_true, ↓reduceIte] at hne
        exact absurd rfl hne
  refine ⟨fun j hj ↦ ?_, hrel.live, fun j ↦ ?_, fun j hj ↦ ?_, fun j a ha ↦ ?_, fun p hno ↦ ?_, hrel.ro,
    hrel.roOwn, fun j a ha ↦ ?_⟩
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
        hdata, hev, hdom1, hkeep, fun p hpd ↦ ⟨?_, (hp.priv p hpd).2⟩⟩⟩
      · rw [← hp.same]
      · exact hR1 p ((hp.dom p).mpr hpd.2)
    · rw [upd_ne _ _ hjk] at ha
      obtain ⟨ta', tr'', hp'⟩ := hrel.pend j a ha
      refine ⟨ta', tr'', { hp' with htr := by rw [threads_after_ne hjk]; exact hp'.htr, priv := fun p hpd ↦ ⟨?_,
        (hp'.priv p hpd).2⟩ }⟩
      show (liftView σr.mem (accOf x.1.2 k tr') s'.data.dmem).get? p = _
      rw [heq p (hrel.disj hjk ha hk p hpd)]; exact (hp'.priv p hpd).1
  · show (liftView σr.mem (accOf x.1.2 k tr') s'.data.dmem).get? p = _
    rw [heq p fun h ↦ hno k (q.1, s0) (upd_self _ _ _) h]
    refine hrel.out p fun j a ha h ↦ ?_
    by_cases hjk : j = k
    · subst hjk; rw [hk] at ha; cases ha; exact hno _ (q.1, s0) (upd_self _ _ _) h
    · exact hno j a (by rw [upd_ne _ _ hjk]; exact ha) h
  · by_cases hjk : j = k
    · subst hjk; exact hrel.clean j q hk
    · rw [upd_ne _ _ hjk] at ha; exact hrel.clean j a ha

end

end

end X86.Conc
