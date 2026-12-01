module

public import X86.Cfg.ConcLiftDStep

/-!
# The lifting theorem carrying the ghost: a task's start and end

Both are steps of the two-phase machine with no real step. `startD`: a thread with no task in progress at the task's
entry starts it (`TileStartD`); its run on its view begins at the real thread's state, whose registers are the
two-phase thread's (`TaskSpecsS`). `finishD`: a task in progress whose run returned ends (`TileEnd`), its result the
run's final state, its private bytes the real memory's.
-/

namespace X86.Conc

open Std X86.End

@[expose] public section

section
variable [Host] {F : TaskFamily} {m0 : MachineData} {x : DState} {σr : CState} {pf : Nat → Option Pend} {N : Nat}

/-- **A task's start**: the two-phase machine's `TileStartD`, the real machine standing still. -/
theorem startD (hT : TaskSpecsS F) (hd : F.dpre m0) (hrel : RelD F m0 x σr pf N) {k : Nat} {ta : Thread}
    (hk : pf k = none) (hta : x.1.1.threads k = some ta) (hrun : ta.status = .run) (hpc : ta.pc = F.fn)
    {P : DState → Prop} (hst : TileStartD F m0 x k ta P) :
    ∃ x' y, P x' ∧ RelD F m0 x' σr (upd pf k (some y)) (max N (k + 1)) ∧ x'.1.2 = x.1.2 := by
  obtain ⟨hlt, hle, hview, hown, hdirty, hP⟩ := hst
  have hn := hrel.thr k hk
  rw [hta] at hn
  cases htr : σr.threads k with
  | none => rw [htr] at hn; cases hn
  | some tr =>
  rw [htr] at hn
  obtain ⟨_, hpc', hst', -, hsp'⟩ := normT_eq hn σr.mem
  let m1 : MachineData := { ta.cpu with dmem := restrictTo x.1.1.mem (viewOf F m0 ta.cpu) }
  refine ⟨(x.1, setB x.2 k true), (m1, ⟨m1, F.fn⟩), hP, ⟨fun j hj ↦ ?_, hrel.live, fun j ↦ ?_, fun j hj ↦ ?_,
    fun j a ha ↦ ?_, fun p hno ↦ ?_, hrel.ro, hrel.roOwn, fun j a ha ↦ ?_⟩, rfl⟩
  · have hjk : j ≠ k := by omega
    rw [upd_ne _ _ hjk]; exact hrel.bound j (by omega)
  · by_cases hjk : j = k
    · subst hjk; simp only [setB, upd, ↓reduceIte, Option.isSome_some]
    · simp only [setB, upd, hjk, ↓reduceIte]; exact hrel.busy j
  · have hjk : j ≠ k := fun h ↦ by subst h; rw [upd_self] at hj; cases hj
    rw [upd_ne _ _ hjk] at hj
    exact hrel.thr j hj
  · by_cases hjk : j = k
    · subst hjk; rw [upd_self] at ha; cases ha
      refine ⟨ta, tr, ⟨hta, hrun, hpc, rfl, hlt, hle, hview, htr, thread_upd_eq hst'.symm hsp'.symm _ _,
        hpc'.trans hpc, (normT_eq hn _).1, pend_evS (hT m0 hd _ _ hlt hle m1 hview), fun _ ↦ Iff.rfl,
        fun _ _ ↦ rfl, fun p hpd ↦ ?_⟩⟩
      have hV : viewOf F m0 ta.cpu p := .inr hpd.1
      have hm : m1.dmem.get? p = x.1.1.mem.get? p := rget_of hV
      have hs : (x.1.1.mem.get? p).isSome := by rw [← hm]; exact hpd.2
      have ho := hown p hpd.1 hs
      refine ⟨?_, hs, ho⟩
      show σr.mem.get? p = m1.dmem.get? p
      rw [hm]
      exact hrel.out p fun j' q hq hpd' ↦ by
        have := (hrel.own hq hpd').symm.trans ho
        obtain rfl := Owner.thread.inj this
        rw [hk] at hq; cases hq
    · rw [upd_ne _ _ hjk] at ha
      exact hrel.pend j a ha
  · refine hrel.out p fun j q hq hpd ↦ hno j q ?_ hpd
    have hjk : j ≠ k := fun h ↦ by subst h; rw [hk] at hq; cases hq
    rw [upd_ne _ _ hjk]; exact hq
  · by_cases hjk : j = k
    · subst hjk; exact hdirty
    · rw [upd_ne _ _ hjk] at ha; exact hrel.clean j a ha

/-- **A task's end**: the run returned, the two-phase machine's `TileEnd` with the run's result. -/
theorem finishD (hTD : TileDisjoint F) (hd : F.dpre m0) (hrel : RelD F m0 x σr pf N) {k : Nat} {q : Pend}
    (hk : pf k = some q) (hq : pQ F q) {P : DState → Prop}
    (hend : ∀ ta, x.1.1.threads k = some ta → TileEnd F m0 (x.1.1, x.2) k ta fun y ↦ P ((y.1, x.1.2), y.2)) :
    ∃ x', P x' ∧ RelD F m0 x' σr (upd pf k none) N ∧ x'.1.2 = x.1.2 := by
  obtain ⟨ta, tr, hp⟩ := hrel.pend k q hk
  have hs : sOf q.1 = sOf ta.cpu := by rw [← hp.cpu]; rfl
  have he : eOf q.1 = eOf ta.cpu := by rw [← hp.cpu]; rfl
  have hreg : ta.cpu.regs = q.1.regs := by have e := congrArg MachineData.regs hp.cpu; exact e
  have hpr : ∀ p, privOf F m0 ta.cpu p ↔ privOf F m0 q.1 p := privOf_congr hreg
  let σ' : CState := ⟨liftView x.1.1.mem (privD F m0 q) (restrictTo σr.mem (privD F m0 q)),
    setThread x.1.1.threads k { ta with cpu := tr.cpu, pc := retOf q.1 }, x.1.1.live⟩
  have hσ1 : ∀ p, privD F m0 q p → σ'.mem.get? p = σr.mem.get? p := fun p h ↦ by
    show (liftView _ (privD F m0 q) _).get? p = _
    rw [liftView_of h, rget_of h]
  have hσ2 : ∀ p, ¬ privD F m0 q p → σ'.mem.get? p = x.1.1.mem.get? p := fun p h ↦ liftView_not h (rget_not h)
  have hP := hend ta hp.hta q.1 q.2.data tr.cpu hp.cpu (by rw [← hs, ← he]; exact hp.view)
    (by rw [← hs, ← he]; exact hq.2.2) hq.2.1 hp.dom (fun p h ↦ hp.keep p fun h' ↦ h ((hpr p).mpr h')) hp.rcpu σ'
    rfl rfl
    (fun p h1 h2 ↦ by
      have hpd : privD F m0 q p := ⟨(hpr p).mp h1, h2⟩
      rw [hσ1 p hpd]; exact (hp.priv p hpd).1)
    (fun p h ↦ hσ2 p fun hpd ↦ h ⟨(hpr p).mpr hpd.1, hpd.2⟩)
  refine ⟨_, hP, ⟨fun j hj ↦ ?_, hrel.live, fun j ↦ ?_, fun j hj ↦ ?_, fun j q' hq' ↦ ?_, fun p hno ↦ ?_,
    fun p hro hm ↦ ?_, hrel.roOwn, fun j q' hq' ↦ ?_⟩, rfl⟩
  · by_cases hjk : j = k
    · subst hjk; exact upd_self _ _ _
    · rw [upd_ne _ _ hjk]; exact hrel.bound j hj
  · by_cases hjk : j = k
    · subst hjk; simp only [setB, upd, ↓reduceIte, Option.isSome_none]
    · simp only [setB, upd, hjk, ↓reduceIte]; exact hrel.busy j
  · by_cases hjk : j = k
    · subst hjk
      have ht : ({ ta with cpu := tr.cpu, pc := retOf q.1 } : Thread) = tr := by
        rw [← hq.1, ← hp.rpc]; exact hp.same
      show normT (σr.threads j) = normT (setThread x.1.1.threads j _ j)
      simp only [setThread, ↓reduceIte, ht, hp.htr]
    · rw [upd_ne _ _ hjk] at hj
      show _ = normT (setThread x.1.1.threads k _ j)
      simp only [setThread, hjk, ↓reduceIte]; exact hrel.thr j hj
  · have hjk : j ≠ k := fun h ↦ by subst h; rw [upd_self] at hq'; cases hq'
    rw [upd_ne _ _ hjk] at hq'
    obtain ⟨ta', tr', hp'⟩ := hrel.pend j q' hq'
    refine ⟨ta', tr', { hp' with
      hta := (by show setThread x.1.1.threads k _ j = _; simp only [setThread, hjk, ↓reduceIte]; exact hp'.hta)
      priv := fun p hpd ↦ ?_ }⟩
    obtain ⟨h1, h2, h3⟩ := hp'.priv p hpd
    exact ⟨h1, by rw [hσ2 p (hrel.disj hjk hq' hk p hpd)]; exact h2, h3⟩
  · by_cases hpq : privD F m0 q p
    · exact (hσ1 p hpq).symm
    · rw [hσ2 p hpq]
      refine hrel.out p fun j q' hq' hpd ↦ ?_
      by_cases hjk : j = k
      · subst hjk; rw [hk] at hq'; cases hq'; exact hpq hpd
      · exact hno j q' (by rw [upd_ne _ _ hjk]; exact hq') hpd
  · rw [hσ2 p fun hpd ↦ privOf_not_ro hTD hd hp.view hp.lt hp.le hpd.1 hro]; exact hrel.ro p hro hm
  · have hjk : j ≠ k := fun h ↦ by subst h; rw [upd_self] at hq'; cases hq'
    rw [upd_ne _ _ hjk] at hq'; exact hrel.clean j q' hq'

end

end

end X86.Conc
