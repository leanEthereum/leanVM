module

public import X86.Cfg.ConcLiftPool

/-!
# The lifting theorem's simulation: a task's end, the start and the goal

`finish`: a task in progress whose run has returned is ended by the two-phase machine's `TileEnd`, with no real step:
its result is the run's final state, its private bytes the real memory's. `rel_init`: at `dispatch`'s entry the
machines are related with no task in progress. `goal_of`: where the two-phase machine reaches `dispatch`'s return
with no busy thread, the real machine has reached it.
-/

namespace X86.Conc

open Std X86.End

@[expose] public section

section
variable [Host] {F : TaskFamily} {m0 : MachineData} {x : AState} {σr : CState} {pf : Nat → Option Pend} {N : Nat}

/-- **A task's end**: the run returned, the two-phase machine's `TileEnd` with the run's result. -/
theorem finish (hTD : TileDisjoint F) (hd : F.dpre m0) (hrel : Rel F m0 x σr pf N) {k : Nat} {q : Pend}
    (hk : pf k = some q) (hq : pQ F q) {P : AState → Prop}
    (hend : ∀ ta, x.1.threads k = some ta → TileEnd F m0 x k ta P) :
    ∃ x', P x' ∧ Rel F m0 x' σr (upd pf k none) N := by
  obtain ⟨ta, tr, hp⟩ := hrel.pend k q hk
  have hs : sOf q.1 = sOf ta.cpu := by rw [← hp.cpu]; rfl
  have he : eOf q.1 = eOf ta.cpu := by rw [← hp.cpu]; rfl
  have hreg : ta.cpu.regs = q.1.regs := by have e := congrArg MachineData.regs hp.cpu; exact e
  have hpr : ∀ p, privOf F m0 ta.cpu p ↔ privOf F m0 q.1 p := privOf_congr hreg
  let O' : BitVec 64 → Prop := fun p ↦ ∃ j q', j ≠ k ∧ pf j = some q' ∧ privD F m0 q' p
  let σ' : CState :=
    ⟨restrictTo σr.mem fun p ↦ ¬ O' p, setThread x.1.threads k { ta with cpu := tr.cpu, pc := retOf q.1 }, x.1.live⟩
  have hnoO : ∀ p, privD F m0 q p → ¬ O' p := fun p hpd ⟨j, q', hjk, hq', hpd'⟩ ↦
    hrel.disj k j q q' (Ne.symm hjk) hk hq' p hpd hpd'
  have hσ'O : ∀ p, O' p → σ'.mem.get? p = none := fun p ho ↦ rget_not fun h ↦ h ho
  have hP := hend ta hp.hta q.1 q.2.data tr.cpu hp.cpu (by rw [← hs, ← he]; exact hp.view)
    (by rw [← hs, ← he]; exact hq.2.2) hq.2.1 hp.dom (fun p h ↦ hp.keep p fun h' ↦ h ((hpr p).mpr h')) hp.rcpu σ'
    rfl rfl
    (fun p h1 h2 ↦ by
      have hpd : privD F m0 q p := ⟨(hpr p).mp h1, h2⟩
      show (restrictTo σr.mem _).get? p = _
      rw [rget_of (hnoO p hpd)]; exact (hp.priv p hpd).1)
    (fun p h ↦ by
      show (restrictTo σr.mem _).get? p = _
      by_cases ho : O' p
      · obtain ⟨j, q', _, hq', hpd'⟩ := ho
        obtain ⟨_, _, hp'⟩ := hrel.pend j q' hq'
        rw [rget_not fun h ↦ h ⟨j, q', ‹_›, hq', hpd'⟩, (hp'.priv p hpd').2]
      · rw [rget_of ho]
        refine hrel.out p fun j q' hq' hpd' ↦ ?_
        by_cases hjk : j = k
        · subst hjk; rw [hk] at hq'; cases hq'; exact h ⟨(hpr p).mpr hpd'.1, hpd'.2⟩
        · exact ho ⟨j, q', hjk, hq', hpd'⟩)
  refine ⟨_, hP, fun j hj ↦ ?_, hrel.live, fun j ↦ ?_, fun j hj ↦ ?_, fun j q' hq' ↦ ?_, ?_, fun p hno ↦ ?_,
    fun p hro hm ↦ ?_⟩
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
      show normT (σr.threads j) = normT (setThread x.1.threads j _ j)
      simp only [setThread, ↓reduceIte, ht, hp.htr]
    · rw [upd_ne _ _ hjk] at hj
      show _ = normT (setThread x.1.threads k _ j)
      simp only [setThread, hjk, ↓reduceIte]; exact hrel.thr j hj
  · have hjk : j ≠ k := fun h ↦ by subst h; rw [upd_self] at hq'; cases hq'
    rw [upd_ne _ _ hjk] at hq'
    obtain ⟨ta', tr', hp'⟩ := hrel.pend j q' hq'
    refine ⟨ta', tr', { hp' with
      hta := (by show setThread x.1.threads k _ j = _; simp only [setThread, hjk, ↓reduceIte]; exact hp'.hta)
      priv := fun p hpd ↦ ⟨(hp'.priv p hpd).1, hσ'O p ⟨j, q', hjk, hq', hpd⟩⟩ }⟩
  · intro j j' a b hne ha hb
    have hjk : j ≠ k := fun h ↦ by subst h; rw [upd_self] at ha; cases ha
    have hjk' : j' ≠ k := fun h ↦ by subst h; rw [upd_self] at hb; cases hb
    rw [upd_ne _ _ hjk] at ha; rw [upd_ne _ _ hjk'] at hb
    exact hrel.disj j j' a b hne ha hb
  · show _ = (restrictTo σr.mem _).get? p
    rw [rget_of fun ⟨j, q', hjk, hq', hpd⟩ ↦ hno j q' (by rw [upd_ne _ _ hjk]; exact hq') hpd]
  · have hno : ∀ j q', pf j = some q' → ¬ privD F m0 q' p := fun j q' hq' hpd ↦ by
      obtain ⟨_, _, hp'⟩ := hrel.pend j q' hq'
      exact privOf_not_ro hTD hd hp'.view hp'.lt hp'.le hpd.1 hro
    show (restrictTo σr.mem _).get? p = _
    rw [rget_of fun ⟨j, q', _, hq', hpd⟩ ↦ hno j q' hq' hpd, hrel.out p hno]; exact hrel.ro p hro hm

/-- **At `dispatch`'s entry** the machines are related, no task in progress. -/
theorem rel_init (σ : CState) (t : Thread) : Rel F (dstate σ t) (σ, fun _ ↦ false) σ (fun _ ↦ none) 0 :=
  ⟨fun _ _ ↦ rfl, rfl, fun _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ h ↦ (by cases h), fun _ _ _ _ _ h ↦ (by cases h),
    fun _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

/-- **The goal**: with no busy thread the machines agree up to the threads' memory field. -/
theorem goal_of {P : PoolModel} {D : Nat} {σ : CState} {i : Nat} {t : Thread} (hN : InvNorm P)
    (hrel : Rel F m0 x σr pf N) (hnb : ∀ j, x.2 j = false) (hg : DispatchPost P F D σ i t x.1) :
    DispatchPost P F D σ i t σr := by
  have hpf : ∀ j, pf j = none := fun j ↦ by
    have := hrel.busy j; rw [hnb j] at this
    cases h : pf j with
    | none => rfl
    | some _ => rw [h] at this; cases this
  have hmem : σr.mem = x.1.mem := mem_ext fun p ↦ hrel.out p fun j q hq ↦ by rw [hpf j] at hq; cases hq
  have hthr : ∀ j, normT (σr.threads j) = normT (x.1.threads j) := fun j ↦ hrel.thr j (hpf j)
  obtain ⟨hinv, huses⟩ := hN x.1 σr hmem hrel.live hthr
  obtain ⟨t', ht', hst, hpc, hrsp, hcs, hdf, hI, hJ, hfr⟩ := hg
  have hi := hthr i
  rw [ht'] at hi
  cases hti : σr.threads i with
  | none => rw [hti] at hi; cases hi
  | some t'' =>
    rw [hti] at hi
    obtain ⟨hcpu, hpc', hst', _⟩ := normT_eq hi x.1.mem
    have hreg : t''.cpu.regs = t'.cpu.regs := by have e := congrArg MachineData.regs hcpu; exact e
    have hdf' : t''.cpu.df = t'.cpu.df := by have e := congrArg MachineData.df hcpu; exact e
    refine ⟨t'', hti, by rw [hst']; exact hst, by rw [hpc']; exact hpc, ?_, fun r hr ↦ ?_, by rw [hdf']; exact hdf,
      hinv hI, ?_, fun p hp hno ↦ ?_⟩
    · show t''.cpu.regs.get64 .rsp = _; rw [hreg]; exact hrsp
    · rw [hreg]; exact hcs r hr
    · have : dstate σr t'' = dstate x.1 t' := by
        show ({ t''.cpu with dmem := σr.mem } : MachineData) = { t'.cpu with dmem := x.1.mem }
        rw [hmem]; exact hcpu
      rw [this]; exact hJ
    · rw [hmem]
      refine hfr p hp fun h ↦ hno ?_
      rcases h with h | h | h | h
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr ((huses p).mpr h)))

end

end

end X86.Conc
