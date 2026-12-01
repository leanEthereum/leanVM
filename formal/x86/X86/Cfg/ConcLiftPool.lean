module

public import X86.Cfg.ConcLiftStart

/-!
# The lifting theorem's simulation: the pool's steps

A step of a thread with no task in progress away from the task's entry is the same step on both machines: an
instruction (`poolInstr`, Kraken's frame property with the private bytes of the tasks in progress as the frame) or an
oracle call (`poolExt`, `OracleExtend`, the tasks' threads kept by `KeepsRunning`).
-/

namespace X86.Conc

open Std X86.End

@[expose] public section

theorem normT_upd {a b : Thread} {c c' : MachineData} {p p' : Int64} (hab : normT (some a) = normT (some b))
    (hc : ({ c with dmem := ∅ } : MachineData) = { c' with dmem := ∅ }) (hp : p = p') :
    normT (some { a with cpu := c, pc := p }) = normT (some { b with cpu := c', pc := p' }) := by
  obtain ⟨_, _, hst, -, hsp⟩ := normT_eq hab ∅
  have := thread_upd_eq hst hsp ({ c with dmem := ∅ }) p
  show some ({ a with cpu := { c with dmem := ∅ }, pc := p } : Thread) =
    some ({ b with cpu := { c' with dmem := ∅ }, pc := p' } : Thread)
  rw [this, hc, hp]

theorem PendAt.status_eq {F : TaskFamily} {m0 : MachineData} {σa σr : CState} {j : Nat} {q : Pend} {ta tr : Thread}
    [Host] (hp : PendAt F m0 σa σr j q ta tr) : tr.status = .run := by
  rw [← hp.same]; exact hp.run

section
variable [Host] {F : TaskFamily} {m0 : MachineData} {x : AState} {σr : CState} {pf : Nat → Option Pend} {N : Nat}

/-- A byte of the two-phase machine's memory is in no task's private bytes. -/
theorem not_privD_of_some (hrel : Rel F m0 x σr pf N) {p : BitVec 64} (hm : (x.1.mem.get? p).isSome) :
    ∀ j q, pf j = some q → ¬ privD F m0 q p := fun j q hq hpd ↦ by
  obtain ⟨_, _, hp'⟩ := hrel.pend j q hq
  rw [(hp'.priv p hpd).2] at hm; exact absurd hm (by decide)

/-- **An instruction of a thread with no task in progress**. -/
theorem poolInstr (hK : KrakenFrame) (hD : KrakenSameDom) (hrel : Rel F m0 x σr pf N) {k : Nat} {ta tr : Thread}
    (hk : pf k = none) (hta : x.1.threads k = some ta) (htr : σr.threads k = some tr) {P : AState → Prop}
    {U : BitVec 64 → Prop} (hU : ∀ p, F.ro m0 p → (m0.dmem.get? p).isSome → ¬ U p)
    (hab : step1 Host.exe (ta.view x.1.mem) fun s' ↦ SameOutside x.1.mem s'.data.dmem U ∧ P (x.1.after k ta s', x.2)) :
    step1 Host.exe (tr.view σr.mem) fun s' ↦ ∃ x', P x' ∧ Rel F m0 x' (σr.after k tr s') pf N := by
  have hn := hrel.thr k hk
  rw [htr, hta] at hn
  obtain ⟨hcpu, hpc', _, _⟩ := normT_eq hn σr.mem
  have hview : tr.view σr.mem = ⟨{ (ta.view x.1.mem).data with dmem := σr.mem }, (ta.view x.1.mem).pc⟩ := by
    show (⟨{ tr.cpu with dmem := σr.mem }, tr.pc⟩ : MachineState) = _
    rw [hcpu, hpc']; rfl
  rw [hview]
  refine step1_imp (view_step hK hD (fun p hp ↦ hrel.out p (not_privD_of_some hrel hp)) hab) ?_
  rintro s' ⟨s0, ⟨hU', hP⟩, hdom, hpcs, hdata, hmem0⟩
  have hmem : ∀ p, s'.data.dmem.get? p =
      if (x.1.mem.get? p).isSome then s0.data.dmem.get? p else σr.mem.get? p := hmem0
  have hdom' : ∀ p, (s0.data.dmem.get? p).isSome ↔ (x.1.mem.get? p).isSome := hdom
  have hnone : ∀ p, ¬ (x.1.mem.get? p).isSome → s0.data.dmem.get? p = none := fun p hp ↦ by
    cases h0 : s0.data.dmem.get? p with
    | none => rfl
    | some v => exact absurd ((hdom' p).mp (by rw [h0]; rfl)) hp
  have hnotm : ∀ p, ¬ (x.1.mem.get? p).isSome → s'.data.dmem.get? p = σr.mem.get? p := fun p hp ↦ by
    rw [hmem p]; simp only [hp, Bool.false_eq_true, ↓reduceIte]
  refine ⟨(x.1.after k ta s0, x.2), hP, hrel.bound, hrel.live, hrel.busy, fun j hj ↦ ?_, fun j q hq ↦ ?_,
    hrel.disj, fun p hno ↦ ?_, fun p hro hm ↦ ?_⟩
  · by_cases hjk : j = k
    · subst hjk
      rw [threads_after_self, threads_after_self]
      refine normT_upd hn ?_ hpcs.symm
      have := congrArg (fun c : MachineData ↦ ({ c with dmem := ∅ } : MachineData)) hdata
      exact this
    · rw [threads_after_ne hjk, threads_after_ne hjk]; exact hrel.thr j hj
  · have hjk : j ≠ k := fun h ↦ by subst h; rw [hk] at hq; cases hq
    obtain ⟨ta', tr', hp'⟩ := hrel.pend j q hq
    refine ⟨ta', tr', { hp' with
      hta := (by rw [threads_after_ne hjk]; exact hp'.hta)
      htr := (by rw [threads_after_ne hjk]; exact hp'.htr)
      priv := fun p hpd ↦ ⟨?_, ?_⟩ }⟩
    · have hm : ¬ (x.1.mem.get? p).isSome := by rw [(hp'.priv p hpd).2]; decide
      show s'.data.dmem.get? p = _
      rw [hnotm p hm]; exact (hp'.priv p hpd).1
    · have hm : ¬ (x.1.mem.get? p).isSome := by rw [(hp'.priv p hpd).2]; decide
      exact hnone p hm
  · show s'.data.dmem.get? p = s0.data.dmem.get? p
    by_cases hm : (x.1.mem.get? p).isSome
    · rw [hmem p]; simp only [hm, ↓reduceIte]
    · rw [hnotm p hm, hnone p hm, hrel.out p hno]
      cases h : x.1.mem.get? p with
      | none => rfl
      | some v => rw [h] at hm; exact absurd rfl hm
  · show s0.data.dmem.get? p = _
    rw [hU' p (hU p hro hm)]; exact hrel.ro p hro hm

/-- **An oracle call of a thread with no task in progress**. -/
theorem poolExt {O : Oracle} (hO : OracleExtend O) (hKR : KeepsRunning O) (hrel : Rel F m0 x σr pf N) {k : Nat}
    (hk : pf k = none) {a : Int64} {P : AState → Prop} {U : BitVec 64 → Prop}
    (hU : ∀ p, F.ro m0 p → (m0.dmem.get? p).isSome → ¬ U p) (hex : ∃ σ', O.call a k x.1 σ')
    (hall : ∀ σ', O.call a k x.1 σ' → SameOutside x.1.mem σ'.mem U ∧ P (σ', x.2)) :
    (∃ σr', O.call a k σr σr') ∧ ∀ σr', O.call a k σr σr' → ∃ x', P x' ∧ Rel F m0 x' σr' pf N := by
  obtain ⟨hexr, hcor⟩ := hO a k x.1 σr (fun p ↦ ∃ j q, pf j = some q ∧ privD F m0 q p) hrel.live (hrel.thr k hk)
    (fun j _ ↦ by
      cases hj : pf j with
      | none => exact .inl (hrel.thr j hj)
      | some q =>
        obtain ⟨ta', tr', hp'⟩ := hrel.pend j q hj
        exact .inr ⟨⟨ta', hp'.hta, hp'.run⟩, ⟨tr', hp'.htr, hp'.status_eq⟩⟩)
    (fun p ⟨j, q, hq, hpd⟩ ↦ by obtain ⟨_, _, hp'⟩ := hrel.pend j q hq; exact (hp'.priv p hpd).2)
    (fun p hp ↦ hrel.out p fun j q hq hpd ↦ hp ⟨j, q, hq, hpd⟩) hex
  refine ⟨hexr, fun σr' hc ↦ ?_⟩
  obtain ⟨σ', hc', hlive, hthrk, hthr, hX, hnX⟩ := hcor σr' hc
  obtain ⟨hU', hP⟩ := hall σ' hc'
  refine ⟨(σ', x.2), hP, hrel.bound, hlive, hrel.busy, fun j hj ↦ ?_, fun j q hq ↦ ?_, hrel.disj,
    fun p hno ↦ hnX p fun ⟨j, q, hq, hpd⟩ ↦ hno j q hq hpd, fun p hro hm ↦ ?_⟩
  · by_cases hjk : j = k
    · subst hjk; exact hthrk
    · exact hthr j hjk (hrel.thr j hj)
  · have hjk : j ≠ k := fun h ↦ by subst h; rw [hk] at hq; cases hq
    obtain ⟨ta', tr', hp'⟩ := hrel.pend j q hq
    refine ⟨ta', tr', { hp' with
      hta := hKR a k x.1 σ' hc' j hjk ta' hp'.hta hp'.run
      htr := hKR a k σr σr' hc j hjk tr' hp'.htr hp'.status_eq
      priv := fun p hpd ↦ ⟨?_, (hX p ⟨j, q, hq, hpd⟩).2⟩ }⟩
    rw [(hX p ⟨j, q, hq, hpd⟩).1]; exact (hp'.priv p hpd).1
  · rw [hU' p (hU p hro hm)]; exact hrel.ro p hro hm

end

end

end X86.Conc
