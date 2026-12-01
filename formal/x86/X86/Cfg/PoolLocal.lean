module

public import X86.Cfg.ConcLiftDStep
public import X86.Cfg.PoolDexec

/-!
# A pool thread's local step: Kraken's step over its own bytes

Between two shared accesses a pool thread runs instructions that read and write only its own bytes (its stack, its
`IN_TASK` byte). Its local state is its registers over the memory restricted to its own bytes (`locOf`), which no
other thread's step changes. A step of that state (a walk's step) is the disciplined machine's step of the thread
(`dexec_local`): Kraken's step on the thread's larger view has the same outcome on the own bytes (`KrakenFrame`), its
entry stores only own bytes (`KrakenStores`), so the ghost is kept. Another thread's step keeps it (`locOf_congr`).
-/

namespace X86.Conc

open Std

@[expose] public section

/-- Thread `j`'s own bytes. -/
def ownOf (g : Ghost) (j : Nat) (p : BitVec 64) : Prop := g.own p = .thread j

/-- **Thread `j`'s local state**: its registers over its own bytes. -/
noncomputable def locOf (σ : CState) (g : Ghost) (j : Nat) (t : Thread) : MachineState :=
  t.view (restrictTo σ.mem (ownOf g j))

/-- **Another thread's step keeps a thread's local state**: its own bytes keep their values and their owner. -/
theorem locOf_congr {σ σ' : CState} {g g' : Ghost} {j : Nat} (t : Thread)
    (hm : ∀ p, g.own p = .thread j → σ'.mem[p]? = σ.mem[p]?) (ho : ∀ p, g'.own p = .thread j ↔ g.own p = .thread j) :
    locOf σ' g' j t = locOf σ g j t := by
  unfold locOf
  congr 1
  refine mem_ext fun p ↦ ?_
  by_cases h : ownOf g j p
  · rw [rget_of ((ho p).mpr h), rget_of h, ExtHashMap.get?_eq_getElem?, ExtHashMap.get?_eq_getElem?]
    exact hm p h
  · rw [rget_not (fun h' ↦ h ((ho p).mp h')), rget_not h]

variable [Host]

/-- **A local step**: a step of the thread's local state, at an instruction that is no external call and not locked,
is a disciplined step of the thread with the ghost kept, its memory the old one with the step's own bytes. -/
theorem dexec_local (hK : KrakenFrame) (hD : KrakenSameDom) (hS : KrakenStores) {O : Oracle} {σ : CState}
    {g : Ghost} {j : Nat} {t : Thread} (ht : σ.threads j = some t) (hx : ¬ O.isExt t.pc)
    (hl : lockedAt t.pc = false) {mid : MachineState → Prop} (h : step1 Host.exe (locOf σ g j t) mid)
    {P : CState × Ghost → Prop}
    (hP : ∀ s0, mid s0 → (∀ p, (s0.data.dmem.get? p).isSome ↔ ((restrictTo σ.mem (ownOf g j)).get? p).isSome) →
      P (σ.after j t ⟨{ s0.data with dmem := liftView σ.mem (ownOf g j) s0.data.dmem }, s0.pc⟩, g)) :
    dexec O σ g j P := by
  intro t' ht' _
  obtain rfl := Option.some.inj (ht.symm.trans ht')
  refine ⟨fun hx' ↦ absurd hx' hx, fun _ hl' ↦ absurd hl' (by rw [hl]; decide), fun _ _ ↦ ?_⟩
  let V0 := restrictTo σ.mem (ownOf g j)
  let V := restrictTo σ.mem (accOf g j t)
  have hown : ∀ p, ownOf g j p → accOf g j t p := fun p h ↦ .inl h
  have hsub : ∀ p, ((t.view V0).data.dmem.get? p).isSome → V.get? p = (t.view V0).data.dmem.get? p := by
    intro p hp
    by_cases ho : ownOf g j p
    · show V.get? p = V0.get? p
      rw [rget_of (hown p ho), rget_of ho]
    · exact absurd hp (by show ¬ (V0.get? p).isSome; rw [rget_not ho]; decide)
  have h2 := (hS t V0 mid h).1
  refine step1_imp (view_step hK hD (s := t.view V0) hsub h2) ?_
  rintro s' ⟨s0, ⟨hmid, hwr⟩, hdom, hpc, hdata, hmem⟩
  have hmem' : ∀ p, s'.data.dmem.get? p = if (V0.get? p).isSome then s0.data.dmem.get? p else V.get? p := hmem
  have hs0n : ∀ p, ¬ ownOf g j p → s0.data.dmem.get? p = none := fun p ho ↦ by
    cases h0 : s0.data.dmem.get? p with
    | none => rfl
    | some v =>
      have := (hdom p).mp (by rw [h0]; rfl)
      exact absurd this (by show ¬ (V0.get? p).isSome; rw [rget_not ho]; decide)
  have hok : OwnedEntry g j (entryOf t V s'.data.dmem) := by
    intro p hpe
    have hwt := written_of_mem_entry hpe
    rw [written_eq] at hwt
    refine Classical.byContradiction fun hno ↦ ?_
    rcases Bool.or_eq_true_iff.mp hwt with hn | hc
    · have hin := hwr p (by rw [written_eq, hn, Bool.true_or])
      have : (V0.get? p).isSome := isSome_iff_mem.mpr hin
      rw [rget_not hno] at this
      cases this
    · have hne : s'.data.dmem.get? p ≠ V.get? p := by
        rw [ExtHashMap.get?_eq_getElem?, ExtHashMap.get?_eq_getElem?]; exact of_decide_eq_true hc
      rw [hmem' p, rget_not hno] at hne
      exact hne rfl
  have hL : liftView σ.mem (accOf g j t) s'.data.dmem = liftView σ.mem (ownOf g j) s0.data.dmem := by
    refine mem_ext fun p ↦ ?_
    by_cases ho : ownOf g j p
    · rw [liftView_of (hown p ho), liftView_of ho, hmem' p]
      by_cases hv : (V0.get? p).isSome
      · simp only [hv, ↓reduceIte]
      · simp only [hv, Bool.false_eq_true, ↓reduceIte]
        have hv' : V0.get? p = none := by cases h' : V0.get? p <;> simp_all
        rw [rget_of (hown p ho), ← rget_of ho (m := σ.mem), hv']
        cases h0 : s0.data.dmem.get? p with
        | none => rfl
        | some w => exact absurd ((hdom p).mp (by rw [h0]; rfl)) hv
    · rw [liftView_not ho (hs0n p ho)]
      by_cases ha : accOf g j t p
      · rw [liftView_of ha, hmem' p, rget_not ho]
        simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
        exact rget_of ha
      · refine liftView_not ha ?_
        rw [hmem' p, rget_not ho]
        simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
        exact rget_not ha
  refine ⟨.inl hok, ?_⟩
  rw [setDirty_owned hok, hL, ← hpc]
  have hc : ({ s'.data with dmem := liftView σ.mem (ownOf g j) s0.data.dmem } : MachineData) =
      { s0.data with dmem := liftView σ.mem (ownOf g j) s0.data.dmem } := by
    rw [← hdata]
  rw [hc]
  exact hP s0 hmid hdom

end

end X86.Conc
