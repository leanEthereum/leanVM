module

public import X86.Pilot.T0Rel
public import X86.Cfg.PoolRelRuns

/-!
# Thread 0's lift around other threads with pending local runs

`T0Lift.around` measures the other threads by a number. An idle worker between two sites carries its pending run
only as a derivation (`Eventually lstep Lq`), so here the other threads are measured as `PoolCompose.eventually_runs`
measures them: an outer number `c` and finitely many pending runs `f`; each step of another thread lowers `c`, or
keeps it and moves one run along the step its derivation chose (`M`, whose states reach the run's site:
`PoolRelRuns.eventually_runsE`).

* `aroundR`: `around` with that measure.
* `lift_stepR`, `lift_stepGR`: `T0Lift.lift_step` and `T0Rel.lift_stepG` with that measure, the relation `R` unchanged
  and the measure's state `W` existential at every related state (`hW`).
-/

namespace X86.Pilot.T0Around

open Std X86 X86.Conc X86.Conc.Rel X86.Pilot.T0Lift X86.Pilot.T0Rel

@[expose] public section

/-- Measures with a bottom: `none` below every `some n`. -/
def optR (a b : Option Nat) : Prop := a.elim 0 (· + 1) < b.elim 0 (· + 1)

theorem optR_wf : WellFounded optR := InvImage.wf (fun a : Option Nat ↦ a.elim 0 (· + 1)) Nat.lt_wfRel.wf

/-- The other threads' steps from a measured state: a related state with the outer measure lower, or the same
with one pending run moved along its chosen step. -/
def Lower {α : Type} (Lq : α → Prop) (W : CState × Ghost → Nat → (Nat → Option α) → Prop) (c : Nat)
    (f : Nat → Option α) (M : Nat → α → Prop) (y : CState × Ghost) : Prop :=
  ∃ c' f', W y c' f' ∧ (c' < c ∨ c' = c ∧ ∃ k a b, f k = some a ∧ ¬ Lq a ∧ M k b ∧ f' = upd f k (some b))

section
variable [Host]

/-- **The other threads around one step of thread 0**, measured by a number and pending runs. -/
theorem aroundR {O : Oracle} {α : Type} {lst : α → (α → Prop) → Prop} {Lq : α → Prop}
    {S : CState × Ghost → Nat → (Nat → Option α) → Prop} {P : CState × Ghost → Prop}
    (hfin : ∀ x c f, S x c f → (∃ N, ∀ k, N ≤ k → f k = none) ∧ ∀ k a, f k = some a → Eventually lst Lq a)
    (hen : ∀ x c f, S x c f → Enabled x.1 0)
    (hw : ∀ x c f, S x c f → ∀ M : Nat → α → Prop,
      (∀ k a, f k = some a → ¬ Lq a → lst a (M k) ∧ ∀ b, M k b → Eventually lst Lq b) →
      ∀ i, i ≠ 0 → Enabled x.1 i → dexec3 O x.1 x.2 i (Lower Lq S c f M))
    (h0 : ∀ x c f, S x c f → dexec3 O x.1 x.2 0 P) :
    ∀ x c f, S x c f → DEventually3 O P x := by
  intro x c f hS
  let I : CState × Ghost → Option Nat → (Nat → Option α) → Prop := fun y o g ↦
    (o = none ∧ P y ∧ ∀ k, g k = none) ∨ ∃ n, o = some n ∧ S y n g
  refine eventually_runsE (step := dstep3 O) (Q := P) optR_wf (lstep := lst) (Lq := Lq) I ?_ ?_ x (some c) f
    (.inr ⟨c, rfl, hS⟩)
  · rintro y o g (⟨-, -, hg⟩ | ⟨n, -, hS'⟩)
    · exact ⟨⟨0, fun k _ ↦ hg k⟩, fun k a h ↦ by rw [hg k] at h; cases h⟩
    · exact hfin y n g hS'
  · rintro y o g (⟨-, hP, -⟩ | ⟨n, rfl, hS'⟩) hQ M hM
    · exact absurd hP hQ
    refine ⟨⟨0, hen y n g hS'⟩, fun i hi ↦ ?_⟩
    by_cases h : i = 0
    · subst h
      exact dexec3_imp (fun z hz ↦ ⟨none, fun _ ↦ none, .inl ⟨rfl, hz, fun _ ↦ rfl⟩, .inl (by simp [optR])⟩)
        (h0 y n g hS')
    · refine dexec3_imp (fun z ⟨c', f', hS'', hlt⟩ ↦ ⟨some c', f', .inr ⟨c', rfl, hS''⟩, ?_⟩)
        (hw y n g hS' M hM i h hi)
      rcases hlt with hlt | ⟨rfl, hr⟩
      · exact .inl (by simp [optR]; omega)
      · exact .inr ⟨rfl, hr⟩

end

section
variable [XHostV]

/-- **`lift_step` with the other threads measured by a number and pending runs** (`W`, existential at each related
state). -/
theorem lift_stepR {O : Oracle} {α : Type} {lst : α → (α → Prop) → Prop} {Lq : α → Prop}
    {R : MachineState → CState × Ghost → Prop} {W : CState × Ghost → Nat → (Nat → Option α) → Prop}
    (hen : ∀ s x, R s x → Enabled x.1 0) (hW : ∀ s x, R s x → ∃ c f, W x c f)
    (hfin : ∀ x c f, W x c f → (∃ N, ∀ k, N ≤ k → f k = none) ∧ ∀ k a, f k = some a → Eventually lst Lq a)
    (hw : ∀ s x c f, R s x → W x c f → ∀ M : Nat → α → Prop,
      (∀ k a, f k = some a → ¬ Lq a → lst a (M k) ∧ ∀ b, M k b → Eventually lst Lq b) →
      ∀ i, i ≠ 0 → Enabled x.1 i → dexec3 O x.1 x.2 i (Lower Lq (fun y c f ↦ R s y ∧ W y c f) c f M))
    (h0 : ∀ s x mid, R s x → XHost0.ext s.pc = none → step1 Host.exe s mid →
      dexec3 O x.1 x.2 0 fun y ↦ ∃ s', mid s' ∧ R s' y)
    (hext : ∀ s x mid c, R s x → XHost0.ext s.pc = some c → extCall c s mid →
      DEventually3 O (fun y ↦ (∃ s', mid s' ∧ R s' y) ∨ Aborted y.1) x) :
    ∀ s x mid, R s x → stepX s mid → DEventually3 O (fun y ↦ (∃ s', mid s' ∧ R s' y) ∨ Aborted y.1) x := by
  intro s x mid hR hs
  unfold stepX at hs
  cases hc : XHost0.ext s.pc with
  | some c =>
    rw [hc] at hs
    exact hext s x mid c hR hc hs
  | none =>
    rw [hc] at hs
    obtain ⟨c0, f0, hW0⟩ := hW s x hR
    exact aroundR (S := fun y c f ↦ R s y ∧ W y c f) (fun y c f h ↦ hfin y c f h.2) (fun y c f h ↦ hen s y h.1)
      (fun y c f h ↦ hw s y c f h.1 h.2)
      (fun y c f h ↦ dexec3_imp (fun _ h ↦ .inl h) (h0 s y mid h.1 hc hs)) x c0 f0 ⟨hR, hW0⟩

/-- **`lift_stepG` with the other threads measured by a number and pending runs.** -/
theorem lift_stepGR {O : Oracle} {Gd : MachineState → Prop} {α : Type} {lst : α → (α → Prop) → Prop}
    {Lq : α → Prop} {R : MachineState → CState × Ghost → Prop} {W : CState × Ghost → Nat → (Nat → Option α) → Prop}
    (hen : ∀ s x, R s x → Enabled x.1 0) (hW : ∀ s x, R s x → ∃ c f, W x c f)
    (hfin : ∀ x c f, W x c f → (∃ N, ∀ k, N ≤ k → f k = none) ∧ ∀ k a, f k = some a → Eventually lst Lq a)
    (hw : ∀ s x c f, R s x → W x c f → ∀ M : Nat → α → Prop,
      (∀ k a, f k = some a → ¬ Lq a → lst a (M k) ∧ ∀ b, M k b → Eventually lst Lq b) →
      ∀ i, i ≠ 0 → Enabled x.1 i → dexec3 O x.1 x.2 i (Lower Lq (fun y c f ↦ R s y ∧ W y c f) c f M))
    (h0 : ∀ s x mid, R s x → XHost0.ext s.pc = none → Gd s → step1 Host.exe s mid →
      dexec3 O x.1 x.2 0 fun y ↦ ∃ s', mid s' ∧ R s' y)
    (hext : ∀ s x mid c, R s x → XHost0.ext s.pc = some c → extCall c s mid →
      DEventually3 O (fun y ↦ (∃ s', mid s' ∧ R s' y) ∨ Aborted y.1) x) :
    ∀ s x mid, R s x → stepG Gd s mid → DEventually3 O (fun y ↦ (∃ s', mid s' ∧ R s' y) ∨ Aborted y.1) x := by
  intro s x mid hR ⟨hs, hg⟩
  unfold stepX at hs
  cases hc : XHost0.ext s.pc with
  | some c =>
    rw [hc] at hs
    exact hext s x mid c hR hc hs
  | none =>
    rw [hc] at hs
    obtain ⟨c0, f0, hW0⟩ := hW s x hR
    exact aroundR (S := fun y c f ↦ R s y ∧ W y c f) (fun y c f h ↦ hfin y c f h.2) (fun y c f h ↦ hen s y h.1)
      (fun y c f h ↦ hw s y c f h.1 h.2)
      (fun y c f h ↦ dexec3_imp (fun _ h ↦ .inl h) (h0 s y mid h.1 hc (hg hc) hs)) x c0 f0 ⟨hR, hW0⟩

end

end

end X86.Pilot.T0Around
