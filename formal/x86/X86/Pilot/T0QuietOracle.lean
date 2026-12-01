module

public import X86.Cfg.EndOracleFacts

/-!
# Where `endOracle` can abort (`Quiet`'s external calls)

Only `pthread_create` and an allocation other than `free` abort, and each can abort wherever it has an outcome: the
Abort outcome needs only what every outcome needs (`abortEverywhere_endOracle`). So a call that aborts from some
state with no aborted thread has Abort among its outcomes from every state where it has one. A worker's call at a
parked state has no aborting outcome, so the same call aborts from no TSO state.
-/

namespace X86.Pilot.T0QuietOracle

open Std X86 X86.Conc

@[expose] public section

/-- **A call that can abort can abort wherever it has an outcome.** -/
def AbortEverywhere (O : Oracle) : Prop :=
  ∀ a i σ σ', O.call a i σ σ' → ¬ Aborted σ → Aborted σ' →
    ∀ σ2 σ2', O.call a i σ2 σ2' → ∃ t, σ2.threads i = some t ∧ O.call a i σ2 (abortAt σ2 i t)

theorem aborted_abortAt (σ : CState) (i : Nat) (t : Thread) : Aborted (abortAt σ i t) :=
  ⟨i, { t with status := .aborted }, by simp [abortAt, setThread], rfl⟩

theorem not_aborted_setThread {σ σ' : CState} {i : Nat} {t' : Thread} (hna : ¬ Aborted σ)
    (hth : σ'.threads = setThread σ.threads i t') (hs : t'.status ≠ .aborted) : ¬ Aborted σ' := by
  rintro ⟨k, u, hk, hu⟩
  rw [hth] at hk
  by_cases hki : k = i
  · subst hki
    simp only [setThread, ↓reduceIte, Option.some.injEq] at hk
    subst hk
    exact hs hu
  · rw [setThread_ne hki] at hk
    exact hna ⟨k, u, hk, hu⟩

theorem not_aborted_wake {σ σ' : CState} {i : Nat} {t' : Thread} {a : BitVec 64} (hna : ¬ Aborted σ)
    (hth : σ'.threads = setThread (wakeThreads a σ.threads) i t') (hs : t'.status ≠ .aborted) :
    ¬ Aborted σ' := by
  refine not_aborted_setThread (σ := { σ with threads := wakeThreads a σ.threads }) ?_ hth hs
  rintro ⟨k, u, hk, hu⟩
  simp only [wakeThreads] at hk
  cases h : σ.threads k with
  | none => rw [h] at hk; cases hk
  | some u0 =>
    rw [h, Option.map_some, Option.some.injEq] at hk
    subst hk
    refine hna ⟨k, u0, h, ?_⟩
    revert hu
    unfold wakeStatus
    split
    · split <;> simp
    · exact id

section
variable [Labels]

/-- **`endOracle` can abort wherever it has an outcome**, at an address where it can abort at all. -/
theorem abortEverywhere_endOracle (stk : Nat) (img : List UInt8) (errno : BitVec 64 → BitVec 64 → Prop)
    (stack : Nat) : AbortEverywhere (endOracle stk img errno stack) := by
  intro a i σ σ' ⟨c1, c2⟩ hna hab σ2 σ2' ⟨d1, d2⟩
  by_cases hp : (poolOracleR stk img errno stack binPoolExt).isExt a
  · obtain ⟨⟨f, t, hf, ht, hE⟩, -⟩ := c1 hp
    obtain ⟨⟨f2, t2, hf2, ht2, hE2⟩, hR2⟩ := d1 hp
    rw [hf] at hf2
    cases hf2
    cases f with
    | create => exact ⟨t2, ht2, fun _ ↦ ⟨⟨.create, t2, hf, ht2, hE2.1, .inr rfl⟩, hR2⟩, fun h ↦ absurd hp h⟩
    | syscall =>
      exfalso
      obtain ⟨-, -, ⟨-, -, v, -, t', hth, h1, h2⟩ | ⟨-, -, t', hth, hr⟩⟩ := hE
      · refine not_aborted_setThread hna hth ?_ hab
        by_cases hv : v = futexVal t
        · rcases h1 hv with h | h
          · rw [h.1.2.2.1]; exact fun h ↦ by cases h
          · rw [h.2.1.2.2.1]; exact fun h ↦ by cases h
        · rw [(h2 hv).1.2.2.1]; exact fun h ↦ by cases h
      · exact not_aborted_wake hna hth (by rw [hr.2.2.1]; exact fun h ↦ by cases h) hab
    | attrInit | attrDestroy =>
      obtain ⟨-, -, t', hth, hr, -⟩ := hE
      exact absurd hab (not_aborted_setThread hna hth (by rw [hr.2.2.1]; exact fun h ↦ by cases h))
    | attrSetStack =>
      obtain ⟨-, -, -, t', hth, hr, -⟩ := hE
      exact absurd hab (not_aborted_setThread hna hth (by rw [hr.2.2.1]; exact fun h ↦ by cases h))
  · obtain ⟨t, σ1, ht, -, ⟨⟨-, hok | ⟨f, t', hf, hfree, ht', rfl⟩⟩, -⟩, hth, -⟩ := c2 hp
    · exfalso
      obtain ⟨⟨⟨f0, u, u', -, -, hth1, hret, -⟩, -⟩, -⟩ := hok
      obtain ⟨k, w, hk, hw⟩ := hab
      rw [hth] at hk
      exact not_aborted_setThread hna hth1 (by rw [hret.1]; exact fun h ↦ by cases h) ⟨k, w, hk, hw⟩
    · obtain ⟨t2, σ12, ht2, herr2, ⟨⟨hneeds2, -⟩, -⟩, -, -⟩ := d2 hp
      exact ⟨t2, ht2, fun h ↦ absurd h hp, fun _ ↦ ⟨t2, abortAt σ2 i t2, ht2, herr2,
        ⟨⟨hneeds2, .inr ⟨f, t2, hf, hfree, ht2, rfl⟩⟩, fun _ _ h1 h2 ↦ absurd h1 h2⟩, rfl,
        rfl, fun _ _ ↦ rfl, fun _ _ ↦ Iff.rfl⟩⟩

end

end

end X86.Pilot.T0QuietOracle
