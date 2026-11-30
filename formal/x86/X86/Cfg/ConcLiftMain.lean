module

public import X86.Cfg.ConcLiftEnd

/-!
# The lifting theorem for a family that does not allocate (`dispatchLift2`)

`PoolCode2` (the two-phase machine reaches `dispatch`'s return) and the tasks' confined contracts give `dispatch`'s
contract on the machine that runs the tasks' code instruction by instruction (`ConcDispatch`).

The proof is a simulation (`lift_main`): an outer induction on the two-phase machine's run, the relation `Rel`
between its state and the real one, and inside each of its steps an induction over the runs of the tasks in progress
(`funEv`). From related states: a task in progress whose run returned ends on the two-phase machine (`finish`, no real
step); otherwise every enabled real thread's step is a step of its task's run (`stutter`, the two-phase machine stands
still, a task's run smaller), or a task's start (`start`), an instruction (`poolInstr`) or an oracle call (`poolExt`)
of the pool, matched by the same step of the two-phase machine. Where the two-phase machine stops, at `dispatch`'s
return with no busy thread, the real machine is there too (`goal_of`).

**Vacuous for the ingested program.** The pool's obligation `PoolCode2` holds for no `DispatchPre` state of
`X86.Code.prog`, where `stable_parallel::dispatch` is a `ud2` trap that `binOracle` does not implement
(`poolCode2_dead`, `X86.Pilot.MTPoolTrap`), so the lift theorems taking it are conditional on what the current program
cannot meet. They become meaningful once the pool's code (`dispatch`, its drain, the worker loop) is ingested, which
needs Kraken's `lock xadd`, `lock inc` and `lock dec` (a decision not made).
-/

namespace X86.Conc

open Std X86.End

@[expose] public section

section
variable [Host]

/-- **The simulation**. -/
theorem lift_main {P : PoolModel} {O : Oracle} {D : Nat} {F : TaskFamily} (hK : KrakenFrame) (hD : KrakenSameDom)
    (hX : ExtTraps O) (hO : OracleExtend O) (hKR : KeepsRunning O) (hN : InvNorm P) (hT : TaskSpecs Oracle1.none F)
    (hTD : TileDisjoint F) {σ : CState} {i : Nat} {t : Thread} (hpre : DispatchPre P F D σ i t) :
    ∀ x, Eventually (astep O F (dstate σ t) (poolU P F D σ t))
      (fun x ↦ DispatchPost P F D σ i t x.1 ∧ ∀ j, x.2 j = false) x →
      ∀ pf N σr, Rel F (dstate σ t) x σr pf N → CEventually O (DispatchPost P F D σ i t) σr := by
  have hd : F.dpre (dstate σ t) := hpre.dpre
  have hU : ∀ p, F.ro (dstate σ t) p → ((dstate σ t).dmem.get? p).isSome → ¬ poolU P F D σ t p :=
    fun _ hro _ hu ↦ hu.2 hro
  intro x hx
  induction hx with
  | done x hg => exact fun pf N σr hrel ↦ .done _ (goal_of hN hrel hg.2 hg.1)
  | step x mid hstep _ ih =>
  intro pf N σr hrel
  refine funEv (step := pstep F (dstate σ t)) (Q := pQ F)
    (fun pf ↦ ∀ σr, Rel F (dstate σ t) x σr pf N → CEventually O (DispatchPost P F D σ i t) σr) ?_ N pf hrel.bound
    (fun k q hq ↦ by obtain ⟨_, _, hp⟩ := hrel.pend k q hq; exact hp.ev) σr hrel
  intro pf _ hst σr hrel
  by_cases hdone : ∃ k q, pf k = some q ∧ pQ F q
  · obtain ⟨k, q, hk, hq⟩ := hdone
    obtain ⟨ta, _, hp⟩ := hrel.pend k q hk
    have hb : x.2 k = true := by rw [hrel.busy, hk]; rfl
    obtain ⟨x', hx', hrel'⟩ := finish hTD hd hrel hk hq fun ta' hta' ↦ by
      rw [hp.hta] at hta'; cases hta'
      exact ((hstep.2 k ⟨ta, hp.hta, hp.run⟩) ta hp.hta hp.run).1 hb
    exact ih x' hx' _ _ σr hrel'
  have hnd : ∀ k q, pf k = some q → ¬ pQ F q := fun k q hk hq ↦ hdone ⟨k, q, hk, hq⟩
  refine .step σr (CEventually O (DispatchPost P F D σ i t)) ⟨?_, fun k _ ↦ ?_⟩ fun _ h ↦ h
  · obtain ⟨j, ta, hta, hrun⟩ := hstep.1
    cases hpj : pf j with
    | none =>
      have hn := hrel.thr j hpj
      rw [hta] at hn
      cases htr : σr.threads j with
      | none => rw [htr] at hn; cases hn
      | some tr =>
        rw [htr] at hn
        exact ⟨j, tr, htr, by rw [(normT_eq hn ∅).2.2.1]; exact hrun⟩
    | some q =>
      obtain ⟨_, tr, hp⟩ := hrel.pend j q hpj
      exact ⟨j, tr, hp.htr, hp.status_eq⟩
  intro tr htr hrun
  cases hpk : pf k with
  | some q =>
    rcases hst k q hpk with hq | ⟨midq, hs, hm⟩
    · exact absurd hq (hnd k q hpk)
    obtain ⟨hne, h1⟩ := stutter hK hD hX hTD hd hrel hpk htr hs
    refine ⟨fun he ↦ absurd he hne, fun _ ↦ step1_imp h1 ?_⟩
    rintro s' ⟨y, hy, hrel'⟩
    exact (hm y hy).2 _ (hrel' (hm y hy).1)
  | none =>
    have hn := hrel.thr k hpk
    rw [htr] at hn
    cases hta : x.1.threads k with
    | none => rw [hta] at hn; cases hn
    | some ta =>
    rw [hta] at hn
    obtain ⟨_, hpc', hst', _⟩ := normT_eq hn ∅
    have hrun' : ta.status = .run := by rw [← hst']; exact hrun
    have hat := hstep.2 k ⟨ta, hta, hrun'⟩ ta hta hrun'
    have hb : x.2 k = false := by rw [hrel.busy, hpk]; rfl
    by_cases hfn : tr.pc = F.fn
    · obtain ⟨hne, h1⟩ := start hK hD hX hTD hd hT hrel hpk hta htr hrun hfn
        (hat.2.1 hb (by rw [← hpc', hfn]))
      refine ⟨fun he ↦ absurd he hne, fun _ ↦ step1_imp h1 ?_⟩
      rintro s' ⟨x', _, hx', hrel'⟩
      exact ih x' hx' _ _ _ hrel'
    have hfn' : ta.pc ≠ F.fn := by rw [← hpc']; exact hfn
    refine ⟨fun he ↦ ?_, fun hne ↦ ?_⟩
    · have he' : O.isExt ta.pc := by rw [← hpc']; exact he
      obtain ⟨hex, hall⟩ := hat.2.2.1 hb hfn' he'
      obtain ⟨hexr, hcor⟩ := poolExt hO hKR hrel hpk hU hex hall
      rw [hpc']
      exact ⟨hexr, fun σr' hc ↦ by obtain ⟨x', hx', hr'⟩ := hcor σr' hc; exact ih x' hx' _ _ _ hr'⟩
    · have hne' : ¬ O.isExt ta.pc := by rw [← hpc']; exact hne
      exact step1_imp (poolInstr hK hD hrel hpk hta htr hU (hat.2.2.2 hb hfn' hne'))
        fun s' ⟨x', hx', hr'⟩ ↦ ih x' hx' _ _ _ hr'

/-- **The lifting theorem for a family that does not allocate**, from Kraken's frame property and domain lemma
(`krakenFrame`, `krakenSameDom`, proved): `PoolCode2` and the tasks' confined contracts give `ConcDispatch`. -/
theorem dispatchLift2 (P : PoolModel) (O : Oracle) (D : Nat) : DispatchLift2 P O D := by
  intro F hX hO hKR hN hT hTD hC σ i t hpre
  exact lift_main krakenFrame krakenSameDom hX hO hKR hN hT hTD hpre _ (hC σ i t hpre) (fun _ ↦ none) 0 σ
    (rel_init σ t)

end

end

end X86.Conc
