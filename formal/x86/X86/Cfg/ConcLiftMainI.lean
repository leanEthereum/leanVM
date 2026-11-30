module

public import X86.Cfg.ConcLiftMain
public import X86.Cfg.ConcLiftOx

/-!
# The lifting theorem over `OracleExtendI` and `PoolCode2I` (`dispatchLift2I`)

`lift_main`'s simulation with the oracle hypothesis restated: at a pool thread's oracle call the added bytes are the
private bytes of the tasks in progress, which are data memory of the real state (`PendAt.priv`, `PendAt.dom`), and
none at a call of an `idle` function, where `IdleOk` says no thread is busy (`poolExtI`). The rest is `lift_main`'s.

**Vacuous for the ingested program.** The pool's obligation `PoolCode2I` holds for no `DispatchPre` state of
`X86.Code.prog`, where `stable_parallel::dispatch` is a `ud2` trap that `binOracle` does not implement
(`poolCode2I_dead`, `X86.Pilot.MTPoolTrap`), so the lift theorems taking it are conditional on what the current program
cannot meet. They become meaningful once the pool's code (`dispatch`, its drain, the worker loop) is ingested, which
needs Kraken's `lock xadd`, `lock inc` and `lock dec` (a decision not made).
-/

namespace X86.Conc

open Std X86.End

@[expose] public section

section
variable [Host] {F : TaskFamily} {m0 : MachineData} {x : AState} {σr : CState} {pf : Nat → Option Pend} {N : Nat}

/-- **An oracle call of a thread with no task in progress**, over `OracleExtendI`. -/
theorem poolExtI {O : Oracle} {idle : Int64 → Prop} (hO : OracleExtendI O idle) (hKR : KeepsRunning O)
    (hrel : Rel F m0 x σr pf N) {k : Nat} (hk : pf k = none) {a : Int64} (hidle : idle a → ∀ j, pf j = none)
    {P : AState → Prop} {U : BitVec 64 → Prop}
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
    (fun p hp ↦ hrel.out p fun j q hq hpd ↦ hp ⟨j, q, hq, hpd⟩)
    (fun p ⟨j, q, hq, hpd⟩ ↦ by
      obtain ⟨_, _, hp'⟩ := hrel.pend j q hq
      rw [(hp'.priv p hpd).1]; exact (hp'.dom p).2 hpd.2)
    (fun hi p ⟨j, q, hq, _⟩ ↦ by rw [hidle hi j] at hq; cases hq) hex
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

section
variable [Host]

/-- **The simulation** over `astepI`. -/
theorem lift_mainI {P : PoolModel} {O : Oracle} {idle : Int64 → Prop} {D : Nat} {F : TaskFamily}
    (hK : KrakenFrame) (hD : KrakenSameDom) (hX : ExtTraps O) (hO : OracleExtendI O idle) (hKR : KeepsRunning O)
    (hN : InvNorm P) (hT : TaskSpecs Oracle1.none F) (hTD : TileDisjoint F) {σ : CState} {i : Nat} {t : Thread}
    (hpre : DispatchPre P F D σ i t) :
    ∀ x, Eventually (astepI O idle F (dstate σ t) (poolU P F D σ t))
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
      exact ((hstep.1.2 k ⟨ta, hp.hta, hp.run⟩) ta hp.hta hp.run).1 hb
    exact ih x' hx' _ _ σr hrel'
  have hnd : ∀ k q, pf k = some q → ¬ pQ F q := fun k q hk hq ↦ hdone ⟨k, q, hk, hq⟩
  refine .step σr (CEventually O (DispatchPost P F D σ i t)) ⟨?_, fun k _ ↦ ?_⟩ fun _ h ↦ h
  · obtain ⟨j, ta, hta, hrun⟩ := hstep.1.1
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
    have hat := hstep.1.2 k ⟨ta, hta, hrun'⟩ ta hta hrun'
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
      have hidle : idle ta.pc → ∀ j, pf j = none := fun hi j ↦ by
        have h0 := hstep.2 k ta hta hrun' hb hfn' he' hi j
        rw [hrel.busy] at h0
        cases hj : pf j with
        | none => rfl
        | some _ => rw [hj] at h0; cases h0
      obtain ⟨hexr, hcor⟩ := poolExtI hO hKR hrel hpk hidle hU hex hall
      rw [hpc']
      exact ⟨hexr, fun σr' hc ↦ by obtain ⟨x', hx', hr'⟩ := hcor σr' hc; exact ih x' hx' _ _ _ hr'⟩
    · have hne' : ¬ O.isExt ta.pc := by rw [← hpc']; exact hne
      exact step1_imp (poolInstr hK hD hrel hpk hta htr hU (hat.2.2.2 hb hfn' hne'))
        fun s' ⟨x', hx', hr'⟩ ↦ ih x' hx' _ _ _ hr'

/-- **The lifting theorem over `OracleExtendI` and `PoolCode2I`**. -/
theorem dispatchLift2I (P : PoolModel) (O : Oracle) (idle : Int64 → Prop) (D : Nat) : DispatchLift2I P O idle D := by
  intro F hX hO hKR hN hT hTD hC σ i t hpre
  exact lift_mainI krakenFrame krakenSameDom hX hO hKR hN hT hTD hpre _ (hC σ i t hpre) (fun _ ↦ none) 0 σ
    (rel_init σ t)

end

end

end X86.Conc
