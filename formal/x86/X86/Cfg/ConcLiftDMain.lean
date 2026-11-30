module

public import X86.Cfg.ConcLiftDPool

/-!
# The lifting theorem carrying the ghost (`dispatchLiftD`), and `dispatch` on x86-TSO

`PoolCode2D` (the two-phase machine with the ghost reaches `dispatch`'s return) and the tasks' contracts with their
stores named (`TaskSpecsS`) give `dispatch`'s contract on the disciplined SC machine (`ConcDispatchD`), and so, by
`tsoDispatch`, on x86-TSO (`tsoDispatchD`, and `tsoDispatch_bin` for the binary's oracle).

The proof (`lift_mainD`) is `lift_mainI`'s simulation with the ghost: an outer induction on the two-phase machine's
run, `RelD` between its state and the real one (the same ghost on both), and inside each of its steps an induction
over the runs of the tasks in progress (`funEv`). From related states: a task in progress whose run returned ends
(`finishD`) and a thread at the task's entry with no task in progress starts (`startD`), both on the two-phase machine
alone; otherwise every enabled real thread's disciplined step is a step of its task's run (`stutterD`, the two-phase
machine standing still) or the same step as the two-phase machine's (`poolLockedD`, `poolUnlockedD`, `poolExtD`).

**Vacuous for the ingested program.** The pool's obligation `PoolCode2D` holds for no `DispatchPre` state of
`X86.Code.prog`, where `stable_parallel::dispatch` is a `ud2` trap that `binOracle` does not implement
(`poolCode2D_dead`, `X86.Pilot.MTPoolTrap`), so the lift theorems taking it are conditional on what the current program
cannot meet. They become meaningful once the pool's code (`dispatch`, its drain, the worker loop) is ingested, which
needs Kraken's `lock xadd`, `lock inc` and `lock dec` (a decision not made).
-/

namespace X86.Conc

open Std X86.End

@[expose] public section

section
variable [Host]

/-- **The simulation**. -/
theorem lift_mainD {P : PoolModel} {O : Oracle} {D : Nat} {F : TaskFamily} (hK : KrakenFrame) (hDm : KrakenSameDom)
    (hS : KrakenStores) (hX : ExtTraps O) (hKR : KeepsRunning O) (hN : InvNorm P) (hT : TaskSpecsS F)
    (hTD : TileDisjoint F) {σ : CState} {i : Nat} {t : Thread} (hpre : DispatchPre P F D σ i t) :
    ∀ x, Eventually (astepD O F (dstate σ t) (poolU P F D σ t))
      (fun x ↦ DispatchPost P F D σ i t x.1.1 ∧ ∀ j, x.2 j = false) x →
      ∀ pf N σr, RelD F (dstate σ t) x σr pf N →
        DEventually3 O (fun y ↦ DispatchPost P F D σ i t y.1) (σr, x.1.2) := by
  have hd : F.dpre (dstate σ t) := hpre.dpre
  have hU : ∀ p, F.ro (dstate σ t) p → ((dstate σ t).dmem.get? p).isSome → ¬ poolU P F D σ t p :=
    fun _ hro _ hu ↦ hu.2 hro
  intro x hx
  induction hx with
  | done x hg => exact fun pf N σr hrel ↦ .done _ (goal_of hN (hrel.toRel hg.2) hg.2 hg.1)
  | step x mid hstep _ ih =>
  intro pf N σr hrel
  refine funEv (step := pstepS F (dstate σ t)) (Q := pQ F)
    (fun pf ↦ ∀ σr, RelD F (dstate σ t) x σr pf N →
      DEventually3 O (fun y ↦ DispatchPost P F D σ i t y.1) (σr, x.1.2)) ?_ N pf hrel.bound
    (fun k q hq ↦ by obtain ⟨_, _, hp⟩ := hrel.pend k q hq; exact hp.ev) σr hrel
  intro pf _ hst σr hrel
  by_cases hdone : ∃ k q, pf k = some q ∧ pQ F q
  · obtain ⟨k, q, hk, hq⟩ := hdone
    obtain ⟨ta, _, hp⟩ := hrel.pend k q hk
    have hb : x.2 k = true := by rw [hrel.busy, hk]; rfl
    obtain ⟨x', hx', hrel', hg'⟩ := finishD hTD hd hrel hk hq fun ta' hta' ↦ by
      rw [hp.hta] at hta'; cases hta'
      exact ((hstep.2 k ⟨ta, hp.hta, hp.run⟩) ta hp.hta hp.run).1 hb
    have := ih x' hx' _ _ σr hrel'
    rwa [hg'] at this
  by_cases hstart : ∃ k ta, pf k = none ∧ x.1.1.threads k = some ta ∧ ta.status = .run ∧ ta.pc = F.fn
  · obtain ⟨k, ta, hk, hta, hrun, hpc⟩ := hstart
    have hb : x.2 k = false := by rw [hrel.busy, hk]; rfl
    obtain ⟨x', _, hx', hrel', hg'⟩ := startD hT hd hrel hk hta hrun hpc
      (((hstep.2 k ⟨ta, hta, hrun⟩) ta hta hrun).2.1 hb hpc)
    have := ih x' hx' _ _ σr hrel'
    rwa [hg'] at this
  have hnd : ∀ k q, pf k = some q → ¬ pQ F q := fun k q hk hq ↦ hdone ⟨k, q, hk, hq⟩
  refine .step (σr, x.1.2) (DEventually3 O (fun y ↦ DispatchPost P F D σ i t y.1)) ⟨?_, fun k hen ↦ ?_⟩
    fun _ h ↦ h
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
  cases hpk : pf k with
  | some q =>
    rcases hst k q hpk with hq | ⟨_, hs, hm⟩
    · exact absurd hq (hnd k q hpk)
    refine ⟨fun tr htr _ ↦ ?_, fun tr htr _ hext ↦ ?_⟩
    · obtain ⟨hne, h1⟩ := stutterD hK hDm hS hX hTD hd hrel hpk htr hs
      refine ⟨fun he ↦ absurd he hne, fun _ _ ↦ step1_imp h1 ?_, fun _ _ ↦ step1_imp h1 ?_⟩
      · rintro s' ⟨hw, -, y, hy, hrel'⟩
        refine ⟨fun p hp ↦ .inl (hw p ?_), x.1.2, ⟨fun p h ↦ absurd rfl h, hrel.clean k q hpk, fun _ _ ↦ rfl⟩,
          (hm y hy).2 _ (hrel' (hm y hy).1)⟩
        rwa [ExtHashMap.get?_eq_getElem?, ExtHashMap.get?_eq_getElem?]
      · rintro s' ⟨-, hoe, y, hy, hrel'⟩
        refine ⟨.inl hoe, ?_⟩
        rw [setDirty_owned hoe]
        exact (hm y hy).2 _ (hrel' (hm y hy).1)
    · exact absurd hext (stutterD hK hDm hS hX hTD hd hrel hpk htr hs).1
  | none =>
    have hn := hrel.thr k hpk
    cases hta : x.1.1.threads k with
    | none =>
      obtain ⟨tr, htr, _⟩ := hen
      rw [htr, hta] at hn; cases hn
    | some ta =>
    rw [hta] at hn
    obtain ⟨d, hd'⟩ := normT_some hn
    have hrun' : ta.status = .run := by
      obtain ⟨tr, htr, hr⟩ := hen
      rw [hd'] at htr; cases htr; exact hr
    have hb : x.2 k = false := by rw [hrel.busy, hpk]; rfl
    have hfn : ta.pc ≠ F.fn := fun h ↦ hstart ⟨k, ta, hpk, hta, hrun', h⟩
    obtain ⟨hloc, hdx⟩ := ((hstep.2 k ⟨ta, hta, hrun'⟩) ta hta hrun').2.2 hb hfn
    obtain ⟨hdE, hdL, hdU⟩ := hdx ta hta hrun'
    have hQ : ∀ x', mid x' → ∀ σr', RelD F (dstate σ t) x' σr' pf N →
        DEventually3 O (fun y ↦ DispatchPost P F D σ i t y.1) (σr', x'.1.2) :=
      fun x' hx' σr' hr ↦ ih x' hx' pf N σr' hr
    refine ⟨fun tr htr _ ↦ ?_, fun tr htr _ hext ↦ ?_⟩
    · rw [hd'] at htr; cases htr
      exact ⟨fun he ↦ (poolExtD hKR hrel hpk hU hQ (hloc he) (hdE he).2).1,
        fun hne hlk ↦ poolLockedD (d := d) hrel hpk hU hQ (hdL hne hlk),
        fun hne hlk ↦ poolUnlockedD (d := d) hrel hpk hU hQ (hdU hne hlk)⟩
    · rw [hd'] at htr; cases htr
      exact (poolExtD hKR hrel hpk hU hQ (hloc hext) (hdE hext).2).2

/-- **The lifting theorem carrying the ghost**, from Kraken's frame, domain and store lemmas (proved). -/
theorem dispatchLiftD (P : PoolModel) (O : Oracle) (D : Nat) : DispatchLiftD P O D := by
  intro F G hok hX hKR hN hT hTD hC σ i t g hpre hg
  obtain ⟨hro, hev⟩ := hC σ i t g hpre hg
  exact lift_mainD krakenFrame krakenSameDom (krakenStores hok) hX hKR hN hT hTD hpre _ hev (fun _ ↦ none) 0 σ
    (relD_init σ t g hro)

/-- **`dispatch` on x86-TSO**: from the pool's code on the two-phase machine with the ghost, every schedule of the TSO
machine from `dispatch`'s entry reaches a state coupled to an SC replay passing through `dispatch`'s return. -/
theorem tsoDispatchD {P : PoolModel} {O : Oracle} {D : Nat} {F : TaskFamily} {G : CState → Thread → Ghost → Prop}
    (hok : ProgStoresOk) (hX : ExtTraps O) (hKR : KeepsRunning O) (hN : InvNorm P) (hT : TaskSpecsS F)
    (hTD : TileDisjoint F) (hC : PoolCode2D P O D F G) {σ : CState} {i : Nat} {t : Thread} {g : Ghost}
    (hpre : DispatchPre P F D σ i t) (hg : G σ t g) : TEventually O (TsoGoal3 O (DispatchPost P F D σ i t)) σ.toT :=
  tsoDispatch hok hKR (dispatchLiftD P O D F G hok hX hKR hN hT hTD hC) hpre hg

/-- **`dispatch` on x86-TSO with the binary's oracle**: the allocator's traps and `KeepsRunning` are proved. It says
nothing of `X86.Code.prog`: there `PoolCode2D` holds only where no state meets `DispatchPre` with an entry ghost
(`poolCode2D_dead`). -/
theorem tsoDispatch_bin {P : PoolModel} {D : Nat} {F : TaskFamily} {G : CState → Thread → Ghost → Prop}
    (hprog : Host.prog = X86.Code.prog) (hok : ProgStoresOk) (stk : Nat) (img : List UInt8)
    (errno : BitVec 64 → BitVec 64 → Prop) (pext : Int64 → Option PoolFn) (stack : Nat)
    (hXp : ExtTraps (poolOracleR stk img errno pext)) (hN : InvNorm P) (hT : TaskSpecsS F) (hTD : TileDisjoint F)
    (hC : PoolCode2D P (binOracle stk img errno pext stack binAllocExt) D F G) {σ : CState} {i : Nat} {t : Thread}
    {g : Ghost} (hpre : DispatchPre P F D σ i t) (hg : G σ t g) :
    TEventually (binOracle stk img errno pext stack binAllocExt)
      (TsoGoal3 (binOracle stk img errno pext stack binAllocExt) (DispatchPost P F D σ i t)) σ.toT :=
  tsoDispatchD hok (hXp.join (extTraps_binAlloc hprog stack)) (keepsRunning_binOracle stk img errno pext stack _) hN
    hT hTD hC hpre hg

end

end

end X86.Conc
