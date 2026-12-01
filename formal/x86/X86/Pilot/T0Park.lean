module

public import X86.Pilot.T0IdleHw
public import X86.Cfg.TsoRed3Final

/-!
# Thread 0 parked at its return (the goal's transfer, SC side)

At an address with no directive Kraken's step changes nothing (`step1_none`). With thread 0's view parked there and
the workers idle, `Rel0` at that view state is kept by every step of every thread (`park_steps`: thread 0's by
`rel0_step`, a worker's by `idle_hw`). Replays keep such a set (`Replay.inv`) and an aborted thread
(`Replay.aborted`), which a coupling carries to the TSO state (`Coupled3.aborted`).
-/

namespace X86.Pilot.T0Park

open Std X86 X86.Conc X86.Conc.Rel X86.Pilot.T0Rel X86.Pilot.T0Idle X86.Pilot.T0Lift X86.Pilot.T0Around
  X86.Pilot.PoolEnd

@[expose] public section

section
variable [Host]

/-- **At an address with no directive Kraken's step leaves the state as it is.** -/
theorem step1_none {s : MachineState} (h : Host.exe.directivesAtAddress s.pc = []) (P : MachineState → Prop) :
    step1 Host.exe s P ↔ P s := by
  unfold step1 Executable.step
  rw [h]
  rfl

/-- A replayed step from a state stepping into `P` lands in `P`. -/
theorem RStep.mem_of {O : Oracle} {P : CState × Ghost → Prop} {i : Nat} {e : Entry} {x x' : CState × Ghost}
    (h : RStep O i e x x') (hs : dstep3 O x P) : P x' := by
  obtain ⟨t, s0, ht, hst, hx, hl, ho, rfl, rfl⟩ := h
  exact (ho.2 _ (((hs.2 i ⟨t, ht, hst⟩).1 t ht hst).2.2 hx hl)).2

/-- **A replay keeps a set whose states step into it.** -/
theorem Replay.inv {O : Oracle} {I : CState × Ghost → Prop} (hI : ∀ w, I w → StepsIn O I w)
    {x y : CState × Ghost} {l : List (Nat × Entry)} (h : Replay O x l y) (hx : I x) : I y := by
  induction h with
  | nil => exact hx
  | cons x x1 y i e l hs _ ih =>
    obtain ⟨mid, ht, hm⟩ := hI x hx
    exact ih (hm _ (RStep.mem_of hs ht))

/-- **A replay keeps an aborted thread**: replayed steps are running threads'. -/
theorem Replay.aborted {O : Oracle} {x y : CState × Ghost} {l : List (Nat × Entry)} (h : Replay O x l y)
    (ha : Aborted x.1) : Aborted y.1 := by
  induction h with
  | nil => exact ha
  | cons x x1 y i e l hs _ ih =>
    refine ih ?_
    obtain ⟨j, tj, hj, hab⟩ := ha
    obtain ⟨t, s0, ht, hst, -, -, -, -, rfl⟩ := hs
    have hji : j ≠ i := fun h ↦ by subst h; rw [ht] at hj; cases hj; rw [hst] at hab; cases hab
    exact ⟨j, tj, by simp [CState.after, setThread, hji, hj], hab⟩

/-- An aborted thread at the replay's end is aborted on TSO. -/
theorem Coupled3.aborted {O : Oracle} {τ : TState} {x y : CState × Ghost} {l : List (Nat × Entry)}
    (hc : Coupled3 O τ x l y) (ha : Aborted y.1) : Aborted τ.c := by
  obtain ⟨j, tj, hj, hab⟩ := ha
  have h := congrFun hc.threads j
  simp only [normThreads, hj, Option.map_some] at h
  cases ht : τ.c.threads j with
  | none => rw [ht] at h; cases h
  | some t =>
    rw [ht, Option.map_some, Option.some.injEq] at h
    exact ⟨j, t, ht, by rw [← hab]; exact (congrArg Thread.status h).symm⟩

end

section
variable [Host] [AllocModel]

/-- **Thread 0 parked**: with its view `s` at an address with no directive and the workers idle (`Rel0`), every
step of every thread keeps `Rel0` at `s`. -/
theorem park_steps {O2 : Oracle} {e : Env} (he : EnvOk e (poolOE e O2)) (hX : ExtTraps (poolOE e O2))
    (hKR : KeepsRunning (poolOE e O2)) (hok : ProgStoresOk) (hf : WDepthFun e) (hstk : 80 ≤ e.stk)
    (hostk : e.ostack + 88 ≤ e.stk) (hi : SegImg) {fs : BitVec 64} {N : DataMem} {V : BitVec 64 → Prop}
    {s : MachineState} (hs : Host.exe.directivesAtAddress s.pc = []) (x : CState × Ghost)
    (hR : Rel0 e fs N V s x) : StepsIn (poolOE e O2) (Rel0 e fs N V s) x := by
  refine ⟨Rel0 e fs N V s, ⟨⟨0, rel0_enabled hR⟩, fun i hen ↦ ?_⟩, fun _ h ↦ h⟩
  by_cases hi0 : i = 0
  · subst hi0
    have hreg : RegFree s :=
      (step1_none (s := ⟨{ s.data with dmem := restrictTo s.data.dmem fun p ↦ ¬ Alloc.Reg p }, s.pc⟩) hs _).mpr
        trivial
    exact dexec3_imp (fun y ⟨s', hs', hR'⟩ ↦ hs' ▸ hR') (rel0_step hok hX hR hreg ((step1_none hs (· = s)).mpr rfl))
  · obtain ⟨c, f, hW⟩ := rel0_idleW hR
    have hM : ∀ k a, f k = some a → ¬ Run.at a →
        lstep e a ((fun _ ↦ Eventually (lstep e) Run.at) k) ∧
          ∀ b, (fun _ ↦ Eventually (lstep e) Run.at) k b → Eventually (lstep e) Run.at b := by
      intro k a hk hna
      refine ⟨?_, fun _ h ↦ h⟩
      cases (idleW_fin hW).2 k a hk with
      | done _ h => exact absurd h hna
      | step _ mid hl hm => exact ⟨hl.1, hl.2.1, step1_imp hl.2.2 fun s' ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, hm _ h3⟩⟩
    exact dexec3_imp (fun y ⟨_, _, ⟨hR', _⟩, _⟩ ↦ hR')
      (idle_hw he hX hKR hok hf hstk hostk hi s x c f hR hW _ hM i hi0 hen)

end

end

end X86.Pilot.T0Park
