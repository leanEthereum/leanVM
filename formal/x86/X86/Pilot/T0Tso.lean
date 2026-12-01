module

public import X86.Pilot.T0Park
public import X86.Pilot.T0Goal

/-!
# The goal on x86-TSO (the goal's transfer, through the tracked reduction)

The SC goal with its ghost (`QSCG`): Abort, or thread 0's view parked at its return with the view's goal (`GoalV`),
related to the SC state (`Rel0`): `Parked`. Parked states step on under every thread (`parked_steps`: thread 0
stays, at a return address outside the program, `PreMT.ret`), so the derivation's states with the parked ones step
on outside Abort (`closedOut_park`), as `TsoRed3Final.tsoReductionT` asks with `Qd := Aborted`.

`parkedT_of`: the reduction's goal gives Abort on TSO, or a coupling from the derivation whose replay ends parked
with every replayed entry disciplined (`ParkedT`): the replay after the goal's node stays parked (`T0Park.Replay.inv`),
and no node is aborted, so the derivation's state and the parked ones discipline the whole replay (`Replay.ok`).
-/

namespace X86.Pilot.T0Tso

open Std X86 X86.End X86.EndMT X86.Conc X86.Conc.Rel X86.Pilot.PoolEnd X86.Pilot.T0Rel X86.Pilot.T0Entry
  X86.Pilot.T0Goal X86.Pilot.T0Park X86.Pilot.T0Idle

@[expose] public section

section
variable [Host] [AllocModel]

/-- No thread is aborted where thread 0's relation holds. -/
theorem rel0_not_aborted {e : Env} {fs : BitVec 64} {N : DataMem} {V : BitVec 64 → Prop} {s : MachineState}
    {x : CState × Ghost} (h : Rel0 e fs N V s x) : ¬ Aborted x.1 := by
  obtain ⟨-, -, -, -, -, -, hI⟩ := h
  obtain ⟨ws, wk, pub, qw, hP⟩ := hI.mt.idle
  rintro ⟨j, tj, hj, hab⟩
  by_cases hj0 : j = e.i0
  · subst hj0
    obtain ⟨t, ht, hrun, -⟩ := hP.main
    rw [ht] at hj
    cases hj
    rw [hrun] at hab
    cases hab
  · by_cases hd : ∃ d ∈ ws, d.tid = j
    · obtain ⟨d, hdm, rfl⟩ := hd
      obtain ⟨k, hk, hdk⟩ := List.getElem_of_mem hdm
      have hd' : ws[k]? = some d := by rw [List.getElem?_eq_getElem hk, hdk]
      obtain ⟨w, hw⟩ : ∃ w, wk[k]? = some w := ⟨wk[k]'(hP.len ▸ hk), List.getElem?_eq_getElem _⟩
      obtain ⟨-, -, -, t, ht, hst, -⟩ := hP.wks k d w hd' hw
      rw [ht] at hj
      cases hj
      rw [hst] at hab
      unfold wStatus at hab
      split at hab <;> cases hab
    · rw [hP.none j hj0 fun d hd' he ↦ hd ⟨d, hd', he⟩] at hj
      cases hj

/-- **Thread 0 parked at its return**: its view `s` at the view's goal, related to the SC state. -/
def Parked (T : Target) (e : Env) (σ0 : CState) (t0 : Thread) (x : CState × Ghost) : Prop :=
  ∃ s V, GoalV T (tdata t0 (d0 e σ0)) s ∧ Rel0 e t0.fs σ0.mem V s x

/-- **The SC goal with its ghost**: Abort, or thread 0 parked. -/
def QSCG (T : Target) (e : Env) (σ0 : CState) (t0 : Thread) (x : CState × Ghost) : Prop :=
  Aborted x.1 ∨ Parked T e σ0 t0 x

/-- **Parked states step on**, under every thread: thread 0's view stays at the return address, outside the
program (`PreMT.ret`), the workers idle. -/
theorem parked_steps {O2 : Oracle} {e : Env} (he : EnvOk e (poolOE e O2)) (hX : ExtTraps (poolOE e O2))
    (hKR : KeepsRunning (poolOE e O2)) (hok : ProgStoresOk) (hf : WDepthFun e) (hstk : 80 ≤ e.stk)
    (hostk : e.ostack + 88 ≤ e.stk) (hi : SegImg) {T : Target} {errno : BitVec 64 → BitVec 64 → Prop}
    {σ0 : CState} {t0 : Thread} (hpre : PreMT T errno σ0 t0) (hs : Single σ0 t0) (h0 : e.i0 = 0)
    (herr : e.errno = errno) (hfit : Fits T) (x : CState × Ghost) (hx : Parked T e σ0 t0 x) :
    StepsIn (poolOE e O2) (Parked T e σ0 t0) x := by
  obtain ⟨s, V, hG, hR⟩ := hx
  obtain ⟨t', ht', hpc, -⟩ := goal_sc hpre hs h0 herr hfit hG hR
  have hspc : s.pc = t'.pc := by
    obtain ⟨t, d, ht, -, hsv, -⟩ := hR
    rw [ht] at ht'
    cases ht'
    rw [hsv]
    rfl
  have hdir : Host.exe.directivesAtAddress s.pc = [] := by rw [hspc, hpc]; exact hpre.ret
  obtain ⟨mid, ht, hm⟩ := park_steps he hX hKR hok hf hstk hostk hi hdir x hR
  exact ⟨mid, ht, fun m h ↦ ⟨s, V, hG, hm m h⟩⟩

/-- **The derivation's states and the parked ones step on outside Abort.** -/
theorem closedOut_park {O2 : Oracle} {e : Env} (he : EnvOk e (poolOE e O2)) (hX : ExtTraps (poolOE e O2))
    (hKR : KeepsRunning (poolOE e O2)) (hok : ProgStoresOk) (hf : WDepthFun e) (hstk : 80 ≤ e.stk)
    (hostk : e.ostack + 88 ≤ e.stk) (hi : SegImg) {T : Target} {errno : BitVec 64 → BitVec 64 → Prop}
    {σ0 : CState} {t0 : Thread} (hpre : PreMT T errno σ0 t0) (hs : Single σ0 t0) (h0 : e.i0 = 0)
    (herr : e.errno = errno) (hfit : Fits T) :
    ClosedOut (poolOE e O2) (QG Aborted)
      (fun x ↦ DEventually3 (poolOE e O2) (QSCG T e σ0 t0) x ∨ Parked T e σ0 t0 x) := by
  have hp := parked_steps he hX hKR hok hf hstk hostk hi hpre hs h0 herr hfit
  intro x hx hna
  rcases hx with hx | hx
  · cases hx with
    | done _ hq =>
      rcases hq with ha | hq
      · exact absurd ha hna
      · obtain ⟨mid, ht, hm⟩ := hp x hq
        exact ⟨mid, ht, fun m h ↦ .inr (hm m h)⟩
    | step _ mid ht hm => exact ⟨mid, ht, fun m h ↦ .inl (hm m h)⟩
  · obtain ⟨mid, ht, hm⟩ := hp x hx
    exact ⟨mid, ht, fun m h ↦ .inr (hm m h)⟩

/-- **The reduction's goal, parked**: a coupling of `τ` whose replay ends parked, every replayed entry disciplined
at its start, the start a state of the derivation or parked (`closedOut_park`'s set), the buffers as the reduction
keeps them. -/
def ParkedT (O : Oracle) (T : Target) (e : Env) (σ0 : CState) (t0 : Thread) (τ : TState) : Prop :=
  ∃ x l y, Coupled3 O τ x l y ∧ (∀ i en, (i, en) ∈ l → OkEntry x.2 i en) ∧ Parked T e σ0 t0 y ∧
    (DEventually3 O (QSCG T e σ0 t0) x ∨ Parked T e σ0 t0 x) ∧ BufRun τ ∧ ∃ N, BufBelow τ N

/-- **From the tracked reduction's goal**: Abort on TSO, or a parked coupling. -/
theorem parkedT_of {O2 : Oracle} {e : Env} (he : EnvOk e (poolOE e O2)) (hX : ExtTraps (poolOE e O2))
    (hKR : KeepsRunning (poolOE e O2)) (hok : ProgStoresOk) (hf : WDepthFun e) (hstk : 80 ≤ e.stk)
    (hostk : e.ostack + 88 ≤ e.stk) (hi : SegImg) {T : Target} {errno : BitVec 64 → BitVec 64 → Prop}
    {σ0 : CState} {t0 : Thread} (hpre : PreMT T errno σ0 t0) (hs : Single σ0 t0) (h0 : e.i0 = 0)
    (herr : e.errno = errno) (hfit : Fits T) {τ : TState}
    (hτ : TsoGoal3 (poolOE e O2) Aborted τ ∨ TsoGoalT (poolOE e O2) (QSCG T e σ0 t0) τ) :
    Aborted τ.c ∨ ParkedT (poolOE e O2) T e σ0 t0 τ := by
  have hp := parked_steps he hX hKR hok hf hstk hostk hi hpre hs h0 herr hfit
  have hG := closedOut_park he hX hKR hok hf hstk hostk hi hpre hs h0 herr hfit
  rcases hτ with ⟨x, l, y, hc, l1, l2, z, -, -, r2, hz⟩ | ⟨x, l, y, hc, hDE, hn, hbr, hbN⟩
  · exact .inl (T0Park.Coupled3.aborted hc (Replay.aborted r2 hz))
  obtain ⟨l1, l2, z, -, -, r2, hq⟩ : ∃ l1 l2 z, l = l1 ++ l2 ∧ Replay (poolOE e O2) x l1 z ∧
      Replay (poolOE e O2) z l2 y ∧ QSCG T e σ0 t0 z :=
    Classical.byContradiction fun h ↦ hn fun l1 l2 z h1 h2 h3 hq ↦ h ⟨l1, l2, z, h1, h2, h3, hq⟩
  rcases hq with ha | hq
  · exact .inl (T0Park.Coupled3.aborted hc (Replay.aborted r2 ha))
  have hy : Parked T e σ0 t0 y := Replay.inv hp r2 hq
  have hna : ¬ Aborted y.1 := by
    obtain ⟨_, _, _, hR⟩ := hy
    exact rel0_not_aborted hR
  have hok' := hc.replay.ok (Q := QG Aborted) (fun _ _ w _ _ h3 hw ↦ hna (Replay.aborted h3 hw)) hG
    fun h ↦ hG x (.inl hDE) h
  exact .inr ⟨x, l, y, hc, hok', hy, .inl hDE, hbr, hbN⟩

end

end

end X86.Pilot.T0Tso
