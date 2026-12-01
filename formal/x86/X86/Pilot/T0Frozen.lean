module

public import X86.Pilot.T0Tso
public import X86.Cfg.PoolDexec

/-!
# A frozen thread forces the goal (Quiet's parked couplings)

A running thread at an address with no directive is frozen (`Frozen`): its disciplined step is a stutter (`Stut`),
changing only the memory it carries (`frozen_step`; not an external call, by `ExtTraps`). Every schedule may pick it,
so a derivation reaches its goal already at a state where it is frozen, for a goal the stutter keeps
(`eventually_frozen`). `QSCG` is kept (`qscg_stut`), so a state of `closedOut_park`'s set with thread 0 frozen and no
thread aborted is parked (`parked_of_frozen`).
-/

namespace X86.Pilot.T0Frozen

open Std X86 X86.End X86.EndMT X86.Conc X86.Conc.Rel X86.Pilot.PoolEnd X86.Pilot.T0Rel X86.Pilot.T0Entry
  X86.Pilot.T0Goal X86.Pilot.T0Park X86.Pilot.T0Tso

@[expose] public section

section
variable [Host]

/-- **Thread `i` frozen**: running at an address with no directive. -/
def Frozen (i : Nat) (z : CState × Ghost) : Prop :=
  ∃ t, z.1.threads i = some t ∧ t.status = .run ∧ Host.exe.directivesAtAddress t.pc = []

/-- **A stutter of thread `i`**: the same ghost, memory, live blocks and other threads, thread `i` the same up to the
memory it carries. -/
def Stut (i : Nat) (z z' : CState × Ghost) : Prop :=
  z'.2 = z.2 ∧ z'.1.mem = z.1.mem ∧ z'.1.live = z.1.live ∧ (∀ j, j ≠ i → z'.1.threads j = z.1.threads j) ∧
    normThreads z'.1.threads i = normThreads z.1.threads i

/-- **A frozen thread's disciplined step is a stutter.** -/
theorem frozen_step {O : Oracle} (hX : ExtTraps O) {i : Nat} {z : CState × Ghost} (hz : Frozen i z)
    {mid : CState × Ghost → Prop} (h : dexec3 O z.1 z.2 i mid) : ∃ z', mid z' ∧ Stut i z z' ∧ Frozen i z' := by
  obtain ⟨t, ht, hrun, hd⟩ := hz
  have hd' : Host.exe.directivesAtAddress (t.view (restrictTo z.1.mem (accOf z.2 i t))).pc = [] := hd
  have hne : ¬ O.isExt t.pc := fun he ↦ hX _ (fun _ ↦ True) he ((step1_none hd' _).mpr trivial)
  have hlk : lockedAt t.pc = false := by simp [lockedAt, instrAt, hd]
  have hs := (h.1 t ht hrun).2.2 hne hlk
  rw [step1_none hd'] at hs
  obtain ⟨-, hm⟩ := hs
  have hdirty : dexec.setDirty z.2 i t (entryOf t (restrictTo z.1.mem (accOf z.2 i t))
      (t.view (restrictTo z.1.mem (accOf z.2 i t))).data.dmem) = z.2.dirty := funext fun j ↦ by
    unfold dexec.setDirty
    split
    · rename_i hj
      subst hj
      have hn : ¬ ∃ p, p ∈ (entryOf t (restrictTo z.1.mem (accOf z.2 j t))
          (t.view (restrictTo z.1.mem (accOf z.2 j t))).data.dmem).bytes ∧ z.2.own p = .shared := by
        rintro ⟨p, hp, -⟩
        have hp' := ExtHashMap.mem_iff_isSome_getElem?.mp hp
        simp [entryOf, written, instrAt, hd, Thread.view, ExtHashMap.getElem?_filter'] at hp'
      simp [hn]
    · rfl
  refine ⟨_, hm, ⟨?_, liftView_restrict, rfl, fun j hj ↦ ?_, ?_⟩,
    t.withDmem (liftView z.1.mem (accOf z.2 i t) (restrictTo z.1.mem (accOf z.2 i t))), ?_, hrun, hd⟩
  · show ({ own := z.2.own, dirty := dexec.setDirty z.2 i t _ } : Ghost) = z.2
    rw [hdirty]
  · simp [CState.after, setThread, hj]
  · simp [normThreads, CState.after, setThread, ht, Thread.norm, Thread.view]
  · simp [CState.after, setThread, Thread.withDmem, Thread.view]

/-- **A derivation reaches its goal at a state where a thread is frozen**, the goal kept back along stutters. -/
theorem eventually_frozen {O : Oracle} (hX : ExtTraps O) {i : Nat} {Q : CState × Ghost → Prop}
    (hQ : ∀ z z', Stut i z z' → Frozen i z → Q z' → Q z) {z : CState × Ghost} (h : DEventually3 O Q z)
    (hz : Frozen i z) : Q z := by
  induction h with
  | done _ hq => exact hq
  | step z mid ht _ ih =>
    obtain ⟨t, ht0, hrun, hd⟩ := hz
    obtain ⟨z', hm, hst, hz'⟩ := frozen_step hX ⟨t, ht0, hrun, hd⟩ (ht.2 i ⟨t, ht0, hrun⟩)
    exact hQ z z' hst ⟨t, ht0, hrun, hd⟩ (ih z' hm hz')

omit [Host] in
/-- A stutter keeps an aborted thread, back. -/
theorem Stut.aborted {i : Nat} {z z' : CState × Ghost} (h : Stut i z z') (ha : Aborted z'.1) : Aborted z.1 := by
  obtain ⟨j, tj, hj, hab⟩ := ha
  by_cases hji : j = i
  · subst hji
    have hn := h.2.2.2.2
    simp only [normThreads, hj, Option.map_some] at hn
    cases ht : z.1.threads j with
    | none => rw [ht] at hn; cases hn
    | some t =>
      rw [ht, Option.map_some, Option.some.injEq] at hn
      exact ⟨j, t, ht, by rw [← hab]; exact (congrArg Thread.status hn).symm⟩
  · exact ⟨j, tj, by rw [← h.2.2.2.1 j hji]; exact hj, hab⟩

end

section
variable [Host] [AllocModel]

/-- **A stutter of thread 0 keeps it parked, back.** -/
theorem Stut.parked {T : Target} {e : Env} {σ0 : CState} {t0 : Thread} {z z' : CState × Ghost} (h : Stut 0 z z')
    (hp : Parked T e σ0 t0 z') : Parked T e σ0 t0 z := by
  obtain ⟨hg, hm, hl, hth, hn⟩ := h
  obtain ⟨s, V, hG, t', d, ht', hrun, rfl, hvw, hI⟩ := hp
  obtain ⟨t, ht, he⟩ := normThreads_some_at hn.symm ht'
  have hv : t'.view d = t.view d := by rw [he]; rfl
  have hI' : Inv0 e t0.fs σ0.mem V z'.1 z.2 := hg ▸ hI
  refine ⟨_, V, hv ▸ hG, t, d, ht, ?_, hv, ⟨fun p hr ↦ ?_, fun q ↦ ?_⟩,
    inv0_after hI' (fun j hj ↦ (hth j hj).symm) ht' ht ?_ ?_ (fun p ↦ by rw [hm]) (fun p _ ↦ by rw [hm])⟩
  · rw [← hrun, he]; rfl
  · rw [← hm]; exact hvw.mem p hr
  · rw [← hl]; exact hvw.live q
  · rw [he]; rfl
  · rw [he]; rfl

/-- **`QSCG` is kept back along a stutter of thread 0.** -/
theorem qscg_stut {T : Target} {e : Env} {σ0 : CState} {t0 : Thread} {z z' : CState × Ghost} (h : Stut 0 z z')
    (hq : QSCG T e σ0 t0 z') : QSCG T e σ0 t0 z :=
  hq.imp h.aborted h.parked

/-- **Frozen in `closedOut_park`'s set, not aborted: parked.** -/
theorem parked_of_frozen {O : Oracle} (hX : ExtTraps O) {T : Target} {e : Env} {σ0 : CState} {t0 : Thread}
    {z : CState × Ghost} (hG : DEventually3 O (QSCG T e σ0 t0) z ∨ Parked T e σ0 t0 z) (hz : Frozen 0 z)
    (hna : ¬ Aborted z.1) : Parked T e σ0 t0 z :=
  hG.elim (fun h ↦ (eventually_frozen hX (fun _ _ hs _ hq ↦ qscg_stut hs hq) h hz).resolve_left hna) id

end

end

end X86.Pilot.T0Frozen
