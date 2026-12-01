module

public import X86.Cfg.ConcLiftRKit

/-!
# The lifting theorem for allocating families: `endOracle`'s allocator

The machine's allocator is `allocOracleA` guarded by `AllocGuard`, then the caller's `errno` written (`AllocInA`).

* `allocOracleA_guard_total`: where `allocOracleA` has an outcome the guarded one has one (Abort for an allocation,
  `free`'s outcome dropping a block).
* `localCall3_guard`, `localCall3_errnoW`: the guard and the `errno` writes keep a call local (the guard reads only
  the registry, which `Unseen3` and `SameMove3` keep; the caller's `errno` is its own, so the same on both states).
* `RelR.mem_congr`: the relation survives a change of the real memory at a task in progress's `errno` bytes that keeps
  them data memory.
-/

namespace X86.Conc

open Std X86.End

@[expose] public section

theorem allocGuard_of_shrink {i : Nat} {σ σ' : CState} (h : ∀ q n, σ'.live q = some n → σ.live q = some n) :
    AllocGuard i σ σ' :=
  fun q n h1 h2 ↦ absurd (h q n h1) h2

/-- **The guarded allocator has an outcome** where `allocOracleA` has one. -/
theorem allocOracleA_guard_total {stack : Nat} {ext : Int64 → Option AllocFn} {a : Int64} {i : Nat} {σ σ1 : CState}
    (h : (allocOracleA stack ext).call a i σ σ1) : ∃ σ', ((allocOracleA stack ext).guard AllocGuard).call a i σ σ' := by
  obtain ⟨⟨f, t, ha, ht, hn⟩, hc⟩ := h
  cases f with
  | free =>
    rcases hc with hD | ⟨f', -, hf', hnf, -⟩
    · refine ⟨σ1, ⟨⟨.free, t, ha, ht, hn⟩, .inl hD⟩, allocGuard_of_shrink fun q n hq ↦ ?_⟩
      obtain ⟨⟨⟨f', t1, t', hf', ht1, -, -, heff, -⟩, -⟩, -⟩ := hD
      rw [ha] at hf'; cases hf'
      rw [ht] at ht1; cases ht1
      rcases heff with ⟨-, hl⟩ | ⟨-, -, -, hl⟩
      · rw [← hl]; exact hq
      · rw [hl] at hq
        by_cases e : q = reg (tdata t σ.mem) .rdi
        · simp [e] at hq
        · simpa [e] using hq
    · rw [ha] at hf'; cases hf'; exact absurd rfl hnf
  | malloc | calloc | posixMemalign | realloc =>
    exact ⟨abortAt σ i t, ⟨⟨_, t, ha, ht, hn⟩, .inr ⟨_, t, ha, nofun, ht, rfl⟩⟩,
      allocGuard_of_shrink fun _ _ h ↦ h⟩

/-- **The guard keeps a call local.** -/
theorem localCall3_guard {stack : Nat} {ext : Int64 → Option AllocFn} {a : Int64} {σ : CState} {g : Ghost} {i : Nat}
    (h : LocalCall3 (allocOracleA stack ext) a σ g i) :
    LocalCall3 ((allocOracleA stack ext).guard AllocGuard) a σ g i := by
  intro σ2 hu
  obtain ⟨⟨σ21, h21⟩, hcorr⟩ := h σ2 hu
  refine ⟨allocOracleA_guard_total h21, fun σ2' ⟨hc2, hg2⟩ ↦ ?_⟩
  obtain ⟨σ', hc, hsm⟩ := hcorr σ2' hc2
  exact ⟨σ', ⟨hc, fun q n h1 h2 ↦ hg2 q n (by rw [hsm.1]; exact h1) (by rw [hu.1]; exact h2)⟩, hsm⟩

/-- An outcome of `O` is one of `O` with `errno` writes, writing nothing. -/
theorem errnoW_of {O : Oracle} {errno : BitVec 64 → BitVec 64 → Prop} {a : Int64} {i : Nat} {σ σ1 : CState}
    {t : Thread} (h : O.call a i σ σ1) (ht : σ.threads i = some t) (hm : ∀ p, errno t.fs p → (σ.mem[p]?).isSome) :
    (O.errnoW errno).call a i σ σ1 :=
  ⟨t, σ1, ht, hm, h, rfl, rfl, fun _ _ ↦ rfl, fun _ _ ↦ Iff.rfl⟩

/-- **`errno` writes keep a call local**, the caller's `errno` its own and data memory. -/
theorem localCall3_errnoW {O : Oracle} {errno : BitVec 64 → BitVec 64 → Prop} {a : Int64} {σ : CState} {g : Ghost}
    {i : Nat} {t : Thread} (h : LocalCall3 O a σ g i) (ht : σ.threads i = some t)
    (he : ∀ p, errno t.fs p → g.own p = .thread i ∧ (σ.mem[p]?).isSome) : LocalCall3 (O.errnoW errno) a σ g i := by
  intro σ2 hu
  obtain ⟨⟨σ21, h21⟩, hcorr⟩ := h σ2 hu
  have hn2 : normThreads σ2.threads i = some t.norm := by rw [hu.2.1]; simp [normThreads, ht]
  obtain ⟨t2, ht2, htn⟩ := normThreads_eq_some hn2
  have hfs : t2.fs = t.fs := by have e := congrArg (fun u : Thread ↦ u.fs) htn; exact e
  have hag : ∀ p, errno t.fs p → σ2.mem[p]? = σ.mem[p]? := fun p hp ↦ by
    rcases hu.2.2.2 p with e | ⟨⟨j, hj, hjo⟩, -⟩
    · exact e
    · rw [(he p hp).1] at hjo; exact absurd (Owner.thread.inj hjo).symm hj
  refine ⟨⟨σ21, errnoW_of h21 ht2 fun p hp ↦ ?_⟩, fun σ2' hc2 ↦ ?_⟩
  · rw [hfs] at hp; rw [hag p hp]; exact (he p hp).2
  obtain ⟨t2', σ1', ht2', -, hc1', hth, hWl, hWo, hWd⟩ := hc2
  rw [ht2] at ht2'; cases ht2'
  rw [hfs] at hWo hWd
  obtain ⟨σ1, hc1, hsm⟩ := hcorr σ1' hc1'
  let σ' : CState := ⟨liftView σ1.mem (errno t.fs) (restrictTo σ2'.mem (errno t.fs)), σ1.threads, σ1.live⟩
  have hE : ∀ p, errno t.fs p → σ'.mem[p]? = σ2'.mem[p]? := fun p hp ↦ by
    rw [← ExtHashMap.get?_eq_getElem?, ← ExtHashMap.get?_eq_getElem?]
    show (liftView σ1.mem (errno t.fs) (restrictTo σ2'.mem (errno t.fs))).get? p = _
    rw [liftView_of hp, rget_of hp]
  have hN : ∀ p, ¬ errno t.fs p → σ'.mem[p]? = σ1.mem[p]? := fun p hp ↦ by
    rw [← ExtHashMap.get?_eq_getElem?, ← ExtHashMap.get?_eq_getElem?]
    exact liftView_not hp (rget_not hp)
  have h11 : ∀ p, errno t.fs p → σ1'.mem[p]? = σ1.mem[p]? := fun p hp ↦ (hsm.2.2 p).1 (hag p hp)
  refine ⟨σ', ⟨t, σ1, ht, fun p hp ↦ (he p hp).2, hc1, rfl, rfl, hN, fun p hp ↦ ?_⟩, ?_, fun j ↦ ?_, fun p ↦ ?_⟩
  · rw [hE p hp, ← h11 p hp]; exact hWd p hp
  · show σ2'.live = σ1.live; rw [hWl]; exact hsm.1
  · show (_ → normThreads σ2'.threads j = normThreads σ1.threads j) ∧
      (_ → σ2'.threads j = σ2.threads j ∧ σ1.threads j = σ.threads j)
    rw [hth]; exact hsm.2.1 j
  · by_cases hp : errno t.fs p
    · exact ⟨fun _ ↦ (hE p hp).symm, fun hne ↦ absurd (hag p hp) hne⟩
    · rw [hWo p hp, hN p hp]; exact hsm.2.2 p

section
variable [Host] {stack : Nat} {ext : Int64 → Option AllocFn}
  {errno : BitVec 64 → BitVec 64 → Prop} {F : TaskFamily} {m0 : MachineData}
  {R0 : MachineData → Reg} {x : DState} {σr : CState} {gr : Ghost} {pf : Nat → Option PendRun} {N : Nat}

/-- **The relation survives `errno` writes**: a real state with the same threads and registry, the same bytes of data
memory, and different bytes only at a task in progress's `errno`. -/
theorem RelR.mem_congr (hrel : RelR stack ext errno F m0 R0 x σr gr pf N) {σ' : CState}
    (hth : σ'.threads = σr.threads) (hl : σ'.live = σr.live)
    (hdom : ∀ p, (σ'.mem.get? p).isSome ↔ (σr.mem.get? p).isSome)
    (hch : ∀ p, σ'.mem.get? p ≠ σr.mem.get? p → ∃ j q, pf j = some q ∧ errno (runFs q) p) :
    RelR stack ext errno F m0 R0 x σ' gr pf N := by
  have hsame : ∀ p, (∀ j q, pf j = some q → ¬ errno (runFs q) p) → σ'.mem.get? p = σr.mem.get? p :=
    fun p h ↦ Classical.byContradiction fun hne ↦ by
      obtain ⟨j, q, hq, he⟩ := hch p hne; exact h j q hq he
  have hheld : ∀ j q, pf j = some q → ∀ p, heldR F m0 q p → σ'.mem.get? p = σr.mem.get? p :=
    fun j q hq p hp ↦ hsame p fun j' q' hq' he ↦ hrel.err_not_held hq' hq he hp
  exact { hrel with
    thr := fun j hj ↦ by rw [hth]; exact hrel.thr j hj
    pend := fun j q hq ↦ by
      obtain ⟨ta, tr, hp⟩ := hrel.pend j q hq
      exact ⟨ta, tr, { hp with
        htr := by rw [hth]; exact hp.htr
        priv := fun p hpd ↦ by
          obtain ⟨h1, h2, h3⟩ := hp.priv p hpd
          exact ⟨by rw [hheld j q hq p (.inl hpd)]; exact h1, h2, h3⟩
        fresh := fun p hf ↦ by
          obtain ⟨h1, h2, h3⟩ := hp.fresh p hf
          exact ⟨by rw [hheld j q hq p (.inr hf)]; exact h1, h2, h3⟩
        rreal := fun r n hr ↦ by rw [hl]; exact hp.rreal r n hr }⟩
    out := fun p h1 h2 ↦ by rw [hsame p h2]; exact hrel.out p h1 h2
    live := fun r ↦ by rw [hl]; exact hrel.live r
    ufree := fun p k hn ↦ hrel.ufree p k (by
      cases h : σr.mem.get? p with
      | none => rfl
      | some v => have := (hdom p).mpr (by rw [h]; rfl); rw [hn] at this; cases this)
    nozero := fun hZ r ↦ by rw [hl]; exact hrel.nozero hZ r
    entry := fun r h1 h2 ↦ by rw [hl]; exact hrel.entry r h1 h2
    errB := fun j q hq p he ↦ by
      obtain ⟨e1, e2, e3⟩ := hrel.errB j q hq p he
      exact ⟨e1, (hdom p).mpr e2, e3⟩ }

end

end

end X86.Conc
