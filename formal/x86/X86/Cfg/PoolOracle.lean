module

public import X86.Cfg.TsoOracle
public import X86.Cfg.TsoRed3Fix

/-!
# The pool's external functions as an oracle: lemmas

`poolOracle` (`EndConc`, trusted) is the semantics of the pool's five external functions (libc's `syscall` for the
futex calls, `pthread_attr_init`, `pthread_attr_setstacksize`, `pthread_create`, `pthread_attr_destroy`) on the machine
of `ConcState`, each call one atomic step; `EndConc`'s module doc describes it (spurious futex wake-ups within each
thread's budget, `pthread_create` failing into Abort).

**Proved**: every call changes no other running thread (`keepsRunning_poolOracle`, the hypothesis of
`tsoReduction3`), also with the allocator (`keepsRunning_allocOracle`, `KeepsRunning.join`); every call writes only
its footprint and bytes that were not data memory, and keeps every byte of data memory (`poolOracle_frame`,
`poolOracle_kept`); the futex calls the pool makes and the attr calls have outcomes (`PoolOracleTotal`).
-/

namespace X86.Conc

open Std

@[expose] public section

/-! ## Other running threads are kept -/

theorem setThread_ne {ts : Nat → Option Thread} {i j : Nat} {t : Thread} (h : j ≠ i) : setThread ts i t j = ts j := by
  simp [setThread, h]

theorem wakeThreads_run {a : BitVec 64} {ts : Nat → Option Thread} {k : Nat} {u : Thread} (h : ts k = some u)
    (hr : u.status = .run) : wakeThreads a ts k = some u := by
  simp only [wakeThreads, h, Option.map_some, hr, wakeStatus]
  rw [← hr]

/-- **The pool's calls leave every other running thread as it was.** -/
theorem keepsRunning_poolOracle (stk : Nat) (img : List UInt8) (scratch : Thread → BitVec 64 → Prop)
    (ext : Int64 → Option PoolFn) : KeepsRunning (poolOracle stk img scratch ext) := by
  rintro a i σ σ' ⟨f, t, -, -, he⟩ k hk u hu hr
  cases f with
  | syscall =>
    obtain ⟨-, -, ⟨-, -, v, -, t', hth, -⟩ | ⟨-, -, t', hth, -⟩⟩ := he
    · rw [hth, setThread_ne hk, hu]
    · rw [hth, setThread_ne hk, wakeThreads_run hu hr]
  | attrInit | attrDestroy =>
    obtain ⟨-, -, t', hth, -⟩ := he
    rw [hth, setThread_ne hk, hu]
  | attrSetStack =>
    obtain ⟨-, -, -, t', hth, -⟩ := he
    rw [hth, setThread_ne hk, hu]
  | create =>
    obtain ⟨-, ⟨-, k', t', u', hk', hnone, hth, -⟩ | rfl⟩ := he
    · have : k ≠ k' := fun h ↦ by subst h; rw [hu] at hnone; cases hnone
      rw [hth, setThread_ne this, setThread_ne hk, hu]
    · show setThread σ.threads i _ k = _
      rw [setThread_ne hk, hu]

/-- **The allocator's calls leave every other thread as it was.** -/
theorem keepsRunning_allocOracle (stack : Nat) (ext : Int64 → Option AllocFn) :
    KeepsRunning (allocOracle stack ext) := by
  rintro a i σ σ' ⟨f, t, t', -, -, hth, -⟩ k hk u hu -
  rw [hth, setThread_ne hk, hu]

theorem KeepsRunning.join {O1 O2 : Oracle} (h1 : KeepsRunning O1) (h2 : KeepsRunning O2) :
    KeepsRunning (O1.join O2) := by
  rintro a i σ σ' ⟨c1, c2⟩
  by_cases ha : O1.isExt a
  · exact h1 a i σ σ' (c1 ha)
  · exact h2 a i σ σ' (c2 ha)

/-! ## The frame -/

/-- **A call writes only its footprint and bytes that were not data memory.** -/
theorem poolOracle_frame {stk : Nat} {img : List UInt8} {scratch : Thread → BitVec 64 → Prop}
    {ext : Int64 → Option PoolFn} {a : Int64} {i : Nat} {σ σ' : CState} {f : PoolFn} {t : Thread}
    (hf : ext a = some f) (ht : σ.threads i = some t) (h : (poolOracle stk img scratch ext).call a i σ σ') :
    σ'.live = σ.live ∧ ∀ p, (σ.mem[p]?).isSome → ¬ poolFp scratch f t p → σ'.mem[p]? = σ.mem[p]? := by
  obtain ⟨f', t', hf', ht', he⟩ := h
  rw [hf] at hf'
  cases hf'
  rw [ht] at ht'
  cases ht'
  cases f with
  | syscall =>
    obtain ⟨-, ⟨hl, hw, -⟩, -⟩ := he
    exact ⟨hl, fun p _ hp ↦ hw p fun hs ↦ hp (.inl hs)⟩
  | attrInit | attrDestroy =>
    obtain ⟨-, ⟨hl, hw, -⟩, -⟩ := he
    exact ⟨hl, fun p _ hp ↦ hw p hp⟩
  | attrSetStack =>
    obtain ⟨-, -, ⟨hl, hw, -⟩, -⟩ := he
    exact ⟨hl, fun p _ hp ↦ hw p hp⟩
  | create =>
    obtain ⟨-, ⟨hl, k, t', u, -, -, -, -, -, hnew, -, hw⟩ | rfl⟩ := he
    · refine ⟨hl, fun p hm hp ↦ hw p hp fun hn ↦ ?_⟩
      rcases hn with hn | hn
      · rw [(hnew.stack p hn).1] at hm
        cases hm
      · rw [hnew.tlsFresh p hn] at hm
        cases hm
    · exact ⟨rfl, fun _ _ _ ↦ rfl⟩

/-- **A call keeps every byte of data memory.** -/
theorem poolOracle_kept {stk : Nat} {img : List UInt8} {scratch : Thread → BitVec 64 → Prop}
    {ext : Int64 → Option PoolFn} {a : Int64} {i : Nat} {σ σ' : CState}
    (h : (poolOracle stk img scratch ext).call a i σ σ') : Kept σ.mem σ'.mem := by
  obtain ⟨f, t, hf, ht, he⟩ := h
  have hfr := (poolOracle_frame hf ht ⟨f, t, hf, ht, he⟩).2
  intro p hp
  rw [ExtHashMap.get?_eq_getElem?] at hp ⊢
  have hp' : (σ.mem[p]?).isSome := hp
  by_cases hfp : poolFp scratch f t p
  · cases f with
    | syscall =>
      obtain ⟨-, ⟨-, -, hd⟩, -⟩ := he
      rcases hfp with hs | hs
      · exact (hd p hs).2 hp'
      · exact hs.elim
    | attrInit | attrDestroy =>
      obtain ⟨-, ⟨-, -, hd⟩, -⟩ := he
      exact (hd p hfp).2 hp'
    | attrSetStack =>
      obtain ⟨-, -, ⟨-, -, hd⟩, -⟩ := he
      exact (hd p hfp).2 hp'
    | create =>
      obtain ⟨-, ⟨-, k, t', u, -, -, -, -, -, -, hd, -⟩ | rfl⟩ := he
      · exact (hd p hfp).2 hp'
      · exact hp'
  · rw [hfr p hp' hfp]
    exact hp'

end

end X86.Conc
