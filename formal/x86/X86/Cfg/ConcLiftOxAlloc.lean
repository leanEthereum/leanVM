module

public import X86.Cfg.ConcLiftOxPool

/-!
# The allocator's oracle meets `OracleExtendI`, and so does the binary's joined oracle

Every allocator function is `idle` (the pool never calls the allocator, and a family that does not allocate has no
task that does): with no added bytes, the larger state differs from the smaller one only in the threads' memory field
and in other running threads, which a call neither reads nor changes (`oracleExtendI_allocOracle`). Oracles over
disjoint names join (`OracleExtendI.join`), so the binary's oracle, the pool's functions then the allocator's, meets
`OracleExtendI` with `pthread_create` and the allocator `idle` (`oracleExtendI_binOracle`).
-/

namespace X86.Conc

open Std

@[expose] public section

/-- **The allocator does not see bytes it is not given**: every call `idle`. -/
theorem oracleExtendI_allocOracle (stack : Nat) (ext : Int64 → Option AllocFn) :
    OracleExtendI (allocOracle stack ext) (fun _ ↦ True) := by
  intro a k σ σr X hl hk hj _ hnX _ hid ⟨σ0, f, t, t', hf, ht, hth, hret, heff, hfr, hra⟩
  have hX0 : ∀ p, ¬ X p := hid trivial
  have hm : σr.mem = σ.mem := mem_ext fun p ↦ hnX p (hX0 p)
  rw [ht] at hk
  obtain ⟨d, htr⟩ := normT_some hk
  obtain ⟨mr, thr, lr⟩ := σr
  obtain rfl : mr = σ.mem := hm
  obtain rfl : lr = σ.live := hl
  refine ⟨⟨⟨σ0.mem, setThread thr k t', σ0.live⟩, ?_⟩, ?_⟩
  · cases f <;> exact ⟨_, _, t', hf, htr, rfl, hret, heff, hfr, hra⟩
  rintro σr' ⟨f', tr', t'', hf', htr', hth', hret', heff', hfr', hra'⟩
  rw [hf] at hf'; cases hf'
  rw [htr] at htr'; cases htr'
  refine ⟨⟨σr'.mem, setThread σ.threads k t'', σr'.live⟩, ?_, rfl, ?_, fun j hjk hn ↦ ?_,
    fun p hx ↦ absurd hx (hX0 p), fun _ _ ↦ rfl⟩
  · cases f <;> exact ⟨_, t, t'', hf, ht, rfl, hret', heff', hfr', hra'⟩
  · rw [hth']; simp [setThread]
  · rw [hth']
    show normT (setThread thr k t'' j) = normT (setThread σ.threads k t'' j)
    rw [setThread_ne hjk, setThread_ne hjk]; exact hn

/-- **Oracles over disjoint names join**: a call is the first's where it names it, the second's elsewhere. -/
theorem OracleExtendI.join {O1 O2 : Oracle} {idle1 idle2 : Int64 → Prop} (h1 : OracleExtendI O1 idle1)
    (h2 : OracleExtendI O2 idle2) :
    OracleExtendI (O1.join O2) (fun a ↦ (O1.isExt a → idle1 a) ∧ (¬ O1.isExt a → idle2 a)) := by
  intro a k σ σr X hl hk hj hXn hnX hXs hid ⟨σ0, c1, c2⟩
  by_cases h : O1.isExt a
  · obtain ⟨⟨σr', hr⟩, hcor⟩ := h1 a k σ σr X hl hk hj hXn hnX hXs (fun hi ↦ hid ⟨fun _ ↦ hi, fun hn ↦ absurd h hn⟩)
      ⟨σ0, c1 h⟩
    refine ⟨⟨σr', fun _ ↦ hr, fun hn ↦ absurd h hn⟩, fun σr' ⟨d1, _⟩ ↦ ?_⟩
    obtain ⟨σ', hc, rest⟩ := hcor σr' (d1 h)
    exact ⟨σ', ⟨fun _ ↦ hc, fun hn ↦ absurd h hn⟩, rest⟩
  · obtain ⟨⟨σr', hr⟩, hcor⟩ := h2 a k σ σr X hl hk hj hXn hnX hXs (fun hi ↦ hid ⟨fun hy ↦ absurd hy h, fun _ ↦ hi⟩)
      ⟨σ0, c2 h⟩
    refine ⟨⟨σr', fun hy ↦ absurd hy h, fun _ ↦ hr⟩, fun σr' ⟨_, d2⟩ ↦ ?_⟩
    obtain ⟨σ', hc, rest⟩ := hcor σr' (d2 h)
    exact ⟨σ', ⟨fun hy ↦ absurd hy h, fun _ ↦ hc⟩, rest⟩

theorem OracleExtendI.mono {O : Oracle} {idle idle' : Int64 → Prop} (h : OracleExtendI O idle)
    (hi : ∀ a, idle a → idle' a) : OracleExtendI O idle' :=
  fun a k σ σr X hl hk hj hXn hnX hXs hid hex ↦ h a k σ σr X hl hk hj hXn hnX hXs (fun h ↦ hid (hi a h)) hex

/-- **The binary's oracle**: the pool's functions, then the allocator's. -/
def binOracle (stk : Nat) (img : List UInt8) (errno : BitVec 64 → BitVec 64 → Prop) (pext : Int64 → Option PoolFn)
    (stack : Nat) (aext : Int64 → Option AllocFn) : Oracle :=
  (poolOracleR stk img errno stack pext).join (allocOracle stack aext)

/-- The functions called only outside tasks: `pthread_create` and the allocator's. -/
def binIdle (pext : Int64 → Option PoolFn) (a : Int64) : Prop := pext a = some .create ∨ pext a = none

theorem oracleExtendI_binOracle (stk : Nat) (img : List UInt8) (errno : BitVec 64 → BitVec 64 → Prop)
    (pext : Int64 → Option PoolFn) (stack : Nat) (aext : Int64 → Option AllocFn) :
    OracleExtendI (binOracle stk img errno pext stack aext) (binIdle pext) :=
  ((oracleExtendI_poolOracleR stk img errno stack pext).join (oracleExtendI_allocOracle stack aext)).mono
    fun a ⟨h1, _⟩ ↦ by
      by_cases hp : pext a = none
      · exact .inr hp
      · exact .inl (h1 (Option.isSome_iff_ne_none.mpr hp))

theorem keepsRunning_binOracle (stk : Nat) (img : List UInt8) (errno : BitVec 64 → BitVec 64 → Prop)
    (pext : Int64 → Option PoolFn) (stack : Nat) (aext : Int64 → Option AllocFn) :
    KeepsRunning (binOracle stk img errno pext stack aext) :=
  (keepsRunning_poolOracleR stk img errno stack pext).join (keepsRunning_allocOracle stack aext)

end

end X86.Conc
