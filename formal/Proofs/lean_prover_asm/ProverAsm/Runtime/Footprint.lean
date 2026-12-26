module

public import ProverAsm.Runtime.Drain

/-!
# Disjoint writes commute

The schema for `chunks_mut`, `map_collect`, `fill` and `for_each*`: two effects on memory, each
writing only its footprint and writing there what depends only on what it reads and writes, commute
when neither writes what the other reads or writes (`commute_of_footprints`). On a dispatch's claims
this is `Commute` from `Confined` and `RaceFree` with no atomic words (`commute_of_raceFree`).
-/

namespace ProverAsm.Runtime

open NativeRustcX64

public section

/-- **Effects with disjoint footprints commute.** `f i` writes only `W i`, and what it writes
there depends only on `R i` and `W i`; likewise `f j`. If neither writes a byte that the other
reads or writes, running them in either order gives the same memory. -/
theorem commute_of_footprints {ι : Type} (f : ι → DataMem → DataMem)
    (W R : ι → BitVec 64 → Prop)
    (hw : ∀ i d, SameOutside d (f i d) (W i))
    (hr : ∀ i d d', (∀ p, R i p ∨ W i p → d.get? p = d'.get? p) →
      ∀ p, W i p → (f i d).get? p = (f i d').get? p)
    {i j : ι} (hij : ∀ p, W i p → ¬ (R j p ∨ W j p)) (hji : ∀ p, W j p → ¬ (R i p ∨ W i p))
    (d : DataMem) : f j (f i d) = f i (f j d) := by
  apply Std.ExtHashMap.ext_getElem?
  intro p
  simp only [← Std.ExtHashMap.get?_eq_getElem?]
  by_cases hj : W j p
  · -- `f j` reads the same bytes after `f i`, and `f i` does not write `p`.
    have hi : ¬ W i p := fun hi ↦ hji p hj (.inr hi)
    rw [hw i (f j d) p hi]
    refine hr j (f i d) d (fun q hq ↦ ?_) p hj
    exact hw i d q (fun hi' ↦ hij q hi' hq)
  · by_cases hi : W i p
    · rw [hw j (f i d) p hj]
      refine (hr i d (f j d) (fun q hq ↦ ?_) p hi)
      exact (hw j d q (fun hj' ↦ hji q hj' hq)).symm
    · rw [hw j _ p hj, hw i _ p hi, hw i _ p hi, hw j _ p hj]

/-- **`Confined` is `ConfinedB` with no block allocated.** -/
theorem confined_iff (eff : Claim → DataMem → DataMem) (W R : Claim → BitVec 64 → Prop) (cell : BitVec 64) :
    Confined eff W R cell ↔ ConfinedB eff W R (fun _ _ ↦ False) cell :=
  ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨fun c d p hp ↦ h1 c d p fun h ↦ hp (.inl h), h2, h3⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨fun c d p hp ↦ h1 c d p fun h ↦ hp (h.resolve_right id), h2, h3⟩⟩

/-- **A race-free dispatch's claims commute**: with footprints that confine the claims' effects
and no byte that one concurrent claim writes and the other reads or writes. -/
theorem commute_of_raceFree {eff : Claim → DataMem → DataMem} {W R : Claim → BitVec 64 → Prop}
    {cell : BitVec 64} (hc : Confined eff W R cell) (hr : RaceFree W R (fun _ ↦ False)) :
    Commute eff := by
  intro c c' hcc d
  have hcc' : Concurrent c' c := ⟨fun h ↦ hcc.1 h.symm, hcc.2.symm⟩
  exact commute_of_footprints eff W R hc.1 hc.2.1 (fun p h h' ↦ hr c c' hcc p h h')
    (fun p h h' ↦ hr c' c hcc' p h h') d

/-- The bytes that `drain`'s postcondition leaves unstated: the scratch stack, the counter with the pool's two counts of
joined workers (`Counts`), and the memory the runtime may change (`RtMem`, with the runtime at `σ` and the workers' scratches holding
`lines`). -/
@[expose] def DrainFrame (S : Nat) (σ : RtState) (T : Nat) (lines : Nat → BitVec 64 × Nat)
    (m : MachineData) (q : BitVec 64) : Prop :=
  scratch m (S + drainFrame) q ∨ (InRange (reg m .rdi + BitVec.ofNat 64 poolCounter) 8 q ∨ Counts (reg m .rdi) q) ∨
    RtMem σ T lines m.dmem q

end

end ProverAsm.Runtime
