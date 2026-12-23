module

public import Bridge.ProverAsm.Statement.Runtime
public import ProverAsm.Runtime.Bytes

/-!
# The workers' scratches after the pool's setup

The first dispatch sets the pool up (`PoolInitSpec`): it creates the `T - 1` worker threads, each
with its block of thread-local storage, whose `SCRATCH` holds the scratch a thread starts with
(`WorkersFresh`). The dispatcher's own scratch is where its earlier passes left it. Together they
are the workers' scratches that a later dispatch's job names (`TlsScratch`): `tlsScratch_of_poolInit`
proves it from the setup's postcondition, given that the dispatcher's scratch is data memory the
runtime does not own, off the scratch stack and off `POOL` (which the setup writes).
-/

namespace ProverAsm.Runtime

open NativeRustcX64

@[expose] public section

/-- A word survives a change of memory outside `R`, if none of its mapped bytes is in `R`. -/
theorem WordAt.of_sameOutside {d d' : DataMem} {R : BitVec 64 → Prop} {a : BitVec 64} {n v : Nat}
    (h : WordAt d a n v) (hs : SameOutside d d' R)
    (hr : ∀ i < n, (d.get? (a + BitVec.ofNat 64 i)).isSome → ¬ R (a + BitVec.ofNat 64 i)) :
    WordAt d' a n v :=
  h.of_agree fun i hi ↦ hs _ (hr i hi (h.1 i hi))

/-- `cell + k + i` is byte `k + i` of the cell. -/
theorem add_ofNat_add (cell : BitVec 64) (k i : Nat) :
    cell + BitVec.ofNat 64 k + BitVec.ofNat 64 i = cell + BitVec.ofNat 64 (k + i) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- **A scratch survives a change of memory outside `R`** that keeps mapped memory mapped, if no
mapped byte of its cell is in `R`. -/
theorem ScratchAt.of_sameOutside {d d' : DataMem} {R : BitVec 64 → Prop} {cell : BitVec 64}
    {line : BitVec 64 × Nat} (h : ScratchAt d cell line) (hk : Kept d d') (hs : SameOutside d d' R)
    (hr : ∀ i < scratchCellBytes,
      (d.get? (cell + BitVec.ofNat 64 i)).isSome → ¬ R (cell + BitVec.ofNat 64 i)) :
    ScratchAt d' cell line := by
  obtain ⟨h0, h8, h16, ⟨len, h24, hlen⟩, ⟨s, h32, hs32⟩, hal, hnw, hmap, hcm, hcnw⟩ := h
  have off : ∀ k n, k + n ≤ scratchCellBytes → ∀ i < n,
      (d.get? (cell + BitVec.ofNat 64 k + BitVec.ofNat 64 i)).isSome →
        ¬ R (cell + BitVec.ofNat 64 k + BitVec.ofNat 64 i) := fun k n hkn i hi hm ↦ by
    rw [add_ofNat_add] at hm ⊢
    exact hr _ (by omega) hm
  have h0' : ∀ i < 8, (d.get? (cell + BitVec.ofNat 64 i)).isSome → ¬ R (cell + BitVec.ofNat 64 i) :=
    fun i hi ↦ hr i (by unfold scratchCellBytes; omega)
  exact ⟨h0.of_sameOutside hs h0', h8.of_sameOutside hs (off 8 8 (by decide)),
    h16.of_sameOutside hs (off 16 8 (by decide)),
    ⟨len, h24.of_sameOutside hs (off 24 8 (by decide)), hlen⟩,
    ⟨s, h32.of_sameOutside hs (off 32 1 (by decide)), hs32⟩, hal, hnw, fun i hi ↦ hk _ (hmap i hi),
    fun i hi ↦ hk _ (hcm i hi), hcnw⟩

/-- The scratch a thread starts with holds no lines. -/
theorem not_inScratch_empty_lines {p : BitVec 64} :
    ¬ InRange (lineBlock scratchEmpty).1 (lineBlock scratchEmpty).2 p := by
  simp [InRange, lineBlock, scratchEmpty]

/-- **The workers' scratches after the pool's setup**: worker `0` is the dispatcher, with its
scratch at `tb`'s `SCRATCH` holding `line0`, apart from its cell, and worker `i > 0` has the fresh
scratch of `WorkersFresh`. -/
theorem tlsScratch_of_poolInit [Kraken.Labels] {rt : Runtime} {S T off : Nat} {σ σ' : RtState}
    {p wp tb : BitVec 64} {tbs : Nat → BitVec 64} {m m' : MachineData} {line0 : BitVec 64 × Nat}
    (hpost : RtPost rt S σ σ' (InRange (addrOf poolLabel) 16) m m') (hkl : KeepsLive σ σ')
    (hw : WorkersFresh S σ σ' p wp T tbs off m m')
    (hs : ScratchAt m.dmem (scratchCell tb off) line0)
    (hl : 0 < line0.2 → lineBlock line0 ∈ σ.live)
    (hcl : ∀ q, InRange (scratchCell tb off) scratchCellBytes q →
      ¬ InRange (lineBlock line0).1 (lineBlock line0).2 q)
    (hapart : ∀ q, InScratch (scratchCell tb off) line0 q →
      (m.dmem.get? q).isSome ∧ ¬ σ.own q ∧ ¬ scratch m S q ∧ ¬ InRange (addrOf poolLabel) 16 q) :
    TlsScratch σ' T (fun i ↦ if i = 0 then tb else tbs i) off
      (fun i ↦ if i = 0 then line0 else scratchEmpty) m'.dmem := by
  obtain ⟨⟨_, hk⟩, -, -, hso, hown', -⟩ := hpost
  -- A byte of the dispatcher's scratch is in no worker's cell.
  have h0w : ∀ j, 0 < j → j < T → ∀ q, InScratch (scratchCell tb off) line0 q →
      ¬ InRange (scratchCell (tbs j) off) scratchCellBytes q := fun j hj hjT q hq hc ↦ by
    obtain ⟨hm, hown, -, -⟩ := hapart q hq
    rcases ((hw j hj hjT).2 q hc).1 with h | h
    · exact hown h
    · simp only [Option.isNone_iff_eq_none] at h
      rw [h] at hm
      cases hm
  intro i hi
  by_cases hi0 : i = 0
  · subst hi0
    simp only [↓reduceIte]
    refine ⟨hs.of_sameOutside hk hso fun k hk' hm ↦ ?_, fun h ↦ hkl _ (hl h),
      fun j hj hij q hq ↦ ?_, fun q hq ↦ ⟨fun h ↦ ?_, hcl q hq⟩⟩
    · unfold scratchCellBytes at hk'
      obtain ⟨-, hown, hsc, hpl⟩ := hapart (scratchCell tb off + BitVec.ofNat 64 k)
        (.inl (by unfold InRange scratchCellBytes; bv_omega))
      rintro (h | h | h | h)
      · exact hown h
      · exact hsc h
      · exact hpl h
      · simp only [Option.isNone_iff_eq_none] at h
        rw [h] at hm
        cases hm
    · simp only [Ne.symm hij, ↓reduceIte]
      intro h
      rcases h with h | h
      · exact h0w j (Nat.pos_of_ne_zero (Ne.symm hij)) hj q hq h
      · exact not_inScratch_empty_lines h
    · obtain ⟨hm, hown, -, hpl⟩ := hapart q (.inl hq)
      rcases hown' q h with h | h | h
      · exact hown h
      · simp only [Option.isNone_iff_eq_none] at h
        rw [h] at hm
        cases hm
      · exact hpl h
  · simp only [hi0, ↓reduceIte]
    have hpos : 0 < i := Nat.pos_of_ne_zero hi0
    refine ⟨(hw i hpos hi).1, fun h ↦ absurd h (by simp [scratchEmpty]), fun j hj hij q hq ↦ ?_,
      fun q hq ↦ ⟨((hw i hpos hi).2 q hq).2.1, not_inScratch_empty_lines⟩⟩
    have hq' : InRange (scratchCell (tbs i) off) scratchCellBytes q :=
      Or.resolve_right hq not_inScratch_empty_lines
    by_cases hj0 : j = 0
    · subst hj0
      simp only [↓reduceIte]
      exact fun h ↦ h0w i hpos hi q h hq'
    · simp only [hj0, ↓reduceIte]
      intro h
      rcases h with h | h
      · exact ((hw i hpos hi).2 q hq').2.2.2.2 j (Nat.pos_of_ne_zero hj0) hj (Ne.symm hij) h
      · exact not_inScratch_empty_lines h

end

end ProverAsm.Runtime
