module

public import ProverX64V3Clmul.Ntt.Transform.Facts

/-!
# The sink's admissibility gives the linearizable route's footprints

`TransformPre`'s `SinkAdmissible` has two branches: race-free (no block allocated, `B` empty) and linearizable
(`InvFrameB`). The pool's contract for linearizable jobs (`DrainSpecLinearizable`, and the kit's `kit_drain_lin`)
takes `ConfinedB` and `InvFrameB` with the renaming's blocks `B`. `sinkAdmissible_frames` gives them, with the
other side conditions that do not depend on the branch, from either branch: the race-free branch's `InvFrame`
is `InvFrameB` with `B` empty. `Pre.sinkFrames` states it for `transform`'s call.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64

@[expose] public section

section
variable [Kraken.Labels]

/-- **The sink's admissibility, in either branch, gives `ConfinedB` and `InvFrameB`** for the claims' effect
`claimEff be`: there are a renaming's blocks `B` (in the job's heap `H`) and pointer words `P`, and footprints `W`
and `R`, with `UpToBlocks`, `ConfinedB` and `InvFrameB` on the same `B`, `InvSame`, `ReadySame`, `FreeFrame`, and
the footprints in the job's bytes `J` off the regions `rs`. -/
theorem sinkAdmissible_frames {exe : Executable} {rt : Runtime} {Ss : Nat} {sink : Sink} {j : SinkJob}
    {first k : Nat} {blk} {σ : RtState} {T : Nat} {sc : Scratches} {cell : BitVec 64}
    {be : Nat → DataMem → DataMem} {Same : DataMem → DataMem → Prop} {Pre Inv : DataMem → Prop}
    {J : BitVec 64 → Prop} {H : DataMem → List (BitVec 64 × Nat)} {Ready : Claim → DataMem → Prop}
    {Free : BitVec 64 → Prop} {rs : List (BitVec 64 × Nat)} {n : Nat}
    (h : SinkAdmissible exe rt Ss sink j first k blk σ T sc cell be Same Pre Inv J H Ready Free rs n) :
    ∃ (B : DataMem → BitVec 64 → Prop) (P : BitVec 64 → Prop) (W R : Claim → BitVec 64 → Prop),
      UpToBlocks (claimEff be) Same B P ∧ ConfinedB (claimEff be) W R B cell ∧ InvFrameB Inv W B ∧
        (∀ d p, B d p → ∃ b ∈ H d, InRange b.1 b.2 p) ∧ InvSame Same Inv ∧ ReadySame Same Ready ∧
        FreeFrame (claimEff be) Inv Ready Free ∧ (∀ c p, W c p → J p ∧ ¬ InRegions rs p) := by
  obtain ⟨B, P, W, R, hu, hcf, hBH, hif, his, hrs, hff, -, hW, hbr⟩ := h
  refine ⟨B, P, W, R, hu, hcf, ?_, hBH, his, hrs, hff, hW⟩
  rcases hbr with ⟨-, hB, -⟩ | ⟨-, -, -, -, -, -, -, hifB, -⟩
  · exact fun d d' hi hk hs ↦ hif d d' hi hk fun p hp ↦ hs p fun h ↦ h.elim hp (hB d' p)
  · exact hifB

/-- **`transform`'s sink's frames** (`sinkAdmissible_frames` on `TransformPre`'s `SinkAdmissible`): for the blocks
of `2^k` rows of the plan's size, the claims' effect `claimEff (c.a.blockEff c.j k)`, the sink's `Same` and
invariant, the claims' readiness `claimReady`, the workers' scratch cells as `Free`, and the footprints in the
sink's bytes off the arguments', the tables' and the scratches' regions. -/
theorem Pre.sinkFrames {c : Call} (h : Pre c) :
    let k := c.a.blockLog c.T
    ∃ ev tb, ∃ (B : DataMem → BitVec 64 → Prop) (P : BitVec 64 → Prop) (W R : Claim → BitVec 64 → Prop),
      UpToBlocks (claimEff (c.a.blockEff c.j k)) c.j.Same B P ∧
        ConfinedB (claimEff (c.a.blockEff c.j k)) W R B c.cell ∧ InvFrameB c.j.Inv W B ∧
        (∀ d p, B d p → ∃ b ∈ c.H d, InRange b.1 b.2 p) ∧ InvSame c.j.Same c.j.Inv ∧
        ReadySame c.j.Same (c.a.claimReady c.j k) ∧
        FreeFrame (claimEff (c.a.blockEff c.j k)) c.j.Inv (c.a.claimReady c.j k)
          (fun p ↦ ∃ i < c.T, InRange (scratchCell (c.sc.tbs i) c.sc.off) scratchCellBytes p) ∧
        (∀ q p, W q p → c.J p ∧ ¬ InRegions (c.a.regions (reg c.m0 .rdi) (reg c.m0 .rsi) ev tb ++
          tableRegions transformTables ++ c.sc.regions c.T) p) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, ev, tb, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, hAdm, -⟩ := h.pre
  exact ⟨ev, tb, sinkAdmissible_frames hAdm⟩

end

end

end ProverX64V3Clmul.Ntt.Transform
