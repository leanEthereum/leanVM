module

public import ProverAsm.Runtime.MerkleInst.Segments

/-!
# A block's steps, cut at the sink call's atomic accesses

The model side of the sink call's segments (`SinkCodeSteps.segs`, `Sink.ClosureSegs`): a claim's steps are its
blocks', each `131` steps of the block's task (`mStepsL_blocks`), and a block's `131` steps are cut where the
machine's call makes an atomic access (`blockSegs`, `blockSegs_flatten`):

- the claim, the start, the first climb and the first arrival, ending with `complete`'s first `lock xadd`
  (`cstep_claim`, `cstep_start`, `cstep_node`, `cstep_arrive`). `absorb`'s `xchgb` on the block's flag ends no
  segment: no other claim reads or writes that flag, so the swap is an access of the segment's own;
- `63` rounds, each a climb and an arrival, ending with the next `lock xadd` (`round_absorbStep`);
- the last climb, ending at the call's return.

For `SinkCodeSteps` (`mSplit`, `mFlat`, `mBl0`): block `i` of a claim is task `first0 + i`'s `131` steps
(`mBsteps`), cut by `blockSegs` (`mSegs`); at its start the claim holds no task from `first0 + i` on (`mBl`).

`64` arrivals at most: a task climbs at most `64` levels (`fuel_le_of_rep`). A call that returns early runs its
remaining segments as nothing (`runSteps_done`).
-/

namespace ProverAsm.Commit.X64.Keep

open ProverAsm.Runtime ProverAsm.Runtime.MerkleInst ProverAsm.Contract.Commit.Merkle

@[expose] public section

/-- **A block's segments**: its `131` steps `f`, cut after the claim, start, first climb and first arrival,
after each of `63` rounds of a climb and an arrival, and the last climb. -/
def blockSegs {α : Type} (f : α → α) : List (List (α → α)) :=
  [f, f, f, f] :: (List.replicate 63 [f, f] ++ [[f]])

/-- The segments, run one after the other, are the block's `131` steps. -/
theorem blockSegs_flatten {α : Type} (f : α → α) : (blockSegs f).flatten = List.replicate 131 f := by
  have h : ∀ n, (List.replicate n [f, f] ++ [[f]]).flatten = List.replicate (2 * n + 1) f := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ, List.cons_append, List.flatten_cons, ih,
        show 2 * (n + 1) + 1 = (2 * n + 1) + 1 + 1 by omega, List.replicate_succ, List.replicate_succ]
      rfl
  simp only [blockSegs, List.flatten_cons, h]
  rfl

/-- `65` segments. -/
theorem blockSegs_length {α : Type} (f : α → α) : (blockSegs f).length = 65 := by
  simp [blockSegs]

/-- **A claim's steps are its blocks'**, block `i`'s the `131` steps of task `first + i` (`SinkCodeSteps.split`). -/
theorem mStepsL_blocks {D L : Type} (cstep : Claim → Nat → D × L → D × L) (first : Nat) (c : Claim) :
    Ctx.mStepsL cstep first c =
      (List.range' c.start (c.stop - c.start)).flatMap fun i ↦ List.replicate 131 (cstep c (first + i)) := by
  simp only [Ctx.mStepsL, claimLabels, claimTasks, List.map_flatMap, List.map_replicate]

/-- **A one-block claim's steps are its block's `131`** (`Sink.ClosureMatchesSteps`' claim). -/
theorem mStepsL_blockClaim {D L : Type} (cstep : Claim → Nat → D × L → D × L) (β : Nat) :
    Ctx.mStepsL cstep 0 (blockClaim β) = List.replicate 131 (cstep (blockClaim β) β) := by
  rw [mStepsL_blocks]
  simp [blockClaim]


/-! ## The Merkle sink's cut, for `SinkCodeSteps` -/

section
variable {D : Type} (cstep : Claim → Nat → D × MerkleInst.MLoc → D × MerkleInst.MLoc) (first0 : Nat)

/-- Block `i`'s steps of claim `c`: the `131` steps of task `first0 + i`. -/
def mBsteps (c : Claim) (i : Nat) : List (D × MerkleInst.MLoc → D × MerkleInst.MLoc) :=
  List.replicate 131 (cstep c (first0 + i))

/-- Block `i`'s segments of claim `c` (`blockSegs`). -/
def mSegs (c : Claim) (i : Nat) : List (List (D × MerkleInst.MLoc → D × MerkleInst.MLoc)) :=
  blockSegs (cstep c (first0 + i))

/-- The claim's state at the start of block `i`: no task from `first0 + i` on held. -/
def mBl (_ : Claim) (i : Nat) (l : MerkleInst.MLoc) : Prop := ∀ t, first0 + i ≤ t → l t = none

/-- `SinkCodeSteps.split`. -/
theorem mSplit (c : Claim) :
    Ctx.mStepsL cstep first0 c = (List.range' c.start (c.stop - c.start)).flatMap (mBsteps cstep first0 c) :=
  mStepsL_blocks cstep first0 c

/-- `SinkCodeSteps.flat`. -/
theorem mFlat (c : Claim) (i : Nat) : (mSegs cstep first0 c i).flatten = mBsteps cstep first0 c i :=
  blockSegs_flatten _

/-- `SinkCodeSteps.bl0`. -/
theorem mBl0 (c : Claim) : mBl first0 c c.start (MerkleInst.l0 c) := fun _ _ ↦ rfl

end

end

end ProverAsm.Commit.X64.Keep
