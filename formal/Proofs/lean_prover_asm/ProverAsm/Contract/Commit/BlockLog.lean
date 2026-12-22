module

public import Bridge.ProverAsm.Statement.Commit.X64
public import ProverAsm.Model.Ntt.Drivers.Encode
public import ProverAsm.Model.Merkle.Complete.Plan

/-!
# The blocks `transform` hands the sink satisfy `BlockLog`

`TransformArgs.BlockLog` (`Statement/Commit/X64.lean`) bounds the block size `k` (a log) that `transform` may
choose: `k ≤ N`, whole blocks of the window, and `8 ≤ k` on a domain of `2^12` rows or more from `start < N`
with `numNtts ≤ 64`. Here it is proved of the size the NTT drivers' model chooses (`transform_eq`'s `k`: the
plan's `log_task` when it fuses rows, else its `log_handover_rows`), for every thread count:

* `k ≤ N`: `log_task ≤ log_d` (`Plan.logTask_le`), and `log_handover_rows ≤ log_d` by its definition;
* whole blocks of the window: a window is the whole domain (`2^N` rows), or, for an encode that keeps nothing
  and rebuilds from the lanes (`encodeLaneMajor`'s halves), half of it, and then the plan fuses rows
  (`Plan.fusesRows_of_readsLanes`) with `log_task ≤ N - 1` (`Plan.logTask_le_of_rebuilds`);
* `8 ≤ k`: the Merkle model's `plan_blocks`, on the drivers' plan, which is the same plan
  (`logTask_eq_merkle`, `fusesRows_iff_merkle`).

The window's hypothesis `hwin` is what the callers' windows are (`laneMajorPass`, `encodeInterleavedWith`),
with `start ≥ 1` and `start ≤ N` (`TransformPre`), whatever `N`, `numNtts > 0` and the thread count.
-/

@[expose] public section

namespace ProverAsm.Contract.Commit.BlockLog

open ProverAsm.Statement.Commit.X64 ProverAsm.Model.Ntt

/-- The block size `transform_eq` gives the sink: `Plan::log_task` when the plan fuses rows, else
`log_handover_rows`. -/
def chosen (threads N numNtts start : Nat) : Nat :=
  let p := Plan.new threads N numNtts start
  if p.fusesRows then p.logTask threads else p.logHandoverRows threads

/-- The drivers' `log_task` is the Merkle model's. -/
theorem logTask_eq_merkle (threads N numNtts start : Nat) :
    (Plan.new threads N numNtts start).logTask threads =
      ProverAsm.Model.Merkle.Plan.logTask threads N numNtts start := rfl

/-- The drivers' `fuses_rows` is the Merkle model's. -/
theorem fusesRows_iff_merkle (threads N numNtts start : Nat) :
    (Plan.new threads N numNtts start).fusesRows = true ↔
      ProverAsm.Model.Merkle.Plan.FusesRows threads N numNtts start := by
  simp only [Plan.fusesRows, Bool.and_eq_true, decide_eq_true_eq]
  exact Iff.rfl

/-- **The sink's block size satisfies `BlockLog`**, for every thread count, on the callers' windows: the whole
domain, or its half when the plan rebuilds from the lanes. -/
theorem blockLog_chosen (threads : Nat) (a : TransformArgs) (hn : 0 < a.numNtts) (hs : 1 ≤ a.start)
    (hsN : a.start ≤ a.N)
    (hwin : a.windowRows = 2 ^ a.N ∨
      (a.windowRows = 2 ^ (a.N - 1) ∧ (Plan.new threads a.N a.numNtts a.start).rebuildsFromLanes = true)) :
    a.BlockLog (chosen threads a.N a.numNtts a.start) := by
  have hds := Plan.deepStart_le threads a.N a.numNtts a.start hsN
  have hlt := Plan.logTask_le threads (Plan.new threads a.N a.numNtts a.start) hds
  refine ⟨?_, ?_, fun hd hss hn' ↦ ?_⟩
  · unfold chosen
    dsimp only
    split
    · exact hlt
    · simp only [Plan.logHandoverRows, Plan.new]; omega
  · unfold chosen
    dsimp only
    rcases hwin with h | ⟨h, hr⟩
    · rw [h]
      refine Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 ?_)
      split
      · exact hlt
      · simp only [Plan.logHandoverRows, Plan.new]; omega
    · have hf := Plan.fusesRows_of_readsLanes threads a.N a.numNtts a.start
        (by simp only [Plan.rebuildsFromLanes, Bool.and_eq_true] at hr; exact hr.1)
      simp only [hf, ↓reduceIte]
      rw [h]
      have := Plan.logTask_le_of_rebuilds threads (a.N - a.start) a.start a.numNtts
        (by rwa [Nat.sub_add_cancel hsN])
      rw [Nat.sub_add_cancel hsN] at this
      exact Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 this)
  · obtain ⟨hf, h8, -⟩ := ProverAsm.Model.Merkle.Plan.plan_blocks threads a.N a.numNtts a.start hd hs hss hn
      hn'
    unfold chosen
    dsimp only
    simp only [(fusesRows_iff_merkle _ _ _ _).2 hf, ↓reduceIte]
    exact h8

end ProverAsm.Contract.Commit.BlockLog

end
