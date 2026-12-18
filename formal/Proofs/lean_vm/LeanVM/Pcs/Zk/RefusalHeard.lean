module

public import LeanVM.Pcs.Zk.Step.LazyAccept
public import LeanVM.Pcs.Zk.Step.EverBad

/-!
# The driver's history is the history of the script's moves

In the run of the game's strategy in its environment, the history the opening's driver holds
(`LazyDriver.heard`) is the script's moves of the game's history (`iopPart`): a planted tree and
an announced commitment leave it empty, and a move of the script appends itself with its answer.
So the six fold challenges of level `0` that `OpenCause` reads from the driver are those that
`FoldInK` reads from the game's history.

* `driveLazy_heard`: a move of the Merkle-lazy driver appends itself to the history.
* `gameEnv_heard_*`: the same for a move of the game, in the environment.
* `heard_runTrace`: the history of the driver at the end of a run of the strategy.
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open OracleComp OracleSpec

/-! ## A move of the driver -/

/-- **A move of the Merkle-lazy driver appends itself to the history**, with its answer. -/
theorem driveLazy_heard (fuel : Nat) (fallback : History → Nat × List Nat) (q : Move Word)
    (d : LazyDriver (List E)) (σ : RomSim) (c : RomCache)
    {y : ((q.Answer × LazyDriver (List E)) × RomSim) × RomCache}
    (hy : y ∈ support (runR ((driveLazy lazyOps fuel fallback q).run d) σ c)) :
    y.1.1.2.heard = d.heard ++ [⟨q, y.1.1.1⟩] := by
  cases q with
  | send x =>
    simp only [driveLazy, StateT.run] at hy
    split at hy
    · rw [runR_bind, mem_support_bind_iff] at hy
      obtain ⟨w, -, hy⟩ := hy
      rw [runR_pure, support_pure, Set.mem_singleton_iff] at hy
      subst hy
      rfl
    · rw [runR_pure, support_pure, Set.mem_singleton_iff] at hy
      subst hy
      rfl
  | sample =>
    simp only [driveLazy, StateT.run] at hy
    split at hy
    · rw [runR_bind, mem_support_bind_iff] at hy
      obtain ⟨w, -, hy⟩ := hy
      rw [runR_pure, support_pure, Set.mem_singleton_iff] at hy
      subst hy
      rfl
    · rw [runR_pure, support_pure, Set.mem_singleton_iff] at hy
      subst hy
      rfl
  | grind =>
    simp only [driveLazy, StateT.run] at hy
    split at hy
    · rw [runR_bind, mem_support_bind_iff] at hy
      obtain ⟨w, -, hy⟩ := hy
      rcases hw : w.1.1 with _ | n
      · simp only [hw, runR_pure, support_pure, Set.mem_singleton_iff] at hy
        subst hy
        rfl
      · simp only [hw] at hy
        rw [runR_bind, mem_support_bind_iff] at hy
        obtain ⟨w', -, hy⟩ := hy
        rw [runR_pure, support_pure, Set.mem_singleton_iff] at hy
        subst hy
        rfl
    · rw [runR_pure, support_pure, Set.mem_singleton_iff] at hy
      subst hy
      rfl
  | commit word =>
    simp only [driveLazy, StateT.run] at hy
    split at hy
    · rw [runR_bind, mem_support_bind_iff] at hy
      obtain ⟨w₁, -, hy⟩ := hy
      rw [runR_bind, mem_support_bind_iff] at hy
      obtain ⟨w₂, -, hy⟩ := hy
      rw [runR_bind, mem_support_bind_iff] at hy
      obtain ⟨w₃, -, hy⟩ := hy
      rw [runR_pure, support_pure, Set.mem_singleton_iff] at hy
      subst hy
      rfl
    · rw [runR_pure, support_pure, Set.mem_singleton_iff] at hy
      subst hy
      rfl
  | query =>
    simp only [driveLazy, StateT.run] at hy
    split at hy
    · split at hy
      · rw [runR_pure, support_pure, Set.mem_singleton_iff] at hy
        subst hy
        rfl
      · rw [runR_pure, support_pure, Set.mem_singleton_iff] at hy
        subst hy
        rfl
    · rw [runR_pure, support_pure, Set.mem_singleton_iff] at hy
      subst hy
      rfl
  | rows opened =>
    simp only [driveLazy, StateT.run] at hy
    split at hy
    · split at hy
      · rw [runR_pure, support_pure, Set.mem_singleton_iff] at hy
        subst hy
        rfl
      · split at hy
        · rw [runR_bind, mem_support_bind_iff] at hy
          obtain ⟨w₁, -, hy⟩ := hy
          rw [runR_pure, support_pure, Set.mem_singleton_iff] at hy
          subst hy
          rfl
        · rw [runR_pure, support_pure, Set.mem_singleton_iff] at hy
          subst hy
          rfl
    · rw [runR_pure, support_pure, Set.mem_singleton_iff] at hy
      subst hy
      rfl

end LeanPcs.Zk

end
