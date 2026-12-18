module

public import LeanVM.Pcs.Complete.ZkExperiment
import Common.QueryCost

/-!
# After the choice: the statement's event, a refusal, or a failed grind

`zk_inner_le`: from any edges of the lazy permutation, after the adversary's choice on an admitted
layout, the event of `LeanPcs.ZkCompleteness` (the point hides the data, and yet no opening is
accepted with the data's value) has at most the probability of a refusal (`zkInnerR`) plus that
of the honest side saying false on the ticket (`zkInnerC`). The three computations share their
first parts; on every path the runs are the runs in `Id` at a function that agrees with the
final edges (`lazy_evalK`).
-/

-- WORK IN PROGRESS: remove this option with the last `sorry` of the file.
set_option warningAsError false

@[expose] public section

namespace LeanPcs.Complete

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.RpmVcv
open LeanPcs.Prover (Committed)
open LeanPcs.Natural
open OracleComp OracleSpec
open scoped ENNReal

/-- **After the choice, the statement's event is a refusal or a false of the honest side**, on an
admitted layout, from edges and a budget below `2^254`. -/
theorem zk_inner_le {Q : ℕ} (choice : ZkCompletenessChoice)
    (hV : ZkValid choice.n choice.logInvRate) (rest : ℕ)
    (hnext : ∀ commitment, (choice.choosePoint commitment).QueryCostAtMost
      Rpm.permutationCallCost rest)
    (E1 : Common.PermutationEdges KeccakState) (hE1 : E1.length + rest ≤ Q) (hQ : Q < 2 ^ 254) :
    Pr{let x ← (simulateQ Common.lazyRandomPermutationOracles (zkInnerS choice)).run' E1}[
        x.1 = true ∧ ¬ (x.2.1 = true ∧ x.2.2 = true)] ≤
      Pr{let y ← (simulateQ Common.lazyRandomPermutationOracles (zkInnerR choice)).run' E1}[
        y.1 = true ∧ y.2 = true] +
      Pr{let z ← (simulateQ Common.lazyRandomPermutationOracles (zkInnerC choice)).run' E1}[
        z.1.Valid ∧ z.2 = false] := by
  sorry

end LeanPcs.Complete

end
