module

public import LeanVM.Pcs.Complete.Run
public import LeanVM.Pcs.Complete.Levels
public import LeanVM.Protocol.Rpm.Cost
public import LeanVM.Protocol.Rpm.Duplex
public import LeanVM.Protocol.Compile.Cost

/-!
# The calls of leanPCS's honest prover

Worst-case counts of the permutation calls, over the two calls of leanVM's random-oracle model
(`KeccakCalls`), the permutation call `callKeccakF1600` standing for `π`:

* `costLE_verifyWhir`: the cost of the verifier's program on a valid shape, in leanVM's calculus
  (`VerifierProgram.Costs`);
* `grindRun`, the prover's run with the roots given: few calls, all short, in the duplex
  discipline;
* the commitment, the opening with its hints, the verifier and the commitment of the
  zero-knowledge layout over the permutation call: at most so many calls of the permutation
  (`hashBlocks` counts one for each).
-/

-- WORK IN PROGRESS: remove this option with the last `sorry` of the file.
set_option warningAsError false

@[expose] public section

namespace LeanPcs.Complete

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.RpmVcv
open LeanVM.Prover (Script)
open OracleComp OracleSpec

/-! ## The verifier's program -/

/-- **The cost of `verifyWhir` on a valid shape**: at most `2^20` quarters of a query, its
commitments of height at most `36`. -/
theorem costLE_verifyWhir {shape : Shape} (hs : shape.Valid) {levels : List Level}
    (hl : ladder shape.n shape.logInvRate = some levels) (point : List E) (value : E)
    (ood : List E) (oodValue : E) :
    (verifyWhir levels shape.n point value ood oodValue).CostLE 36 (2 ^ 20) := by
  sorry

/-! ## The run with the roots given -/

/-- **`grindRun` makes at most `n (2 fuel + 2)` calls** on a program of cost `n`. -/
theorem isTotalQueryBound_grindRun (fuel : ℕ) {α β : Type} {height n : ℕ} {P : VerifierProgram α}
    (hP : P.CostLE height n) (S : Option (Script β)) (sp : Sponge) (cs : List (ℕ × Word))
    (roots : List Digest320) :
    IsTotalQueryBound (grindRun callKeccakF1600 fuel P S sp cs roots) (n * (2 * fuel + 2)) := by
  sorry

/-- **Every call of `grindRun` is short**: it calls the permutation alone. -/
theorem allQ_grindRun (fuel : ℕ) {α β : Type} (P : VerifierProgram α) (S : Option (Script β))
    (sp : Sponge) (cs : List (ℕ × Word)) (roots : List Digest320) :
    AllQueriesSatisfy (grindRun callKeccakF1600 fuel P S sp cs roots) Short := by
  sorry

/-- **`grindRun` follows the duplex discipline** from a sponge whose state is an answer. -/
theorem duplexP_grindRun (fuel : ℕ) {α β : Type} (P : VerifierProgram α) (S : Option (Script β))
    (sp : Sponge) (cs : List (ℕ × Word)) (roots : List Digest320) {h : List KeccakState}
    (hsp : sp.state ∈ h) :
    DuplexP (grindRun callKeccakF1600 fuel P S sp cs roots) h fun _ _ ↦ True := by
  sorry

/-! ## The commitment, the opening and the verifier over the permutation call -/

/-- **The commitment makes at most `2^40` permutation calls.** -/
theorem qc_commit (shape : Shape) (words : Vector K (2 ^ shape.n)) :
    Common.QueryCostAtMost
      (Prover.commit (M := OracleComp KeccakCalls) callKeccakF1600 shape words) hashBlocks
      (2 ^ 40) := by
  sorry

/-- **The opening with its hints makes at most `2^60` permutation calls**, for a fuel of at most
`2^25`. -/
theorem qc_proveLog {shape : Shape} (committed : Prover.Committed shape)
    (point : Vector E shape.n) {fuel : ℕ} (hfuel : fuel ≤ 2 ^ 25) :
    Common.QueryCostAtMost
      (proveLog (M := OracleComp KeccakCalls) callKeccakF1600 committed point fuel) hashBlocks
      (2 ^ 60) := by
  sorry

/-- **The verifier makes at most `2^60` permutation calls.** -/
theorem qc_verifyFoldsWith (shape : Shape) (commitment : Commitment) (claim : PcsClaim shape.n)
    (proof : Proof) :
    Common.QueryCostAtMost
      (verifyFoldsWith (M := OracleComp KeccakCalls) callKeccakF1600 shape commitment claim proof)
      hashBlocks (2 ^ 60) := by
  sorry

/-- **The commitment in the zero-knowledge layout makes at most `2^41` permutation calls for each
table of masks.** -/
theorem qc_zkCommit {n : ℕ} (logInvRate : ℕ) (data : Vector K (2 ^ n))
    (masks : List (Vector K (2 ^ (n + 2)))) :
    Common.QueryCostAtMost
      (Prover.Zk.commit (M := OracleComp KeccakCalls) callKeccakF1600 logInvRate data masks)
      hashBlocks (masks.length * 2 ^ 41) := by
  sorry

end LeanPcs.Complete

end
