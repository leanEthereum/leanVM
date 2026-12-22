module

public import ProverAsm.Model.Execute.LoopKeccaks
public import ProverAsm.Model.End.WitnessFits

/-!
# The replay's facts, as `lean_vm` proves them

The end theorems' hypotheses on the specification's replay of the execution `Exec.execute`
returns, which `Proofs/prover_end` discharges from `lean_vm`: `ReplayKeccaks` (its `KECCAK` steps
are the statement's loop's) and `ReplayFacts` (its boundary, steps and rows). They read the
specification alone: a module importing them and `lean_vm` must load neither Kraken, whose
root-level `Operation` clashes with Clean's, nor the executor's model, whose lemmas on `Exec.Mem`
clash with `lean_vm`'s.
-/

namespace ProverAsm.Model.End

open LeanVM LeanVM.Semantics LeanVM.Prover LeanVM.Extraction

@[expose] public section

/-- **The replay's `KECCAK` steps are the statement's loop's** (`lean_vm`'s
`LeanVM.Prover.opCount_keccak_eq_execKeccaks`, on a copy of `execKeccaks`; discharged by
`ProverEnd.replayKeccaks_of_execute`): on the execution `t` that `Exec.execute prog input adv`
gives, the specification's replay of `t` has `execKeccaks prog input adv` `KECCAK` steps. -/
def ReplayKeccaks (prog : LeanIsaProgram) (input : PublicInput) (adv : Exec.Advice)
    (t : LeanVM.Semantics.Execution prog) : Prop :=
  ∀ steps, runSteps (powIndex t.logMemorySize) (powIndex prog.logSize) prog t = some steps →
    opCount steps .keccak = Execute.execKeccaks prog input adv

/-- **The replay of an execution `Exec.execute` returns** (`lean_vm`'s; discharged by
`ProverEnd.replayFactsOf`): the public boundary (`execute_sound`'s `HoldsPublicInput`), the replay's steps ending in the final state
(`execute_sound` and `runSteps_eq`), at most `2^30` of them (`t.stepCount ≤ maxSteps`), and each
table's rows its opcode's count (`opCount_traceSteps` and the rows' lemmas of
`Proofs/lean_vm/LeanVM/Prover/Witness.lean`). -/
structure ReplayFacts (prog : LeanIsaProgram) (input : PublicInput) (t : Execution prog) where
  steps : Array Step
  boundary : boundaryOK input t = true
  replay : runSteps (powIndex t.logMemorySize) (powIndex prog.logSize) prog t = some steps
  size : steps.size ≤ 2 ^ 30
  rows : (rowsOf (powIndex t.logMemorySize) t.memory prog.logSize steps).tabs.toList.map
    (·.size) = countsOf steps

end

end ProverAsm.Model.End
