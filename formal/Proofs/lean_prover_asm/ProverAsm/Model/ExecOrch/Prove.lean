module

public import ProverAsm.Model.Execute.ErrSim
public import ProverAsm.Model.Orch.End

/-!
# The executor's types and `cpu::prove` past `execute_with`

The orchestration's model (`ProverAsm.Model.Orch.prove`) takes the executor abstractly: its
`Callees.executeWith` returns an `Orch.Execution` and the lanes the `KECCAK` steps read. This
module gives the executor model's types and the boundary to it; `ExecOrch/Segments.lean` joins it
to the run with segments (`SegExecutesAs`) and the statement's `Exec.execute`.

* `ExecTypes`: the orchestration's types with the executor's memory (`Execute.Memory`), its error
  (`Execute.ExecError`) and its witness streams (`cpu::prove`'s `&[(String, Vec<Vec<F192>>)]`).
* `toOrch`: the executor model's result as the orchestration's `Execution`, field for field
  (`execute.rs:44`): the memory, the cycles, the cells used, the unconstrained reads; the trace,
  which the executor model does not build, is given.
* `ExecutesAs`: the callee `execute_with` returns the executor model's run `r`, and the lanes that
  run's `KECCAK` steps read.
* `Carries`: an execution carries the statement's.
* `prove_eq_of`: `cpu::prove` at a valid rate, past `execute_with`.
-/

namespace ProverAsm.Model.ExecOrch

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover
open LeanVM.Protocol.Verifier LeanVM.Protocol.Compile ProverAsm.Model.Orch

@[expose] public section

/-! ## The types -/

/-- The orchestration's types with the executor model's memory, error and witness streams; the
program, the trace, a bus block and the Keccak witness stay abstract. -/
abbrev ExecTypes (Program Trace Block KeccakWitness : Type) : Types where
  Program := Program
  Hints := List (String × List (List E))
  ExecError := Execute.ExecError
  Memory := Execute.Memory
  Trace := Trace
  Block := Block
  KeccakWitness := KeccakWitness

variable {Program Trace Block KeccakWitness : Type}

/-- The executor model's run as the orchestration's `Execution`, with the trace `tr`. -/
def toOrch (x : Execute.Execution) (tr : Trace) : Orch.Execution (ExecTypes Program Trace Block KeccakWitness) :=
  ⟨x.mem, x.cycles, x.memUsed, x.unconstrainedReads.toList, tr⟩

/-- The lanes the run's `KECCAK` steps read, as `keccak::Blocks`. -/
def blocksOf (x : Execute.Execution) : Blocks := ⟨x.keccakSteps.toList⟩

/-- **The callee `execute_with` returns the executor model's run** `r`: its error, or its
execution with some trace and the lanes its `KECCAK` steps read. -/
def ExecutesAs (C : Callees (ExecTypes Program Trace Block KeccakWitness)) (program : Program) (hints : List (String × List (List E)))
    (input : E × E) (r : Except Execute.ExecError Execute.Execution) : Prop :=
  match r with
  | .ok x => ∃ tr, C.executeWith program hints input = (.ok (toOrch x tr), blocksOf x)
  | .error e => (C.executeWith program hints input).1 = .error e

/-- The orchestration's execution carries the statement's execution `e`: no unconstrained read,
the same step count, a memory of `2^logMemorySize` cells holding `e`'s words. -/
def Carries {prog : LeanIsaProgram} (x : Orch.Execution (ExecTypes Program Trace Block KeccakWitness)) (e : LeanVM.Semantics.Execution prog) :
    Prop :=
  x.unconstrainedReads = [] ∧ x.cycles = e.stepCount ∧ x.mem.len = 2 ^ e.logMemorySize ∧
    ∀ i : Fin (2 ^ e.logMemorySize), x.mem.word i = e.memory i

/-! ## `cpu::prove` -/

variable (C : Callees (ExecTypes Program Trace Block KeccakWitness))

/-- `cpu::prove` at a rate in `1..=4`, past the callee `execute_with`. -/
theorem prove_eq_of {program : Program} {witness : List (String × List (List E))} {input : E × E}
    {ρ : Nat} (hρ : 1 ≤ ρ ∧ ρ ≤ 4) {p}
    (hex : C.executeWith program witness input = p) :
    Orch.prove C program witness input ρ = match p.1 with
      | .error e => .error (.execution e)
      | .ok exec => Orch.proveExecution C program exec p.2 input ρ := by
  simp only [Orch.prove, hρ, and_self, not_true_eq_false, ↓reduceIte, hex]
  obtain ⟨r, b⟩ := p
  cases r <;> rfl

end

end ProverAsm.Model.ExecOrch
