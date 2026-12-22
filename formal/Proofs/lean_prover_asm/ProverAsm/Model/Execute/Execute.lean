module

public import ProverAsm.Model.Execute.Arms
public import ProverAsm.Model.Execute.PlanRel
public import ProverAsm.Model.Execute.GPow

/-!
# The serial executor computes `Exec.execute`

`executeOnce_compiled`: from a compiled program (`Compiled`, good and encoding `prog`) and a witness
of distinct stream names, the model of `execute_once` with `segments = false` on the plan
`Plan::new` builds (`planNew`) computes `LeanVM.Prover.Exec.execute`, with no hypothesis on the
model: the instruction arms are `arms`, `g`'s order is `gInj`, and the g-power table is the model
of `GPow` (`ProverAsm.Model.Execute.GPow`).
-/

namespace ProverAsm.Model.Execute

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover

@[expose] public section

/-- **`execute_once` computes `Exec.execute`.** When `Exec.execute` halts, the model's
`execute_once` halts with no unwritten read, the same step count and the same memory image; when it
fails, the model fails or records an unwritten read. -/
theorem executeOnce_compiled {cp : Compiled}
    (hcp : cp.Good) {prog : LeanIsaProgram} (henc : cp.Encodes prog) (hlog : prog.logSize < 30)
    {pi : PublicInput} {witness : List (String × List (List E))} (hw : (witness.map (·.1)).Nodup) :
    Outcome (fun x e ↦ x.unconstrainedReads = #[] ∧ x.cycles = e.stepCount ∧
        x.mem.len = 2 ^ e.logMemorySize ∧ ∀ i : Fin (2 ^ e.logMemorySize), x.mem.word i = e.memory i)
      (fun x ↦ x.unconstrainedReads ≠ #[])
      (executeOnce Hints.GPow (planNew cp witness).1 witness (pi.word0, pi.word1))
      (Exec.execute prog pi (cp.advice witness)) :=
  executeOnce_planNew_eq (arms Hints.GPow) hcp henc hlog hw

end

end ProverAsm.Model.Execute
