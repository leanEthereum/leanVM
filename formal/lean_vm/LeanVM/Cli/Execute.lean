/-
  LeanVM.Cli.Execute

  The statement's executor (`Statement.Prover.Execute`) with the program's decoded instructions
  given, for the drivers that run one program on several cases. No proof imports it.
-/

module

public import Statement.Prover.Execute

/-!
# The executor, the program decoded once

`execute prog input advice` first tabulates the program (`Ctx.of`): every one of its `2^logSize`
instructions decoded, its offsets read back as discrete logarithms, then the advice's hints and
streams. The first part depends on the program alone. `executeWith (opsOf prog)` is `execute`
(`execute_eq`) with that part an argument, so that `leanvm-execute` and `guest-run`, which run the
guest's program on several cases, decode it once.
-/

@[expose] public section

namespace LeanVM.Cli

open LeanVM.Parameters LeanVM.Semantics LeanVM.Prover.Exec

/-- A word as `limb 2:limb 1:limb 0` in hex. -/
private def hexWord (v : E) : String :=
  let hex (i : Fin 3) := String.ofList (Nat.toDigits 16 (v.limb i).lane.toNat)
  s!"{hex 2}:{hex 1}:{hex 0}"

def describeFault : Fault → String
  | .conflict c had new => s!"write-once conflict at cell {c}: had {hexWord had}, new {hexWord new}"
  | .unwrittenRead c => s!"read of unwritten cell {c}"
  | .wildPointer _ => "wild pointer"
  | .notInK what _ => s!"{what} is not in K"
  | .notAGPower what _ => s!"{what} is not a g-power in range"
  | .backSolveThroughZero => "back-solve through zero"
  | .witness p => p
  | .outOfMemory => "out of memory"
  | .haltOutsideMain fp => s!"halt outside main (fp {fp})"
  | .stepLimit => "step limit"
  | .badInstruction => "instruction does not decode"
  | .keccakInput => "KECCAK: a cell holds bits its form pins otherwise"

/-- The program's instructions decoded: the part of `Ctx.of` that depends on the program alone. -/
def opsOf (prog : LeanIsaProgram) : Except (Nat × Fault) (List Op) :=
  (List.finRange (2 ^ prog.logSize)).mapM fun i ↦
    (decode (prog.instructions i)).elim (throw (i.val, .badInstruction)) pure

/-- `Ctx.of`, the program's decoded instructions given. -/
def ctxWith (ops : Except (Nat × Fault) (List Op)) (prog : LeanIsaProgram) (adv : Advice) :
    Except (Nat × Fault) Ctx := do
  let ops ← ops
  let hints := adv.hints.foldl (fun hs (pc, h) ↦ hs.setIfInBounds pc h)
    (Array.replicate (2 ^ prog.logSize) [])
  pure ⟨ops.toArray, hints, Std.HashMap.ofList (adv.streams.map fun (n, es) ↦ (n, es.toArray))⟩

theorem ctxOf_eq (prog : LeanIsaProgram) (adv : Advice) :
    Ctx.of prog adv = ctxWith (opsOf prog) prog adv := by
  simp only [Ctx.of, ctxWith, opsOf]

/-- `execute`, the program's decoded instructions given. -/
def executeWith (ops : Except (Nat × Fault) (List Op)) (prog : LeanIsaProgram)
    (input : PublicInput) (adv : Advice) : Except (Nat × Fault) (Execution prog) := do
  let C ← ctxWith ops prog adv
  if maxCells ≤ adv.mainFrame then throw (0, .outOfMemory)
  let mem : Mem := ⟨#[], #[], #[], #[], max adv.mainFrame 2⟩
  let mem ← ((mem.put 0 input.word0).bind (·.put 1 input.word1)).mapError (0, ·)
  let s ← loop C maxSteps ⟨mem, Dlog.empty.grow (max (C.ops.size + 2) adv.mainFrame), 0, 0,
    adv.mainFrame, ∅, 0⟩
  let ⟨κ, img⟩ := s.mem.image
  pure ⟨κ, img, s.steps⟩

theorem execute_eq (prog : LeanIsaProgram) (input : PublicInput) (adv : Advice) :
    LeanVM.Prover.Exec.execute prog input adv = executeWith (opsOf prog) prog input adv := by
  simp only [LeanVM.Prover.Exec.execute, executeWith, ctxOf_eq]

end LeanVM.Cli
