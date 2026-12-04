module

public import Isa.Statement.LeanIsa
public import Iop.Statement.Verifier.Program
public import Cost.Statement.Encoding

/-!
# leanISA's objects and proofs as the cost machine's data

The encodings, as lists of numbers (`Encode`, `Cost/Statement/Encoding.lean`), of leanISA's
instructions, programs, public inputs and executions, and of proofs: the inputs of the extractor
(`Zkvm/Statement/CostMachine.lean`) and of the guest decoder
(`Guest/Statement/LeanVmGuest.lean`).
-/

namespace LeanVM.CostMachine

open Cost.Machine

@[expose] public section

open LeanVM.Parameters LeanVM.Semantics Common.Transcript Iop

instance : Encode DerefMode := .via (·.ctorIdx)
instance : Encode KeccakOutputCells := .via (·.ctorIdx)

instance : Encode LeanIsaInstruction where
  encode
    | .xor a b c => 0 :: encode (a, b, c)
    | .mulNative a b c => 1 :: encode (a, b, c)
    | .setConstant o k => 2 :: encode (o, k)
    | .deref a b c m => 3 :: encode (a, b, c, m)
    | .jump c d f => 4 :: encode (c, d, f)
    | .keccak om t b c o i j n => 5 :: encode (om, t, b, c, o, i, j, n)

instance : Encode PublicInput := .via (·.lanes)
/-- A program: its log-size, then its instructions (their number depends on the log-size). -/
instance : Encode Semantics.LeanIsaProgram := ⟨fun p ↦ encode p.logSize ++ encode p.instructions⟩
instance : Encode Opening := .via fun o ↦ (o.leafIndex, o.leaf, o.path)
instance : Encode Proof := .via fun π ↦ (π.stream, π.openings)
/-- An execution: its memory's log-size `κ`, its `2^κ` words, its steps. -/
instance {program : Semantics.LeanIsaProgram} : Encode (Execution program) :=
  ⟨fun t ↦ encode t.logMemorySize ++ encode t.memory ++ encode t.stepCount⟩

end

end LeanVM.CostMachine
