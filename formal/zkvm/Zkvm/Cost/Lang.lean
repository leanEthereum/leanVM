module

public import LeanVM.Ram.Lang
public import Statement.CostMachine

/-!
# The compiler's language: leanVM's values

The machine encodings (`MachineEncoding`, `Lang.lean`) of the ISA's values, of an execution and of the
extractor's input, and of a child's bytecode claim.
-/

namespace LeanVM.Ram.Lang

open LeanVM.Parameters LeanVM.Semantics Common LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

instance : MachineEncoding PublicInput := ⟨fun p ↦ .constructor 0 [encodeFiniteFunction p.lanes]⟩

instance : MachineEncoding DerefMode where
  encodeValue | .cell => .constructor 0 [] | .pc => .constructor 1 [] | .fp => .constructor 2 []

instance : MachineEncoding KeccakOutputCells where
  encodeValue | .one => .constructor 0 [] | .two => .constructor 1 [] | .all => .constructor 2 []

instance : MachineEncoding LeanIsaInstruction where
  encodeValue
    | .xor a b c => .constructor 0 [encodeValue a, encodeValue b, encodeValue c]
    | .mulNative a b c => .constructor 1 [encodeValue a, encodeValue b, encodeValue c]
    | .setConstant o k => .constructor 2 [encodeValue o, encodeValue k]
    | .deref a b c m => .constructor 3 [encodeValue a, encodeValue b, encodeValue c, encodeValue m]
    | .jump c d f => .constructor 4 [encodeValue c, encodeValue d, encodeValue f]
    | .keccak om t b c o i j n =>
      .constructor 5 [encodeFiniteFunction om, encodeValue t, encodeValue b, encodeValue c,
        encodeValue o, encodeValue i, encodeValue j, encodeValue n]

instance : MachineEncoding Semantics.LeanIsaProgram :=
  ⟨fun p ↦ .constructor 0 [encodeValue p.logSize, encodeFiniteFunction p.instructions]⟩

instance {program : Semantics.LeanIsaProgram} : MachineEncoding (Execution program) :=
  ⟨fun execution ↦ .constructor 0 [encodeValue execution.logMemorySize,
    encodeFiniteFunction execution.memory, encodeValue execution.stepCount]⟩

/-- **The extractor's input**: the program, the public input, the transcript's permutation
queries, the proof. -/
def encodeLeanVmKnowledgeExtractorInput (program : Semantics.LeanIsaProgram) (input : PublicInput)
    (transcript : OracleQueryLog) (proof : Proof) : MachineValue :=
  .constructor 0 [encodeValue program, encodeValue input,
    encodeValue (permutationQueries transcript), encodeValue proof]

instance : MachineEncoding BytecodeClaim :=
  ⟨fun c ↦ .constructor 0 [encodeValue c.bytecodePoint, encodeValue c.bytecodeValue]⟩

end

end LeanVM.Ram.Lang
