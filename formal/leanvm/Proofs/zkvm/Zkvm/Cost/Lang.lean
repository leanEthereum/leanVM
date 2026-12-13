module

public import Cost.Lang
public import Cost.Lang.Query
public import Security.Snark
public import Security.LeanVm
public import Theory.Zkvm.CompletenessChoice

/-!
# The machine encodings of the extractor's data

The language's encodings (`Cost/Lang.lean`) of the proof system's types: the public input,
leanISA programs, openings and executions (the transcript's permutation queries in
`Cost/Lang/Query.lean`; the extractor's input is the statement's,
`CostMachine.encodeLeanVmKnowledgeExtractorInput`).
-/

namespace LeanVM.Ram.Lang

open Cost.Ram.Lang

@[expose] public section

open LeanVM.Parameters LeanVM.Semantics Common Common.Parameters LeanVM.Protocol.Compile Iop Snark
  Common.Transcript

instance : MachineEncoding PublicInput := ⟨fun p ↦ .constructor 0 [encodeFiniteFunction p.lanes]⟩

instance : MachineEncoding DerefMode where
  encodeValue | .cell => .constructor 0 [] | .pc => .constructor 1 [] | .fp => .constructor 2 []

instance : MachineEncoding KeccakFlagBits := ⟨fun f ↦ .constructor 0 [encodeValue f.odd,
  encodeValue f.outOdd, encodeValue f.outTwo, encodeValue f.outAll, encodeValue f.val,
  encodeValue f.place]⟩

/-- A `KECCAK`'s flags: their bits (the proof of validity dropped). -/
instance : MachineEncoding KeccakFlags := ⟨fun f ↦ .constructor 0 [encodeValue f.toKeccakFlagBits]⟩

instance : MachineEncoding LeanIsaInstruction where
  encodeValue
    | .xor a b c => .constructor 0 [encodeValue a, encodeValue b, encodeValue c]
    | .mulNative a b c => .constructor 1 [encodeValue a, encodeValue b, encodeValue c]
    | .setConstant o k => .constructor 2 [encodeValue o, encodeValue k]
    | .deref a b c m => .constructor 3 [encodeValue a, encodeValue b, encodeValue c, encodeValue m]
    | .jump c d f => .constructor 4 [encodeValue c, encodeValue d, encodeValue f]
    | .keccak om t b c o x f =>
      .constructor 5 [encodeValue om, encodeValue t, encodeValue b, encodeValue c, encodeValue o,
        encodeValue x, encodeValue f]

instance : MachineEncoding Semantics.LeanIsaProgram :=
  ⟨fun p ↦ .constructor 0 [encodeValue p.logSize, encodeFiniteFunction p.instructions]⟩

instance : MachineEncoding Opening := ⟨fun o ↦ .constructor 0 [encodeValue o.leafIndex,
    encodeValue o.leaf, encodeValue o.path]⟩

instance {program : Semantics.LeanIsaProgram} : MachineEncoding (Execution program) :=
  ⟨fun execution ↦ .constructor 0 [encodeValue execution.logMemorySize,
    encodeFiniteFunction execution.memory, encodeValue execution.stepCount]⟩

end

end LeanVM.Ram.Lang
