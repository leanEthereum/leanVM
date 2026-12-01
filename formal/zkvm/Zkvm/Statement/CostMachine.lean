module

public import Zkvm.Statement.LeanVm
public import Cost.Statement.Encoding

/-!
# The extractor a program computes

The cost machine and its prices are `Cost/Statement/Machine.lean`'s, the generic encodings
`Cost/Statement/Encoding.lean`'s. Here, the encodings of the extractor's data (the transcript's
permutation queries, the public input, leanISA programs, proofs, executions), the extractor's
input and the decoding of its output, its budget and its size bound.

**The extractor a program computes** (`LeanVM.extractorComputedBy P`, at the end): `P` run on the
encoded statement, transcript and proof within its size bound and budget, its output parsed as an
execution (`decodeExecution`). The guest decoder is a program of the same machine
(`Guest/Statement/LeanVmGuest.lean`).
-/

namespace LeanVM.CostMachine

@[expose] public section

open LeanVM.Parameters LeanVM.Semantics Common LeanVM.Protocol.Compile Iop Snark

variable {α : Type} [Encode α]

instance : Encode DerefMode := .via (·.ctorIdx)
instance : Encode KeccakOutputCells := .via (·.ctorIdx)
instance {S : Type} [Encode S] : Encode (PermutationQuery S) :=
  .via fun | .forward x => (0, x) | .inverse y => (1, y)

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

/-- **The extractor's input**: the program, the public input, the transcript's permutation
queries, the proof. -/
def encodeLeanVmKnowledgeExtractorInput (program : Semantics.LeanIsaProgram) (input : PublicInput)
    (transcript : OracleQueryLog) (proof : Proof) : List ℕ :=
  encode program ++ encode input ++ encode (permutationQueries transcript) ++ encode proof

/-- **An execution from its encoding**: the memory's log-size `κ`, its `2^κ` words' limbs (each
modulo `2^64`), the steps; `none` on any other length. -/
def decodeExecution (program : Semantics.LeanIsaProgram) : List ℕ → Option (Execution program)
  | κ :: rest =>
    if h : rest.length = 2 * 2 ^ κ + 1 then
      some ⟨κ, fun i ↦ E.ofLimbs (K.ofLane (rest[2 * i.val]'(by omega)).toUInt64)
        (K.ofLane (rest[2 * i.val + 1]'(by omega)).toUInt64), rest[2 * 2 ^ κ]'(by omega)⟩
    else none
  | [] => none

/-! ## The extractor's budget -/

/-- **The extractor's budget**, for a proof announcing a stack of `2^μ` elements
(`stackLog = μ`) and a transcript of `N = permutationQueryCount` permutation queries: the most the
extractor's run may cost, in the machine's price, `2^35 + μ²·2^(μ + 18) + 2^18·N`. `zkvm`
proves the compiled extractor's price within it on a transcript of at most `2^128` permutation
queries and a proof the verifier can accept. -/
def leanVmKnowledgeExtractorBudget (stackLog permutationQueryCount : ℕ) : ℕ :=
  2 ^ 35 + stackLog ^ 2 * 2 ^ (stackLog + 18) + 2 ^ 18 * permutationQueryCount

/-- The stack log-size a proof of `program` announces (`Verifier.announcedLayoutAndRate`), `0` if
it announces none. -/
def announcedStackLog (program : Semantics.LeanIsaProgram) (proof : Iop.Proof) : ℕ :=
  ((Protocol.Verifier.announcedLayoutAndRate (bytecodeWords program) proof.stream).map
    (·.1.stackLog)).getD 0

end

end LeanVM.CostMachine

/-! ## The extractor a program computes -/

namespace LeanVM

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Common

@[expose] public section

/-- **The bound on the extractor program's size** (`CostMachine.Program.size`): the compiled
extractor's size and a slack of `120`, less than one leanXMSS signature's encoding. -/
def leanVmKnowledgeExtractorSizeBound : ℕ := 285600

/-- **The extractor a program computes**: on a statement `x` (a program `x.1` and a public input
`x.2`), the program, of size at most `leanVmKnowledgeExtractorSizeBound`, run on the encoded
statement, transcript and proof (`encodeLeanVmKnowledgeExtractorInput`) within the budget at the
transcript's number of permutation queries and the stack size the proof announces
(`leanVmKnowledgeExtractorBudget`, `announcedStackLog`), its output parsed as an execution
(`decodeExecution`); `none` if the program is larger, or the run fails, exceeds its budget, or
outputs a list `decodeExecution` rejects, which an accepted proof makes a break of
`KnowledgeSoundness`. -/
def extractorComputedBy (knowledgeExtractorProgram : CostMachine.Program) : StraightLineExtractor :=
  fun x transcript proof ↦
    (CostMachine.outputWithin knowledgeExtractorProgram leanVmKnowledgeExtractorSizeBound
        (CostMachine.leanVmKnowledgeExtractorBudget (CostMachine.announcedStackLog x.1 proof)
          (Snark.permutationQueries transcript).length)
        (CostMachine.encodeLeanVmKnowledgeExtractorInput x.1 x.2 transcript proof)).bind
          (CostMachine.decodeExecution x.1)

end

end LeanVM
