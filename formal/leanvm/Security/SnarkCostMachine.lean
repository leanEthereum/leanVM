module

public import Zkvm.Statement.Limits
public import Zkvm.Statement.IsaEncode
public import Zkvm.Statement.Verifier.Announced
public import Snark.Statement.Compiler.Snark

/-!
# leanISA's SNARK: statements, relation and the extractor a program computes

A statement of leanVM's argument is a program and a public input (`ProgramAndInput`); a witness is
an execution of the program, valid on the input (`ValidExecution`, `Isa/Statement/LeanIsa.lean`)
and within leanVM's memory sizes (`WithinLimits`). A straight-line extractor
(`StraightLineExtractor`) reads the statement, the adversary's transcript and the proof, and
nothing else. Completeness also bounds the execution's committed size
(`Execution.committedSize`): at most `2^30` cells, the most the verifier admits.

The cost machine and its prices are `Cost/Statement/Machine.lean`'s, the generic encodings
`Cost/Statement/Encoding.lean`'s, those of leanISA's objects and proofs `IsaEncode.lean`'s. Here,
the encoding of the transcript's permutation queries, the extractor's input and the decoding of its
output, its budget and its size bound.

**The extractor a program computes** (`LeanVM.extractorComputedBy P`, at the end): `P` run on the
encoded statement, transcript and proof within its size bound and budget, its output parsed as an
execution (`decodeExecution`). The guest decoder is a program of the same machine
(`Guest/Statement/LeanVmGuest.lean`).
-/

@[expose] public section

namespace LeanVM

open LeanVM.Parameters LeanVM.Semantics

/-- A statement: a program and a public input. -/
abbrev ProgramAndInput : Type := LeanIsaProgram × PublicInput

/-- **A straight-line extractor**: from the statement (a program and a public input), the
adversary's transcript and the proof, an execution of the program, or none. It reads nothing
else: it neither queries `π` nor runs the adversary again. -/
abbrev StraightLineExtractor : Type :=
  Snark.StraightLineExtractor ProgramAndInput fun x ↦ Execution x.1

/-- **An execution within leanVM's limits**: between `2^minLogMem` and `2^maxLogMem` memory
words. -/
def WithinLimits {program : LeanIsaProgram} (execution : Execution program) : Prop :=
  minLogMem ≤ execution.logMemorySize ∧ execution.logMemorySize ≤ maxLogMem

/-- **The committed size of an execution**: the number of cells the honest prover commits to, every
committed column at its table's height, the least power of two holding the table's rows (`1` for no
row), and at least `2^9` for the `KECCAK` table (`tableLogFloors`, `Verifier/Layout.lean`). The
memory has three columns of `2^κ` rows (its two limbs and its final counts), and the bytecode's
counts one of `2^logSize` rows (`columnKappas`). Each opcode has a table of one row per instruction
of that opcode the execution executes (`Execution.opcodeCount`), with `13, 13, 7, 14, 14, 28`
committed columns for `XOR`, `MUL_NATIVE`, `SET_CONSTANT`, `DEREF`, `JUMP`, `KECCAK` (of the
`KECCAK` table's `92` columns, the `25` input lanes and `14` more ride `q_keccak`'s slots and the
`25` output lanes are not committed); and `q_keccak` has `2^6` rows per row of the `KECCAK`
table. -/
noncomputable def Semantics.Execution.committedSize {program : LeanIsaProgram}
    (execution : Execution program) : ℕ :=
  let height (op : Opcode) : ℕ := 2 ^ Nat.clog 2 (execution.opcodeCount op)
  let keccakHeight : ℕ := 2 ^ max (Nat.clog 2 (execution.opcodeCount .keccak)) 9
  3 * 2 ^ execution.logMemorySize + 2 ^ program.logSize +
    13 * height .xor + 13 * height .mulNative + 7 * height .setConstant + 14 * height .deref +
    14 * height .jump + 28 * keccakHeight + 2 ^ 6 * keccakHeight

end LeanVM

end

namespace LeanVM.CostMachine

open Cost.Machine

@[expose] public section

open LeanVM.Parameters LeanVM.Semantics Common LeanVM.Protocol.Compile Iop Snark Common.Parameters

variable {α : Type} [Encode α]

instance {S : Type} [Encode S] : Encode (PermutationQuery S) :=
  .via fun | .forward x => (0, x) | .inverse y => (1, y)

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
extractor's run may cost, in the machine's price, `2^35 + μ·2^(μ + 21) + 2^18·N`. `zkvm`
proves the compiled extractor's price within it on a transcript of at most `2^128` permutation
queries and a proof the verifier can accept. -/
def leanVmKnowledgeExtractorBudget (stackLog permutationQueryCount : ℕ) : ℕ :=
  2 ^ 35 + stackLog * 2 ^ (stackLog + 21) + 2 ^ 18 * permutationQueryCount

end

end LeanVM.CostMachine

/-! ## The extractor a program computes -/

namespace LeanVM

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Common

@[expose] public section

/-- **The bound on the extractor program's size** (`CostMachine.Program.size`): the compiled
extractor's size and a slack of `120`, less than one leanXMSS signature's encoding. -/
def leanVmKnowledgeExtractorSizeBound : ℕ := 288534

/-- **The extractor a program computes**: on a statement `x` (a program `x.1` and a public input
`x.2`), the program, of size at most `leanVmKnowledgeExtractorSizeBound`, run on the encoded
statement, transcript and proof (`encodeLeanVmKnowledgeExtractorInput`) within the budget at the
transcript's number of permutation queries and the stack size the proof announces
(`leanVmKnowledgeExtractorBudget`, `announcedStackLog`), its output parsed as an execution
(`decodeExecution`); `none` if the program is larger, or the run fails, exceeds its budget, or
outputs a list `decodeExecution` rejects, which an accepted proof makes a break of
`KnowledgeSoundness`. -/
def extractorComputedBy (knowledgeExtractorProgram : Cost.Machine.Program) : StraightLineExtractor :=
  fun x transcript proof ↦
    (Cost.Machine.outputWithin knowledgeExtractorProgram leanVmKnowledgeExtractorSizeBound
        (CostMachine.leanVmKnowledgeExtractorBudget (CostMachine.announcedStackLog x.1 proof)
          (Snark.permutationQueries transcript).length)
        (CostMachine.encodeLeanVmKnowledgeExtractorInput x.1 x.2 transcript proof)).bind
          (CostMachine.decodeExecution x.1)

end

end LeanVM
