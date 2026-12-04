module

import Zkvm.Statement.LeanVmSpec
import Zkvm.Statement.LeanVm
import Zkvm.Statement.CostMachine
import Zkvm.Statement.CompletenessChoice
public import CompPoly.Univariate.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.CharP.Two
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.FieldTheory.Finite.Basic
public import Common.Statement.RandomPermutation
public import Zkvm.Statement.AddressIndex
public import Pcs.Extraction.NovelInv
public import Snark.Statement.Compiler.Transcript
public import Snark.Statement.Compiler.Snark

/-!
# The knowledge extractor's pieces

The pieces of the straight-line extractor the agreement-set extractor (`Extraction/AgreementSet/Lite.lean`,
`LeanVM.transcriptExtractor`, `Zkvm/Cost/End/Extractor.lean`) is built from and proved against. They read
the statement (the program, its bytecode and the public input), the proof and the Keccak-256
evaluations of the adversary's transcript, and nothing else; every definition is computable and
deterministic.

1. **The announced sizes and the stack's root** (`afterRoot`): read off the proof as the
   verifier's steps 1 and 2 read them (`crates/verifier/src/lib.rs`), with every hash and
   permutation answered by a constant (`runPure`): what they read does not depend on the sponge.
2. **A committed word** (`committedLeaves`, `leafAt`, `Snark/Statement/Compiler/Transcript.lean`):
   the Merkle tree under a root inverted through the evaluations, top down: a node's children are
   the two digests its unique answered 64-byte preimage holds, a leaf the words of its unique
   answered preimage; an unanswered node gives zero leaves.
3. **The subspace polynomials** and 4. **novel-basis coefficients from evaluations**
   (`subspacePoly`, `novelInv`): the inverse additive NTT of Annex D
   (`Pcs/Extraction/NovelInv.lean`); `stackOf`, the stack of `2^μ` words of `64` lanes' low parts.
5. **The execution** (`candidateExecutionIn`): a stack's memory image run from the initial state
   for at most as many steps as the announced tables have rows (`stepCap`; a halting run never
   repeats a state and each of its steps takes a row of its own, so a valid execution a stack
   represents halts within the cap, proved), kept if it halts with the public input at its
   boundary.
6. **The transcript's evaluations** (`keccakEvaluationsOfTranscript`, `lookupEvaluation`,
   `Snark/Statement/Compiler/Transcript.lean`): the byte strings whose whole padded sponge path the
   transcript holds as a chain of forward queries.

**Not the statement.** The end statement takes the extractor as a cost-machine program within a
size bound and a budget (`LeanVM.extractorComputedBy`, `Zkvm/Statement/CostMachine.lean`). The address
indices and the public boundary (`powIndex`, `gLogIn`, `boundaryOK`,
`Zkvm/Statement/AddressIndex.lean`) are shared with the honest prover's run.

**Credits.** `K` is CompPoly's `BF64` (github.com/Verified-zkEVM/CompPoly at
`572f997390aa4fc131ef30b1186fa1dcf292ca10`, Apache-2.0, Nicolas Schleicher).
-/

@[expose] public section

namespace LeanVM.Extraction

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile Iop
  Common.Parameters
open LeanVM.Protocol.Verifier Pcs.Verifier Pcs.Parameters.Whir Common.KeccakHash
open CompPoly

/-! ### 1. The announced sizes and the stack's root -/

/-- `verify_execution`'s steps 1 and 2 (`lib.rs`): read the announced sizes, then
the stack's root; the layout and the WHIR rate exponent. -/
def announceSizesAndRoot (bytecode : List K) : VerifierProgram (Layout × ℕ) := do
  let (layout, logInverseRate) ← readAnnouncedSizes bytecode
  commitStack layout.stackLog logInverseRate
  return (layout, logInverseRate)

/-- The verifier's state after its steps 1 and 2 on the proof `π`: the announced layout and rate
exponent, and the state, whose first root is the stack's; `none` if the steps reject. The layout
and the rate are the ones the stream announces (`announced`, which the statement's budget reads):
`LeanVM.Extraction.Fast.announced_of_afterRoot`. -/
def afterRoot (bytecode : List K) (π : Proof) : Option ((Layout × ℕ) × VerifierProgramState) :=
  runPure (announceSizesAndRoot bytecode) ⟨⟨default, [], none⟩, π.stream, π.openings, []⟩

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile Common.Parameters
open LeanVM.Protocol.Verifier Common.KeccakHash
open CompPoly

/-- The stack of `2^μ` words whose lane `u` is `cs[u]`: cell `i` is entry `i mod 2^κ` of lane
`⌊i / 2^κ⌋`, `κ = μ − 6` (of a decoded lane's `2^(κ+1)` coefficients, its low part). -/
def stackOf (μ : ℕ) (cs : List (Array K)) : Vector K (2 ^ μ) :=
  Vector.ofFn fun i ↦
    (cs.getD (i.val / 2 ^ (μ - initialFold)) #[]).getD (i.val % 2 ^ (μ - initialFold)) 0

/-! ### 5. The execution -/

/-- **The memory image of a stack**: `2^logMemory` words, word `i` the two limbs at cell `i` of
the memory columns `MEMORY_0`, `MEMORY_1` (`layout.rs`), each at its placement's offset on the
stack. -/
def memoryImage (layout : Layout) {μ : ℕ} (q : Vector K (2 ^ μ)) : MemoryImage layout.logMemory :=
  fun i ↦
    let limb (column : ℕ) : K := q.getD ((layout.placement column).index + i) 0
    E.ofLimbs (limb memory0) (limb memory1)

/-- One step (`step`, computed) with the memory index `memIdx` and the bytecode index `codeIdx`:
fetch the instruction at `pc`, then execute it (`executeWith`), reading the memory through
`memIdx`. -/
def stepIn (memIdx codeIdx : Std.HashMap UInt64 ℕ) (prog : LeanIsaProgram) {κ : ℕ}
    (L : MemoryImage κ) (r : Registers K) : Option (Registers K) :=
  (gLogIn codeIdx prog.logSize r.pc).map prog.instructions >>=
    executeWith (fun a ↦ (gLogIn memIdx κ a).map L) r

/-- The halting search from `r`, reached after `n` steps, with at most `fuel` more steps: `some m`
when the run is in the final state after `m` steps in all; `none` if a step fails or the fuel runs
out first. -/
def haltLoop (memIdx codeIdx : Std.HashMap UInt64 ℕ) (prog : LeanIsaProgram) {κ : ℕ}
    (L : MemoryImage κ) : ℕ → ℕ → Registers K → Option ℕ
  | 0, n, r => if r = Registers.final prog then some n else none
  | fuel + 1, n, r =>
    if r = Registers.final prog then some n
    else
      match stepIn memIdx codeIdx prog L r with
      | none => none
      | some r' => haltLoop memIdx codeIdx prog L fuel (n + 1) r'

/-- The image, run from the initial state `(pcInitial, fpInitial)` for the least number `n ≤ cap`
of steps after which it is in the final state `(pcFinal, fpFinal)`, if any. -/
def haltingRunIn (memIdx codeIdx : Std.HashMap UInt64 ℕ) (prog : LeanIsaProgram) {κ : ℕ}
    (image : MemoryImage κ) (cap : ℕ) : Option (Execution prog) :=
  (haltLoop memIdx codeIdx prog image cap 0 Registers.initial).map fun n ↦ ⟨κ, image, n⟩

/-- **The step cap of a layout**: the rows its tables hold, `2^τ_j` for each opcode table's
log-height `τ_j`, the `2^logMemory` words of the memory and the `2^logBytecode` slots of the
bytecode. -/
def stepCap (layout : Layout) : ℕ :=
  (layout.tableLogHeights.map (2 ^ ·)).sum + 2 ^ layout.logMemory + 2 ^ layout.logBytecode

/-- **The execution of a stack**: the halting run of its memory image within the layout's step
cap, if it has the public boundary of `input`; `memIdx` and `codeIdx` index the memory's and the
bytecode's addresses. -/
def candidateExecutionIn (memIdx codeIdx : Std.HashMap UInt64 ℕ) (prog : LeanIsaProgram)
    (input : PublicInput) (layout : Layout) {μ : ℕ} (q : Vector K (2 ^ μ)) :
      Option (Execution prog) :=
  (haltingRunIn memIdx codeIdx prog (memoryImage layout q) (stepCap layout)).filter
    (boundaryOK input)

end LeanVM.Extraction

end
