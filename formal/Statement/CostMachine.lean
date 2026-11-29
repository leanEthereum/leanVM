module

public import Statement.LeanVm

/-!
# The cost machine and the extractor a program computes

**The machine.** A random-access machine: memory cells `m[0], m[1], …` hold natural numbers,
initially `0`. A program is a list of instructions, run from `pc = 0` until `pc` is past the last
one. It takes its input, a list of numbers preceded by its length, one number at a time
(`input`), and outputs numbers one at a time (`output`), with no length prefix. `outputWithin`
runs a program within bounds on its size and its price. The memory is an unbounded array whose
access costs its address's limbs: an idealization (a real machine pays a logarithmic factor more
for sparse addresses).

**The prices** are trusted, not a hypothesis: they give the budgets of
`KnowledgeSoundness (extractorComputedBy P)` and `GuestKnowledgeSoundness` their meaning. A step
costs what a 64-bit machine pays for it, counted in 64-bit limbs (`limbs`): an operation on numbers
the most limbs of an operand or its result (for a product, quotient or carry-less product, the
product of the operands' limb counts if more; for a comparison, the shorter operand's); a `load`
or `store` its address's limbs; any other step `1`. A program's size is the limbs of the
numbers it is written with. `statement.tex` (*The zkVM*) says what the size bounds and budgets
exclude.
-/

namespace LeanVM.Machine

@[expose] public section

/-- A number's 64-bit limbs, at least one. -/
def limbs (n : ℕ) : ℕ := n.log2 / 64 + 1

/-- The operations on numbers: `+`, truncated `-`, `·`, `/` (by `0`: `0`), `and`, `xor`, the shifts,
the carry-less product (as polynomials over `GF(2)`), `<` (`1` or `0`). -/
inductive Op where
  | add | sub | mul | div | and | xor | shiftLeft | shiftRight | carrylessMultiply | lessThan

/-- An operation's result. -/
def Op.eval : Op → ℕ → ℕ → ℕ
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .mul, a, b => a * b
  | .div, a, b => a / b
  | .and, a, b => a &&& b
  | .xor, a, b => a ^^^ b
  | .shiftLeft, a, b => a <<< b
  | .shiftRight, a, b => a >>> b
  | .carrylessMultiply, a, b => Protocol.Verifier.carryless a b
  | .lessThan, a, b => if a < b then 1 else 0

/-- An operation's price: the most limbs of an operand or its result (for a product, quotient or
carry-less product, the product of the operands' limb counts if more); a comparison's, the limbs of
its shorter operand. -/
def Op.price (o : Op) (a b : ℕ) : ℕ :=
  match o with
  | .lessThan => min (limbs a) (limbs b)
  | .mul | .div | .carrylessMultiply => max (limbs (o.eval a b)) (limbs a * limbs b)
  | _ => max (limbs (o.eval a b)) (max (limbs a) (limbs b))

/-- The instructions. -/
inductive Instruction where
  /-- `m[d] := n`. -/
  | const (d n : ℕ)
  /-- `m[d] := m[a] o m[b]`. -/
  | op (o : Op) (d a b : ℕ)
  /-- `m[d] := m[m[a]]`. -/
  | load (d a : ℕ)
  /-- `m[m[a]] := m[v]`. -/
  | store (a v : ℕ)
  /-- If `m[c] ≠ 0`, `pc := m[a]`. -/
  | jumpIf (c a : ℕ)
  /-- `m[d] :=` the next input number (`0` once the input is exhausted). -/
  | input (d : ℕ)
  /-- Output `m[v]`. -/
  | output (v : ℕ)

/-- A program: its instructions. -/
abbrev Program := List Instruction

/-- The machine's state: the program counter, the memory, the input left, the output so far, the
price so far. -/
structure State where
  pc : ℕ
  m : ℕ → ℕ
  input : List ℕ
  output : List ℕ
  cost : ℕ

/-- `m[d] := v` at price `c`, `pc` advanced. -/
def State.assign (s : State) (d v c : ℕ) : State :=
  { s with pc := s.pc + 1, m := Function.update s.m d v, cost := s.cost + c }

/-- One step: an instruction's effect and price, `pc` advanced unless it jumps. -/
def Instruction.step (s : State) : Instruction → State
  | .const d n => s.assign d n 1
  | .op o d a b => s.assign d (o.eval (s.m a) (s.m b)) (o.price (s.m a) (s.m b))
  | .load d a => s.assign d (s.m (s.m a)) (limbs (s.m a))
  | .store a v => s.assign (s.m a) (s.m v) (limbs (s.m a))
  | .jumpIf c a => { s with pc := if s.m c ≠ 0 then s.m a else s.pc + 1, cost := s.cost + 1 }
  | .input d => { s.assign d (s.input.headD 0) 1 with input := s.input.tail }
  | .output v => { s with pc := s.pc + 1, output := s.output ++ [s.m v], cost := s.cost + 1 }

/-- The state where the run stops (`pc` past the last instruction), within `fuel` steps. -/
def run (program : Program) : (fuel : ℕ) → State → Option State
  | 0, _ => none
  | n + 1, s => match program[s.pc]? with
    | none => some s
    | some i => run program n (i.step s)

/-- The numbers an instruction is written with. -/
def Instruction.numbers : Instruction → List ℕ
  | .const d n => [d, n]
  | .op _ d a b => [d, a, b]
  | .load d a | .store d a | .jumpIf d a => [d, a]
  | .input d | .output d => [d]

/-- A program's size: the limbs of the numbers it is written with. -/
def Program.size (program : Program) : ℕ :=
  ((program.flatMap Instruction.numbers).map limbs).sum

/-- **The output within a size bound and a budget**: the output of `program` on `input` (preceded
by its length) if its size is at most `sizeBound` and the run's price, the sum of its steps'
prices, is at most `budget`; `none` otherwise. Every step costs at least `1`, so `budget + 1` fuel
never stops a run of price at most `budget`. -/
def outputWithin (program : Program) (sizeBound budget : ℕ) (input : List ℕ) : Option (List ℕ) :=
  if program.size ≤ sizeBound then
    (run program (budget + 1) ⟨0, fun _ ↦ 0, input.length :: input, [], 0⟩).bind fun s ↦
      if s.cost ≤ budget then some s.output else none
  else none

/-! ## The encoding: a value as a list of numbers

A number is itself; a structure its fields in order; a list its length, then its elements; a
choice between constructors the constructor's index, then its fields. -/

/-- A machine encoding of `α`. -/
class Encode (α : Type) where
  /-- The numbers of `a`. -/
  encode : α → List ℕ

export Encode (encode)

open LeanVM.Parameters LeanVM.Semantics Common LeanVM.Protocol.Compile

instance : Encode ℕ := ⟨fun n ↦ [n]⟩
instance : Encode UInt64 := ⟨fun x ↦ [x.toNat]⟩
instance {n : ℕ} : Encode (Fin n) := ⟨fun i ↦ [i.val]⟩
instance : Encode Bool := ⟨fun b ↦ [if b then 1 else 0]⟩
instance {w : ℕ} : Encode (BitVec w) := ⟨fun v ↦ [v.toNat]⟩
instance : Encode K := ⟨fun a ↦ [a.lane.toNat]⟩
instance : Encode E := ⟨fun x ↦ encode (x.limb 0) ++ encode (x.limb 1)⟩

instance {α : Type} [Encode α] : Encode (List α) := ⟨fun l ↦ l.length :: l.flatMap encode⟩

instance {α β : Type} [Encode α] [Encode β] : Encode (α × β) := ⟨fun p ↦ encode p.1 ++ encode p.2⟩

instance {α : Type} [Encode α] : Encode (Option α) where
  encode | none => [0] | some a => 1 :: encode a

/-- A vector: its values (its length is its type's). -/
instance {α : Type} [Encode α] {n : ℕ} : Encode (Vector α n) := ⟨fun v ↦ v.toList.flatMap encode⟩

/-- A function of a finite domain: its values in order. -/
instance {α : Type} [Encode α] {n : ℕ} : Encode (Fin n → α) :=
  ⟨fun f ↦ (List.ofFn f).flatMap encode⟩

instance {S : Type} [Encode S] : Encode (PermutationQuery S) where
  encode | .forward x => 0 :: encode x | .inverse y => 1 :: encode y

instance : Encode PublicInput := ⟨fun p ↦ encode p.lanes⟩

instance : Encode DerefMode where
  encode | .cell => [0] | .pc => [1] | .fp => [2]

instance : Encode KeccakOutputCells where
  encode | .one => [0] | .two => [1] | .all => [2]

instance : Encode LeanIsaInstruction where
  encode
    | .xor a b c => 0 :: encode a ++ encode b ++ encode c
    | .mulNative a b c => 1 :: encode a ++ encode b ++ encode c
    | .setConstant o k => 2 :: encode o ++ encode k
    | .deref a b c m => 3 :: encode a ++ encode b ++ encode c ++ encode m
    | .jump c d f => 4 :: encode c ++ encode d ++ encode f
    | .keccak om t b c o i j n =>
      5 :: encode om ++ encode t ++ encode b ++ encode c ++ encode o ++ encode i ++ encode j ++
        encode n

instance : Encode Semantics.LeanIsaProgram := ⟨fun p ↦ encode p.logSize ++ encode p.instructions⟩

instance : Encode Opening := ⟨fun o ↦ encode o.leafIndex ++ encode o.leaf ++ encode o.path⟩

instance : Encode Proof := ⟨fun π ↦ encode π.stream ++ encode π.openings⟩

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
extractor's run may cost, in the machine's price,
`2^65 + 2^(2μ + 16) + (N + 2^30)·L²·(2^22 + 256L)`, `L = log₂(N + 2) + 3`. `lean_vm` proves the
compiled extractor's price within it at every shape the replay admits (stack log-size `16` to `30`,
rate exponent `1` to `4`, memory and program log-sizes at most `30`), on a transcript of at most
`2^128` permutation queries and a proof the verifier can accept. -/
def leanVmKnowledgeExtractorBudget (stackLog permutationQueryCount : ℕ) : ℕ :=
  let L := Nat.log2 (permutationQueryCount + 2) + 3
  2 ^ 65 + 2 ^ (2 * stackLog + 16) + (permutationQueryCount + 2 ^ 30) * L ^ 2 * (2 ^ 22 + 256 * L)

/-- The stack log-size a proof of `program` announces (`Verifier.announcedLayoutAndRate`), `0` if
it announces none. -/
def announcedStackLog (program : Semantics.LeanIsaProgram) (proof : Protocol.Compile.Proof) : ℕ :=
  ((Protocol.Verifier.announcedLayoutAndRate (bytecodeWords program) proof.stream).map
    (·.1.stackLog)).getD 0

end

end LeanVM.Machine

/-! ## The extractor a program computes -/

namespace LeanVM

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Common

@[expose] public section

/-- **The bound on the extractor program's size** (`Machine.Program.size`): the compiled
extractor's size on this machine and a slack of `120` (`statement.tex`, *The zkVM*, says why). -/
def leanVmKnowledgeExtractorSizeBound : ℕ := 299277

/-- **The extractor a program computes**: the program, of size at most
`leanVmKnowledgeExtractorSizeBound`, run on the encoded statement, transcript and proof
(`encodeLeanVmKnowledgeExtractorInput`) within the budget at the transcript's number of permutation
queries and the stack size the proof announces (`leanVmKnowledgeExtractorBudget`,
`announcedStackLog`), its output parsed as an execution (`decodeExecution`);
`none` if the program is larger, or the run fails, exceeds its budget, or outputs a list
`decodeExecution` rejects, which an accepted proof makes a break of `KnowledgeSoundness`. -/
def extractorComputedBy (knowledgeExtractorProgram : Machine.Program) : StraightLineExtractor :=
  fun program input transcript proof ↦
    (Machine.outputWithin knowledgeExtractorProgram leanVmKnowledgeExtractorSizeBound
        (Machine.leanVmKnowledgeExtractorBudget (Machine.announcedStackLog program proof)
          (permutationQueries transcript).length)
        (Machine.encodeLeanVmKnowledgeExtractorInput program input transcript proof)).bind
          (Machine.decodeExecution program)

end

end LeanVM
