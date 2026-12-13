module

public import Spec.Common.Field
public import Security.Isa
public import Spec.Iop.Verifier.Program
public import Spec.Zkvm.Encoding

/-!
# The cost machine and its data

The machine the SNARK notion's extractor is a program of (`LeanVM.extractorComputedBy`,
`Security/Snark.lean`): its prices are what make the extractor efficient. The machine is a
self-contained language, so it has a file of its own beside `Security`'s four parts (leanISA, the
permutation model, the SNARK notion for leanISA, the main theorem). Three sections: the machine and
its prices; the encoding of a value as a list of numbers; leanISA's objects and proofs as the
machine's data.

**The machine.** A random-access machine: memory cells `m[0], m[1], …` hold natural numbers,
initially `0`. A program is a list of instructions, run from `pc = 0` until `pc` is past the last
one. It takes its input, a list of numbers preceded by its length, one number at a time (the `input`
instruction), and outputs numbers one at a time (the `output` instruction), with no length prefix.
The function `output` runs a program of size at most `maxProgramSize` within a budget on its price.
The memory is an unbounded array: an access through a computed address (`load`, `store`) costs the
address's limbs, and the cells an instruction names directly are fixed by the program. An
idealization: a real machine pays a logarithmic factor more for sparse addresses.

**The prices** are trusted, not a hypothesis: they give the budgets of
`KnowledgeSoundness (extractorComputedBy P)` and `GuestKnowledgeSoundness` their meaning. A step
costs what a 64-bit machine pays for it, counted in 64-bit limbs (`limbs`): an operation on numbers
the most limbs of an operand or its result (for a product, quotient or carry-less product, the
product of the operands' limb counts if more; for a comparison, the shorter operand's); a `load`
or `store` its address's limbs; any other step `1`. A program's size is the limbs of the
numbers it is written with.

The knowledge extractor a program computes is `Security/Snark.lean`'s, the guest decoder in the
aggregation program's statement (`apps/aggregation/Guest/Statement/LeanVmGuest.lean`).
`LIMITATIONS.md` says what the end statements leave out.
-/

namespace Cost.Machine

@[expose] public section

/-- A number's 64-bit limbs, at least one. -/
def limbs (n : Nat) : Nat := n.log2 / 64 + 1

/-- The loop of `carryless`: `out` plus `a·x^i` for each set bit `i` of `b`, `a` shifted and `b`
consumed a bit a step, at most `fuel` steps. -/
def carrylessAux : (fuel a b out : Nat) → Nat
  | 0, _, _, out => out
  | fuel + 1, a, b, out =>
    if b = 0 then out
    else carrylessAux fuel (a <<< 1) (b >>> 1) (if b % 2 = 1 then out ^^^ a else out)

/-- `carryless a b`: the product of two binary polynomials, bit `i` of a number the coefficient of
`x^i`. -/
def carryless (a b : Nat) : Nat := carrylessAux b a b 0

/-- The operations on numbers: `+`, truncated `-`, `·`, `/` (by `0`: `0`), `and`, `xor`, the shifts,
the carry-less product (as polynomials over `GF(2)`), `<` (`1` or `0`). -/
inductive Op where
  | add | sub | mul | div | and | xor | shiftLeft | shiftRight | carrylessMultiply | lessThan

def Op.eval : Op → Nat → Nat → Nat
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .mul, a, b => a * b
  | .div, a, b => a / b
  | .and, a, b => a &&& b
  | .xor, a, b => a ^^^ b
  | .shiftLeft, a, b => a <<< b
  | .shiftRight, a, b => a >>> b
  | .carrylessMultiply, a, b => carryless a b
  | .lessThan, a, b => if a < b then 1 else 0

/-- An operation's price: the most limbs of an operand or its result (for a product, quotient or
carry-less product, the product of the operands' limb counts if more); a comparison's, the limbs of
its shorter operand. -/
def Op.price (o : Op) (a b : Nat) : Nat :=
  match o with
  | .lessThan => min (limbs a) (limbs b)
  | .mul | .div | .carrylessMultiply => max (limbs (o.eval a b)) (limbs a * limbs b)
  | _ => max (limbs (o.eval a b)) (max (limbs a) (limbs b))

inductive Instruction where
  /-- `m[d] := n`. -/
  | const (d n : Nat)
  /-- `m[d] := m[a] o m[b]`. -/
  | op (o : Op) (d a b : Nat)
  /-- `m[d] := m[m[a]]`. -/
  | load (d a : Nat)
  /-- `m[m[a]] := m[v]`. -/
  | store (a v : Nat)
  /-- If `m[c] ≠ 0`, `pc := m[a]`. -/
  | jumpIf (c a : Nat)
  /-- `m[d] :=` the next input number (`0` once the input is exhausted). -/
  | input (d : Nat)
  /-- Output `m[v]`. -/
  | output (v : Nat)

abbrev Program := List Instruction

/-- The machine's state: the program counter, the memory, the input left, the output so far, the
price so far. -/
structure State where
  pc : Nat
  m : Nat → Nat
  input : List Nat
  output : List Nat
  cost : Nat

/-- The memory `m` with cell `d` set to `v`. -/
def update (m : Nat → Nat) (d v : Nat) : Nat → Nat := fun a ↦ if a = d then v else m a

/-- `m[d] := v` at price `c`, `pc` advanced. -/
def State.assign (s : State) (d v c : Nat) : State :=
  { s with pc := s.pc + 1, m := update s.m d v, cost := s.cost + c }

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
def run (program : Program) : (fuel : Nat) → State → Option State
  | 0, _ => none
  | n + 1, s => match program[s.pc]? with
    | none => some s
    | some i => run program n (i.step s)

def Instruction.numbers : Instruction → List Nat
  | .const d n => [d, n]
  | .op _ d a b => [d, a, b]
  | .load d a | .store d a | .jumpIf d a => [d, a]
  | .input d | .output d => [d]

def Program.size (program : Program) : Nat :=
  ((program.flatMap Instruction.numbers).map limbs).sum

/-- **The largest program size** (`Program.size`): `2^20` limbs. -/
def maxProgramSize : Nat := 2 ^ 20

/-- **The output within a budget**: the output of `program` on `input` (preceded by its length) if
its size is at most `maxProgramSize` and the run's price, the sum of its steps' prices, is at
most `budget`; `none` otherwise. Every step costs at least `1`, so `budget + 1` fuel never stops a
run of price at most `budget`. -/
def output (program : Program) (budget : Nat) (input : List Nat) : Option (List Nat) :=
  if program.size ≤ maxProgramSize then
    (run program (budget + 1) ⟨0, fun _ ↦ 0, input.length :: input, [], 0⟩).bind fun s ↦
      if s.cost ≤ budget then some s.output else none
  else none

end

end Cost.Machine

/-!
## The encoding: a value as a list of numbers

The machine reads and writes lists of numbers. Four primitive encodings: a number is itself; a
pair, its two parts in order; a list, its length then its elements; a function on `Fin n`, its
values in order (its length is in its type). Every other type is encoded as one of these
(`Encode.via`): a structure as the tuple of its fields, a choice among constructors as the
constructor's index and its fields. This section: the generic instances and the field words;
leanISA's objects and proofs are the next section's, the transcript's permutation queries
`Security/Snark.lean`'s, the guest's types in the aggregation program's statement.
-/

namespace Cost.Machine

@[expose] public section

class Encode (α : Type) where
  encode : α → List Nat

export Encode (encode)

abbrev Encode.via {α β : Type} [Encode β] (f : α → β) : Encode α := ⟨fun a ↦ encode (f a)⟩

open Common.Parameters

variable {α β : Type} [Encode α] [Encode β]

instance : Encode Nat := ⟨fun n ↦ [n]⟩
instance : Encode (α × β) := ⟨fun (a, b) ↦ encode a ++ encode b⟩
instance : Encode (List α) := ⟨fun l ↦ l.length :: l.flatMap encode⟩
instance {n : Nat} : Encode (Fin n → α) := ⟨fun f ↦ (List.ofFn f).flatMap encode⟩

instance {n : Nat} : Encode (Fin n) := .via (·.val)
instance : Encode UInt8 := .via (·.toNat)
instance : Encode UInt64 := .via (·.toNat)
instance {w : Nat} : Encode (BitVec w) := .via (·.toNat)
instance : Encode Bool := .via (·.toNat)
instance : Encode K := .via (·.lane)
instance : Encode E := .via (·.limb)
instance {n : Nat} : Encode (Vector α n) := .via (·.get)
instance : Encode (Option α) := .via (·.toList)

end

end Cost.Machine

/-!
## leanISA's objects and proofs as the cost machine's data

The encodings, as lists of numbers (`Encode`, above), of leanISA's instructions, programs, public
inputs and executions, and of proofs: the inputs of the extractor (`Security/Snark.lean`) and of
the guest decoder (`apps/aggregation/Guest/Statement/LeanVmGuest.lean`).
-/

namespace LeanVM.CostMachine

open Cost.Machine

@[expose] public section

open LeanVM.Parameters LeanVM.Semantics Common.Transcript Iop

instance : Encode DerefMode := .via (·.ctorIdx)
/-- A `KECCAK`'s flags as their flag word (`keccakFlagWord`). -/
instance : Encode KeccakFlags := .via fun f ↦ (LeanVM.Arithmetization.keccakFlagWord f).lane

instance : Encode LeanIsaInstruction where
  encode
    | .xor a b c => 0 :: encode (a, b, c)
    | .mulNative a b c => 1 :: encode (a, b, c)
    | .setConstant o k => 2 :: encode (o, k)
    | .deref a b c m => 3 :: encode (a, b, c, m)
    | .jump c d f => 4 :: encode (c, d, f)
    | .keccak om t b c o x f => 5 :: encode (om, t, b, c, o, x, f)

instance : Encode PublicInput := .via (·.lanes)
/-- A program: its log-size, then its instructions (their number depends on the log-size). -/
instance : Encode Semantics.LeanIsaProgram := ⟨fun p ↦ encode p.logSize ++ encode p.instructions⟩
instance {program : Semantics.LeanIsaProgram} : Encode (Execution program) :=
  ⟨fun t ↦ encode t.logMemorySize ++ encode t.memory ++ encode t.stepCount⟩

end

end LeanVM.CostMachine
