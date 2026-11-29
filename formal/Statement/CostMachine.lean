module

public import Statement.LeanVm

/-!
# The cost machine and the extractor a program computes

**The machine.** A first-order functional language with prices. A value is a natural number or a
block: a tag and an array of fields. A constructor is a block; so are an array (tag `0`), `false`
and `true` (tags `0` and `1`, no fields) and a list (`nil` of tag `0`, `cons` of tag `1` with the
head and the rest). A program is an array of function bodies, function `0` the entry. A body reads
its arguments and bound values by position, binds a value (`letIn`), matches on a block's tag
(`case`), calls a function, and applies operations on numbers and blocks. Values are immutable, so
they are shared, not copied (a block's update copies it). A program carries its literals, counted
in its size; its only runtime data is its input. `run` runs it; `outputWithin` bounds its size and
its price.

**The prices** are trusted, not a hypothesis: they give the budgets of
`KnowledgeSoundness (extractorComputedBy P)` and `GuestKnowledgeSoundness` their meaning. A step
costs what a 64-bit machine pays for it, at least `1`: a position or a block's field `1`; each
value put in the environment (by a `letIn`, a `case`'s fields) `1`, a call's arguments by their
terms, each at least `1`; a new block `1` and its fields; an operation on natural numbers its
64-bit limbs (`limbCount`), schoolbook for a product, quotient or carry-less product. A field is
read at `1` whatever its index: a block of `2^64` fields costs at least `2^64` to build.
`statement.tex` (*The zkVM*) says what the size bounds and budgets exclude.
-/

namespace LeanVM.Machine

@[expose] public section

/-- The machine's values. -/
inductive Value where
  /-- A natural number, of any size. -/
  | nat (n : ℕ)
  /-- A block: its tag and its fields. -/
  | block (tag : ℕ) (fields : Array Value)
  deriving Inhabited, Repr

/-- `false` and `true`: the blocks of tags `0` and `1`, without fields. -/
def Value.ofBool (b : Bool) : Value := .block (if b then 1 else 0) #[]

/-- A list: `nil` the block of tag `0`, `cons` of tag `1`, its head and its rest. -/
def Value.ofList : List Value → Value
  | [] => .block 0 #[]
  | x :: xs => .block 1 #[x, Value.ofList xs]

/-- The elements of a list value. -/
def Value.toList? : Value → Option (List Value)
  | .block 0 ⟨[]⟩ => some []
  | .block 1 ⟨[x, xs]⟩ => (Value.toList? xs).map (x :: ·)
  | _ => none

/-- The limbs of 64 bits of a natural number, at least one. -/
def limbCount (n : ℕ) : ℕ := n.log2 / 64 + 1

/-- The operations, on natural numbers and blocks. -/
inductive Op where
  /-- `+`, truncated `−`, `·`, `/` (by `0`: `0`, as Lean's), `and`, `xor`, the shifts, `<`, the
  carry-less product (the product of `a` and `b` read as polynomials over `GF(2)`). -/
  | add | sub | mul | div | and | xor | shiftLeft | shiftRight | lessThan | carrylessMultiply
  /-- A block of tag `tag` of the values. -/
  | make (tag : ℕ)
  /-- A block's field count; its field `i` or a default; a copy with field `i` set (unchanged
  out of bounds). -/
  | size | get | set
  /-- `n` copies of a value; a list's elements; a block's fields as a list; two blocks' fields. -/
  | replicate | ofList | toList | append
  deriving DecidableEq, Repr

/-- The result `r` of an operation reading `a` and `b` once: the limbs it reads or writes, the
larger count. -/
def linearlyPricedResult (r a b : ℕ) : Option (Value × ℕ) :=
  some (.nat r, max (limbCount r) (max (limbCount a) (limbCount b)))

/-- The result `r` of an operation pairing each limb of `a` with each limb of `b`: the product of
their counts, at least the limbs it writes. -/
def quadraticallyPricedResult (r a b : ℕ) : Option (Value × ℕ) :=
  some (.nat r, max (limbCount r) (limbCount a * limbCount b))

/-- An operation's value and price on its arguments, or `none` on a misuse. -/
def Op.apply : Op → List Value → Option (Value × ℕ)
  | .add, [.nat a, .nat b] => linearlyPricedResult (a + b) a b
  | .sub, [.nat a, .nat b] => linearlyPricedResult (a - b) a b
  | .mul, [.nat a, .nat b] => quadraticallyPricedResult (a * b) a b
  | .div, [.nat a, .nat b] => quadraticallyPricedResult (a / b) a b
  | .and, [.nat a, .nat b] => linearlyPricedResult (a &&& b) a b
  | .xor, [.nat a, .nat b] => linearlyPricedResult (a ^^^ b) a b
  | .shiftLeft, [.nat a, .nat k] => linearlyPricedResult (a <<< k) a k
  | .shiftRight, [.nat a, .nat k] => linearlyPricedResult (a >>> k) a k
  | .lessThan, [.nat a, .nat b] => some (.ofBool (decide (a < b)), max (limbCount a) (limbCount b))
  | .carrylessMultiply, [.nat a, .nat b] =>
    quadraticallyPricedResult (Protocol.Verifier.carryless a b) a b
  | .make k, vs => some (.block k vs.toArray, vs.length + 1)
  | .size, [.block _ xs] => some (.nat xs.size, 1)
  | .get, [.block _ xs, .nat i, d] => some (xs.getD i d, 1)
  | .set, [.block k xs, .nat i, v] => some (.block k (xs.setIfInBounds i v), xs.size + 1)
  | .replicate, [.nat n, v] => some (.block 0 (Array.replicate n v), n + 1)
  | .ofList, [l] => (Value.toList? l).map fun xs ↦ (.block 0 xs.toArray, xs.length + 1)
  | .toList, [.block _ xs] => some (.ofList xs.toList, 3 * xs.size + 1)
  | .append, [.block _ xs, .block _ ys] => some (.block 0 (xs ++ ys), xs.size + ys.size + 1)
  | _, _ => none

/-- The language's terms. -/
inductive Term where
  /-- The value at position `position` of the environment. -/
  | var (position : ℕ)
  /-- A literal value (part of the program). -/
  | lit (value : Value)
  /-- An operation on the values of the terms. -/
  | op (operation : Op) (args : List Term)
  /-- The body with the value of `term` in front of the environment. -/
  | letIn (term body : Term)
  /-- A `match`: `term`'s value is a block of tag `k`; run alternative `k`, its fields at
  positions `0, 1, …` and the environment after them. -/
  | case (term : Term) (alternatives : List Term)
  /-- A call of function `function` on the values of the terms. -/
  | call (function : ℕ) (args : List Term)
  deriving Inhabited

/-- A program: the function bodies; function `0` is the entry. -/
abbrev Program := Array Term

mutual

/-- A term's value and price in an environment, with `fuel` nested calls at most. -/
def evaluate (program : Program) : ℕ → List Value → Term → Option (Value × ℕ)
  | _, env, .var i => env[i]?.map (·, 1)
  | _, _, .lit v => some (v, 1)
  | n, env, .op o ts => do
    let (vs, c) ← evaluateList program n env ts
    let (v, d) ← o.apply vs
    pure (v, c + d)
  | n, env, .letIn t b => do
    let (v, c) ← evaluate program n env t
    let (w, d) ← evaluate program n (v :: env) b
    pure (w, c + d + 1)
  | n, env, .case t alts => do
    let (v, c) ← evaluate program n env t
    match v with
    | .block k fs =>
      match _h : alts[k]? with
      | some a => do
        let (w, d) ← evaluate program n (fs.toList ++ env) a
        pure (w, c + d + fs.size + 1)
      | none => none
    | _ => none
  | n, env, .call f ts => do
    let (vs, c) ← evaluateList program n env ts
    let (w, d) ← evaluateBody program n f vs
    pure (w, c + d + 1)
termination_by n _ t => (n, sizeOf t)
decreasing_by
  all_goals
    (try have := List.sizeOf_lt_of_mem (List.mem_of_getElem? ‹_[_]? = some _›))
    decreasing_tactic

/-- The terms' values, in order, and their total price. -/
def evaluateList (program : Program) :
    ℕ → List Value → List Term → Option (List Value × ℕ)
  | _, _, [] => some ([], 0)
  | n, env, t :: ts => do
    let (v, c) ← evaluate program n env t
    let (vs, d) ← evaluateList program n env ts
    pure (v :: vs, c + d)
termination_by n _ ts => (n, sizeOf ts)

/-- Function `f`'s body on the arguments `vs`, one call deeper. -/
def evaluateBody (program : Program) : ℕ → ℕ → List Value → Option (Value × ℕ)
  | 0, _, _ => none
  | n + 1, f, vs => match program[f]? with
    | some b => evaluate program n vs b
    | none => none
termination_by n _ _ => (n, 0)

end

/-- **A run**: function `0` on the input `input`, with `fuel` nested calls at most below it: its
value and price, the sum of its steps' prices, or `none` when the run misuses a value (an
operation on the wrong kind of value, a missing variable, alternative or function) or nests
deeper. A misuse is a failure, never undefined behavior. -/
def run (program : Program) (fuel : ℕ) (input : Value) : Option (Value × ℕ) :=
  evaluateBody program (fuel + 1) 0 [input]

/-! ## Size

A tag, a position and a function index count one with their node, whatever their number: the
machine only looks them up (in the environment, a block's fields, a `case`'s alternatives, the
program) or compares a tag with a constant (`nil`, `cons`); no operation reads one as a number. -/

mutual

/-- A value's size: one per block, and a natural number's limbs. -/
def Value.size : Value → ℕ
  | .nat n => limbCount n
  | .block _ fs => Value.sizeList fs.toList + 1

/-- The sizes of the values. -/
def Value.sizeList : List Value → ℕ
  | [] => 0
  | v :: vs => v.size + Value.sizeList vs

end

mutual

/-- A term's size: one per node, and literals by their size. -/
def Term.size : Term → ℕ
  | .var _ => 1
  | .lit v => v.size + 1
  | .op _ ts | .call _ ts => Term.sizeList ts + 1
  | .letIn t b => t.size + b.size + 1
  | .case t alts => t.size + Term.sizeList alts + 1

/-- The sizes of the terms. -/
def Term.sizeList : List Term → ℕ
  | [] => 0
  | t :: ts => t.size + Term.sizeList ts

end

/-- A program's size: the sizes of its bodies. -/
def Program.size (program : Program) : ℕ := (program.toList.map Term.size).sum

/-- **The output within a size bound and a budget**: `program`'s value on `input` if `program`'s
size is at most `sizeBound` (`Program.size`) and its run costs at most `budget`; `none`
otherwise. Each call costs at least `1`, so the fuel `budget` never fails a run of price at most
`budget`. -/
def outputWithin (program : Program) (sizeBound budget : ℕ) (input : Value) : Option Value :=
  if Program.size program ≤ sizeBound then
    match run program budget input with
    | some (v, c) => if c ≤ budget then some v else none
    | none => none
  else none

/-! ## The encoding: a block of tag `0` for each structure, its fields in order -/

/-- A machine encoding of `α`. -/
class Encode (α : Type) where
  /-- The value of `a`. -/
  encode : α → Value

export Encode (encode)

open LeanVM.Parameters LeanVM.Semantics Common LeanVM.Protocol.Compile

instance : Encode UInt64 := ⟨fun x ↦ .nat x.toNat⟩
instance : Encode ℕ := ⟨.nat⟩
instance {n : ℕ} : Encode (Fin n) := ⟨fun i ↦ .nat i.val⟩
instance : Encode Bool := ⟨Value.ofBool⟩
/-- A bit vector: its number. -/
instance {w : ℕ} : Encode (BitVec w) := ⟨fun v ↦ .nat v.toNat⟩
instance : Encode K := ⟨fun a ↦ .nat a.lane.toNat⟩
instance : Encode E := ⟨fun x ↦ .block 0 #[encode (x.limb 0), encode (x.limb 1)]⟩

instance {α : Type} [Encode α] : Encode (List α) := ⟨fun l ↦ .ofList (l.map encode)⟩

instance {α β : Type} [Encode α] [Encode β] : Encode (α × β) :=
  ⟨fun p ↦ .block 0 #[encode p.1, encode p.2]⟩

/-- An option: `none` the block of tag `0`, `some a` of tag `1`. -/
instance {α : Type} [Encode α] : Encode (Option α) where
  encode | none => .block 0 #[] | some a => .block 1 #[encode a]

/-- A vector: the block of tag `0` of its values. -/
instance {α : Type} [Encode α] {n : ℕ} : Encode (Vector α n) :=
  ⟨fun v ↦ .block 0 (v.toArray.map encode)⟩

/-- A function of a finite domain, as the block of its values. -/
def encodeFiniteFunction {α : Type} [Encode α] {n : ℕ} (f : Fin n → α) : Value :=
  .block 0 (Array.ofFn fun i ↦ encode (f i))

instance {α : Type} [Encode α] {n : ℕ} : Encode (Fin n → α) := ⟨encodeFiniteFunction⟩

instance {S : Type} [Encode S] : Encode (PermutationQuery S) where
  encode
    | .forward x => .block 0 #[encode x]
    | .inverse y => .block 1 #[encode y]

instance : Encode PublicInput := ⟨fun p ↦ .block 0 #[encodeFiniteFunction p.lanes]⟩

instance : Encode DerefMode where
  encode | .cell => .block 0 #[] | .pc => .block 1 #[] | .fp => .block 2 #[]

instance : Encode KeccakOutputCells where
  encode | .one => .block 0 #[] | .two => .block 1 #[] | .all => .block 2 #[]

instance : Encode LeanIsaInstruction where
  encode
    | .xor a b c => .block 0 #[encode a, encode b, encode c]
    | .mulNative a b c => .block 1 #[encode a, encode b, encode c]
    | .setConstant o k => .block 2 #[encode o, encode k]
    | .deref a b c m => .block 3 #[encode a, encode b, encode c, encode m]
    | .jump c d f => .block 4 #[encode c, encode d, encode f]
    | .keccak om t b c o i j n =>
      .block 5 #[encodeFiniteFunction om, encode t, encode b, encode c, encode o, encode i,
        encode j, encode n]

instance : Encode Semantics.LeanIsaProgram :=
  ⟨fun p ↦ .block 0 #[encode p.logSize, encodeFiniteFunction p.instructions]⟩

instance : Encode Opening :=
  ⟨fun o ↦ .block 0 #[encode o.leafIndex, encode o.leaf, encode o.path]⟩

instance : Encode Proof := ⟨fun π ↦ .block 0 #[encode π.stream, encode π.openings]⟩

instance {program : Semantics.LeanIsaProgram} : Encode (Execution program) :=
  ⟨fun execution ↦ .block 0 #[encode execution.logMemorySize,
    encodeFiniteFunction execution.memory, encode execution.stepCount]⟩

/-- **The extractor's input**: the program, the public input, the transcript's permutation
queries, the proof. -/
def encodeLeanVmKnowledgeExtractorInput (program : Semantics.LeanIsaProgram) (input : PublicInput)
    (transcript : OracleQueryLog) (proof : Proof) : Value :=
  .block 0 #[encode program, encode input, encode (permutationQueries transcript), encode proof]

/-- A word of `E` from its encoding (each limb modulo `2^64`). -/
def decodeExtensionElement : Value → Option E
  | .block 0 ⟨[.nat a, .nat b]⟩ => some (E.ofLimbs (K.ofLane a.toUInt64) (K.ofLane b.toUInt64))
  | _ => none

/-- **An execution from its encoding**: the memory's log-size `κ`, its `2^κ` words, the steps;
`none` on anything else. -/
def decodeExecution (program : Semantics.LeanIsaProgram) : Value → Option (Execution program)
  | .block 0 ⟨[.nat κ, .block 0 mem, .nat steps]⟩ =>
    match (mem.toList.mapM decodeExtensionElement) with
    | some words =>
      if h : words.length = 2 ^ κ then
        some ⟨κ, fun i ↦ words[i.val]'(by rw [h]; exact i.isLt), steps⟩
      else none
    | none => none
  | _ => none

/-! ## The extractor's budget -/

/-- **The extractor's budget**, for a proof announcing a stack of `2^μ` elements
(`stackLog = μ`) and a transcript of `N = permutationQueryCount` permutation queries: the most the
extractor's run may cost, in the machine's price, `2^61 + 2^(2μ + 12) + (N + 2^30)·L²·(2^18 + 16L)`,
`L = log₂(N + 2) + 3`. `lean_vm` proves the compiled extractor's price within it at every shape the
replay admits (stack log-size `16` to `30`, rate exponent `1` to `4`, memory and program log-sizes
at most `30`). -/
def leanVmKnowledgeExtractorBudget (stackLog permutationQueryCount : ℕ) : ℕ :=
  let L := Nat.log2 (permutationQueryCount + 2) + 3
  2 ^ 61 + 2 ^ (2 * stackLog + 12) + (permutationQueryCount + 2 ^ 30) * L ^ 2 * (2 ^ 18 + 16 * L)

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
extractor's size and a slack of `120` (`statement.tex`, *The zkVM*, says why). -/
def leanVmKnowledgeExtractorSizeBound : ℕ := 29655

/-- **The extractor a program computes**: the program, of size at most
`leanVmKnowledgeExtractorSizeBound`, run on the encoded statement, transcript and proof
(`encodeLeanVmKnowledgeExtractorInput`) within the budget at the transcript's number of permutation
queries and the stack size the proof announces (`leanVmKnowledgeExtractorBudget`,
`announcedStackLog`), its output parsed as an execution (`decodeExecution`);
`none` if the program is larger, or the run fails, exceeds its budget, or outputs no execution's
encoding, which an accepted proof makes a break of `KnowledgeSoundness`. -/
def extractorComputedBy (knowledgeExtractorProgram : Machine.Program) : StraightLineExtractor :=
  fun program input transcript proof ↦
    (Machine.outputWithin knowledgeExtractorProgram leanVmKnowledgeExtractorSizeBound
        (Machine.leanVmKnowledgeExtractorBudget (Machine.announcedStackLog program proof)
          (permutationQueries transcript).length)
        (Machine.encodeLeanVmKnowledgeExtractorInput program input transcript proof)).bind
          (Machine.decodeExecution program)

end

end LeanVM
