module

public import Statement.LeanVm

/-!
# The cost machine and the extractor a program computes

**The machine.** A first-order functional language with prices. A program is an array of function
bodies, function `0` the entry; a body reads its arguments and bound values by position, calls
functions, builds and applies closures, builds and inspects constructors, and runs primitive
operations on natural numbers and arrays. Values are immutable, so they are shared, not copied (an
array's update copies it). A program carries its literals, counted in its size; its only runtime
data is its input. `runMachineProgram` runs it; `outputWithin` bounds its size and its price.

**The prices** are trusted, not a hypothesis: they give the budgets of `KnowledgeSoundness
(extractorComputedBy P)` and `GuestKnowledgeSoundness` their meaning. A step costs what a 64-bit
machine pays for it, at least `1`: a position, a field or an array's entry `1`; each value put in
the environment (by a `let`, a `case`'s fields, a closure's captured values) `1`, a call's arguments
by their terms, each at least `1`; a constructor, closure or new array `1` and its entries; an
operation on natural numbers its 64-bit limbs (`limbCount`), schoolbook for a product, quotient,
remainder or carry-less product. An array's entry is read at `1` whatever its index: an array of
`2^64` entries costs at least `2^64` to build. `statement.tex` (*The zkVM*) says what the size
bounds and budgets exclude.
-/

namespace LeanVM.Cost

@[expose] public section

/-- The machine's values. -/
inductive MachineValue where
  /-- A natural number, of any size. -/
  | nat (n : ℕ)
  /-- A constructor: its tag and its fields. -/
  | constructor (tag : ℕ) (fields : List MachineValue)
  /-- An array. -/
  | array (entries : Array MachineValue)
  /-- A closure: function `functionIndex` with its first arguments. -/
  | closure (functionIndex : ℕ) (capturedArguments : List MachineValue)
  deriving Inhabited, BEq, Repr

/-- `false` and `true`: the constructors of tags `0` and `1`. -/
def MachineValue.ofBool (b : Bool) : MachineValue := .constructor (if b then 1 else 0) []

/-- A list: `nil` the constructor of tag `0`, `cons` of tag `1`. -/
def MachineValue.ofList : List MachineValue → MachineValue
  | [] => .constructor 0 []
  | x :: xs => .constructor 1 [x, MachineValue.ofList xs]

/-- The elements of a list value. -/
def MachineValue.toList? : MachineValue → Option (List MachineValue)
  | .constructor 0 [] => some []
  | .constructor 1 [x, xs] => (MachineValue.toList? xs).map (x :: ·)
  | _ => none

/-- The limbs of 64 bits of a natural number, at least one. -/
def limbCount (n : ℕ) : ℕ := n.log2 / 64 + 1

/-- The primitive operations, on natural numbers and arrays. -/
inductive PrimitiveOperation where
  /-- `and`, `or`, `xor`, the shifts, `+`, truncated `−`, `=`, `<`. -/
  | bitwiseAnd | bitwiseOr | bitwiseXor | shiftLeft | shiftRight | add | truncatedSubtract
  | equal | lessThan
  /-- `·`, `/`, `%` (by `0`: `0` and `a`, as Lean's), the carry-less product (the product of
  `a` and `b` read as polynomials over `GF(2)`: `carryless`, whose loop runs once per
  bit of `b`, its fuel). -/
  | multiply | divide | modulo | carrylessMultiply
  /-- An array's size; its entry `i` or a default. -/
  | arraySize | arrayGet
  /-- A copy with entry `i` set (unchanged out of bounds), with one entry appended. -/
  | arraySet | arrayPush
  /-- An array from a list; a list from an array; two arrays appended; entries `[i, j)`; `n`
  copies of a value. -/
  | arrayOfList | arrayToList | arrayAppend | arrayExtract | arrayReplicate
  deriving DecidableEq, Repr

/-- The result `r` of an operation reading `a` and `b` once: the limbs it reads or writes, the
larger count. -/
def linearlyPricedResult (r a b : ℕ) : Option (MachineValue × ℕ) :=
  some (.nat r, max (limbCount r) (max (limbCount a) (limbCount b)))

/-- The result `r` of an operation pairing each limb of `a` with each limb of `b`: the product of
their counts, at least the limbs it writes. -/
def quadraticallyPricedResult (r a b : ℕ) : Option (MachineValue × ℕ) :=
  some (.nat r, max (limbCount r) (limbCount a * limbCount b))

/-- A primitive's value and price on its arguments, or `none` on a misuse. -/
def PrimitiveOperation.apply : PrimitiveOperation → List MachineValue → Option (MachineValue × ℕ)
  | .bitwiseAnd, [.nat a, .nat b] => linearlyPricedResult (a &&& b) a b
  | .bitwiseOr, [.nat a, .nat b] => linearlyPricedResult (a ||| b) a b
  | .bitwiseXor, [.nat a, .nat b] => linearlyPricedResult (a ^^^ b) a b
  | .shiftLeft, [.nat a, .nat k] => linearlyPricedResult (a <<< k) a k
  | .shiftRight, [.nat a, .nat k] => linearlyPricedResult (a >>> k) a k
  | .add, [.nat a, .nat b] => linearlyPricedResult (a + b) a b
  | .truncatedSubtract, [.nat a, .nat b] => linearlyPricedResult (a - b) a b
  | .equal, [.nat a, .nat b] => some (.ofBool (decide (a = b)), max (limbCount a) (limbCount b))
  | .lessThan, [.nat a, .nat b] => some (.ofBool (decide (a < b)), max (limbCount a) (limbCount b))
  | .multiply, [.nat a, .nat b] => quadraticallyPricedResult (a * b) a b
  | .divide, [.nat a, .nat b] => quadraticallyPricedResult (a / b) a b
  | .modulo, [.nat a, .nat b] => quadraticallyPricedResult (a % b) a b
  | .carrylessMultiply, [.nat a, .nat b] =>
    quadraticallyPricedResult (Protocol.Verifier.carryless a b) a b
  | .arraySize, [.array xs] => some (.nat xs.size, 1)
  | .arrayGet, [.array xs, .nat i, d] => some (xs.getD i d, 1)
  | .arraySet, [.array xs, .nat i, v] => some (.array (xs.setIfInBounds i v), xs.size + 1)
  | .arrayPush, [.array xs, v] => some (.array (xs.push v), xs.size + 2)
  | .arrayOfList, [l] => (MachineValue.toList? l).map fun xs ↦ (.array xs.toArray, xs.length + 1)
  | .arrayToList, [.array xs] => some (.ofList xs.toList, 3 * xs.size + 1)
  | .arrayAppend, [.array xs, .array ys] => some (.array (xs ++ ys), xs.size + ys.size + 1)
  | .arrayExtract, [.array xs, .nat i, .nat j] =>
    some (.array (xs.extract i j), (xs.extract i j).size + 1)
  | .arrayReplicate, [.nat n, v] => some (.array (Array.replicate n v), n + 1)
  | _, _ => none

/-- The language's terms. -/
inductive Term where
  /-- The value at position `position` of the environment. -/
  | position (position : ℕ)
  /-- A literal value (part of the program). -/
  | literal (value : MachineValue)
  /-- A primitive operation on the values of the terms. -/
  | primitive (operation : PrimitiveOperation) (args : List Term)
  /-- A constructor of the values of the terms. -/
  | constructor (tag : ℕ) (args : List Term)
  /-- Field `fieldIndex` of a constructor. -/
  | field (fieldIndex : ℕ) (term : Term)
  /-- A `match`: `term`'s value is a constructor of tag `k`; run alternative `k`, its fields at
  positions `0, 1, …` and the environment after them. -/
  | case (term : Term) (alternatives : List Term)
  /-- The body with the value of `term` in front of the environment. -/
  | letIn (term body : Term)
  /-- A call of function `functionIndex` on the values of the terms. -/
  | call (functionIndex : ℕ) (args : List Term)
  /-- A closure of function `functionIndex` with the values of the terms as its first arguments. -/
  | closure (functionIndex : ℕ) (args : List Term)
  /-- A closure applied to the values of the terms. -/
  | applyClosure (term : Term) (args : List Term)
  deriving Inhabited

/-- A program: the function bodies; function `0` is the entry. -/
abbrev MachineProgram := Array Term

mutual

/-- A term's value and price in an environment, with `fuel` nested calls at most. -/
def evaluateTerm (program : MachineProgram) :
    ℕ → List MachineValue → Term → Option (MachineValue × ℕ)
  | _, env, .position i => env[i]?.map (·, 1)
  | _, _, .literal v => some (v, 1)
  | n, env, .primitive o ts => do
    let (vs, c) ← evaluateTerms program n env ts
    let (v, d) ← o.apply vs
    pure (v, c + d)
  | n, env, .constructor k ts => do
    let (vs, c) ← evaluateTerms program n env ts
    pure (.constructor k vs, c + vs.length + 1)
  | n, env, .field i t => do
    let (v, c) ← evaluateTerm program n env t
    match v with
    | .constructor _ fs => fs[i]?.map (·, c + 1)
    | _ => none
  | n, env, .case t alts => do
    let (v, c) ← evaluateTerm program n env t
    match v with
    | .constructor k fs =>
      match _h : alts[k]? with
      | some a => do
        let (w, d) ← evaluateTerm program n (fs ++ env) a
        pure (w, c + d + fs.length + 1)
      | none => none
    | _ => none
  | n, env, .letIn t b => do
    let (v, c) ← evaluateTerm program n env t
    let (w, d) ← evaluateTerm program n (v :: env) b
    pure (w, c + d + 1)
  | n, env, .call f ts => do
    let (vs, c) ← evaluateTerms program n env ts
    let (w, d) ← evaluateFunctionBody program n f vs
    pure (w, c + d + 1)
  | n, env, .closure f ts => do
    let (vs, c) ← evaluateTerms program n env ts
    pure (.closure f vs, c + vs.length + 1)
  | n, env, .applyClosure t ts => do
    let (g, c) ← evaluateTerm program n env t
    let (vs, d) ← evaluateTerms program n env ts
    match g with
    | .closure f us => do
      let (w, e) ← evaluateFunctionBody program n f (us ++ vs)
      pure (w, c + d + e + us.length + 1)
    | _ => none
termination_by n _ t => (n, sizeOf t)
decreasing_by
  all_goals
    (try have := List.sizeOf_lt_of_mem (List.mem_of_getElem? ‹_[_]? = some _›))
    decreasing_tactic

/-- The terms' values, in order, and their total price. -/
def evaluateTerms (program : MachineProgram) :
    ℕ → List MachineValue → List Term → Option (List MachineValue × ℕ)
  | _, _, [] => some ([], 0)
  | n, env, t :: ts => do
    let (v, c) ← evaluateTerm program n env t
    let (vs, d) ← evaluateTerms program n env ts
    pure (v :: vs, c + d)
termination_by n _ ts => (n, sizeOf ts)

/-- Function `f`'s body on the arguments `vs`, one call deeper. -/
def evaluateFunctionBody (program : MachineProgram) :
    ℕ → ℕ → List MachineValue → Option (MachineValue × ℕ)
  | 0, _, _ => none
  | n + 1, f, vs => match program[f]? with
    | some b => evaluateTerm program n vs b
    | none => none
termination_by n _ _ => (n, 0)

end

/-- **A run**: function `0` on the input `input`, with `fuel` nested calls at most below it: its
value and price, the sum of its steps' prices, or `none` when the run misuses a value (a primitive
on the wrong kind of value, a missing variable, field, alternative or function) or nests deeper. A
misuse is a failure, never undefined behavior. -/
def runMachineProgram (program : MachineProgram) (fuel : ℕ) (input : MachineValue) : Option
    (MachineValue × ℕ) :=
  evaluateFunctionBody program (fuel + 1) 0 [input]

/-! ## Size

A tag, a position, a field index and a function index count one with their node, whatever their
number: the machine only looks them up (in the environment, the fields, a `case`'s alternatives,
the program) or compares a tag with a constant (`nil`, `cons`); no primitive reads one as a
number. -/

mutual

/-- A value's size: one per constructor, array and closure, and a natural number's limbs. -/
def MachineValue.size : MachineValue → ℕ
  | .nat n => limbCount n
  | .constructor _ fs => MachineValue.sizeList fs + 1
  | .array xs => MachineValue.sizeList xs.toList + 1
  | .closure _ us => MachineValue.sizeList us + 1

/-- The sizes of the values. -/
def MachineValue.sizeList : List MachineValue → ℕ
  | [] => 0
  | v :: vs => v.size + MachineValue.sizeList vs

end

mutual

/-- A term's size: one per node, and literals by their size. -/
def Term.size : Term → ℕ
  | .position _ => 1
  | .literal v => v.size + 1
  | .primitive _ ts | .constructor _ ts | .call _ ts | .closure _ ts => Term.sizeList ts + 1
  | .field _ t => t.size + 1
  | .case t alts => t.size + Term.sizeList alts + 1
  | .letIn t b => t.size + b.size + 1
  | .applyClosure t ts => t.size + Term.sizeList ts + 1

/-- The sizes of the terms. -/
def Term.sizeList : List Term → ℕ
  | [] => 0
  | t :: ts => t.size + Term.sizeList ts

end

/-- A program's size: the sizes of its bodies. -/
def MachineProgram.size (program : MachineProgram) : ℕ := (program.toList.map Term.size).sum

/-- **The output within a size bound and a budget**: `program`'s value on `input` if `program`'s
size is at most `sizeBound` (`MachineProgram.size`) and its run costs at most `budget`; `none`
otherwise. Each call costs at least `1`, so the fuel `budget` never fails a run of price at most
`budget`. -/
def outputWithin (program : MachineProgram) (sizeBound budget : ℕ) (input : MachineValue) :
    Option MachineValue :=
  if MachineProgram.size program ≤ sizeBound then
    match runMachineProgram program budget input with
    | some (v, c) => if c ≤ budget then some v else none
    | none => none
  else none

/-! ## The encoding -/

/-- A machine encoding of `α`. -/
class MachineEncoding (α : Type) where
  /-- The value of `a`. -/
  encodeValue : α → MachineValue

export MachineEncoding (encodeValue)

open LeanVM.Parameters LeanVM.Semantics Common LeanVM.Protocol.Compile

instance : MachineEncoding UInt64 := ⟨fun x ↦ .nat x.toNat⟩
instance : MachineEncoding ℕ := ⟨.nat⟩
instance {n : ℕ} : MachineEncoding (Fin n) := ⟨fun i ↦ .nat i.val⟩
instance : MachineEncoding Bool := ⟨MachineValue.ofBool⟩
/-- A bit vector: its number. -/
instance {w : ℕ} : MachineEncoding (BitVec w) := ⟨fun v ↦ .nat v.toNat⟩
instance : MachineEncoding K := ⟨fun a ↦ .nat a.lane.toNat⟩
instance : MachineEncoding E :=
  ⟨fun x ↦ .constructor 0 [encodeValue (x.limb 0), encodeValue (x.limb 1)]⟩

instance {α : Type} [MachineEncoding α] : MachineEncoding (List α) :=
  ⟨fun l ↦ .ofList (l.map encodeValue)⟩

instance {α β : Type} [MachineEncoding α] [MachineEncoding β] : MachineEncoding (α × β) :=
  ⟨fun p ↦ .constructor 0 [encodeValue p.1, encodeValue p.2]⟩

/-- An option: `none` the constructor of tag `0`, `some a` of tag `1`. -/
instance {α : Type} [MachineEncoding α] : MachineEncoding (Option α) where
  encodeValue | none => .constructor 0 [] | some a => .constructor 1 [encodeValue a]

instance {α : Type} [MachineEncoding α] {n : ℕ} : MachineEncoding (Vector α n) :=
  ⟨fun v ↦ .array (v.toArray.map encodeValue)⟩

/-- A function of a finite domain, as the array of its values. -/
def encodeFiniteFunction {α : Type} [MachineEncoding α] {n : ℕ} (f : Fin n → α) : MachineValue :=
  .array (Array.ofFn fun i ↦ encodeValue (f i))

/-- A function of a finite domain: the array of its values. -/
instance {α : Type} [MachineEncoding α] {n : ℕ} : MachineEncoding (Fin n → α) :=
  ⟨encodeFiniteFunction⟩

instance {S : Type} [MachineEncoding S] : MachineEncoding (PermutationQuery S) where
  encodeValue
    | .forward x => .constructor 0 [encodeValue x]
    | .inverse y => .constructor 1 [encodeValue y]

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

instance : MachineEncoding Opening := ⟨fun o ↦ .constructor 0 [encodeValue o.leafIndex,
    encodeValue o.leaf, encodeValue o.path]⟩

instance : MachineEncoding Proof :=
  ⟨fun π ↦ .constructor 0 [encodeValue π.stream, encodeValue π.openings]⟩

instance {program : Semantics.LeanIsaProgram} : MachineEncoding (Execution program) :=
  ⟨fun execution ↦ .constructor 0 [encodeValue execution.logMemorySize,
    encodeFiniteFunction execution.memory, encodeValue execution.stepCount]⟩

/-- **The extractor's input**: the program, the public input, the transcript's permutation
queries, the proof. -/
def encodeLeanVmKnowledgeExtractorInput (program : Semantics.LeanIsaProgram) (input : PublicInput)
    (transcript : OracleQueryLog) (proof : Proof) : MachineValue :=
  .constructor 0 [encodeValue program, encodeValue input,
    encodeValue (permutationQueries transcript), encodeValue proof]

/-- A word of `E` from its encoding (each limb modulo `2^64`). -/
def decodeExtensionElement : MachineValue → Option E
  | .constructor 0 [.nat a, .nat b] => some (E.ofLimbs (K.ofLane a.toUInt64) (K.ofLane b.toUInt64))
  | _ => none

/-- **An execution from its encoding**: the memory's log-size `κ`, its `2^κ` words, the steps;
`none` on anything else. -/
def decodeExecution (program : Semantics.LeanIsaProgram) : MachineValue → Option (Execution program)
  | .constructor 0 [.nat κ, .array mem, .nat steps] =>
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
extractor's run may cost, in the machine's price, `2^58 + 2^(2μ + 9) + (N + 2^30)·L²·(2^15 + 2L)`,
`L = log₂(N + 2) + 3`. `lean_vm` proves the compiled extractor's price within it at every shape the
replay admits (stack log-size `16` to `30`, rate exponent `1` to `4`, memory and program log-sizes
at most `30`). -/
def leanVmKnowledgeExtractorBudget (stackLog permutationQueryCount : ℕ) : ℕ :=
  let L := Nat.log2 (permutationQueryCount + 2) + 3
  2 ^ 58 + 2 ^ (2 * stackLog + 9) + (permutationQueryCount + 2 ^ 30) * L ^ 2 * (2 ^ 15 + 2 * L)

/-- The stack log-size a proof of `program` announces (`Verifier.announcedLayoutAndRate`), `0` if
it announces none. -/
def announcedStackLog (program : Semantics.LeanIsaProgram) (proof : Protocol.Compile.Proof) : ℕ :=
  ((Protocol.Verifier.announcedLayoutAndRate (bytecodeWords program) proof.stream).map
    (·.1.stackLog)).getD 0

end

end LeanVM.Cost

/-! ## The extractor a program computes -/

namespace LeanVM

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Common

@[expose] public section

/-- **The bound on the extractor program's size** (`MachineProgram.size`): the compiled extractor's
size and a slack of `120` (`statement.tex`, *The zkVM*, says why). -/
def leanVmKnowledgeExtractorSizeBound : ℕ := 25353

/-- **The extractor a program computes**: the program, of size at most
`leanVmKnowledgeExtractorSizeBound`, run on the encoded statement, transcript and proof
(`encodeLeanVmKnowledgeExtractorInput`) within the budget at the transcript's number of permutation
queries and the stack size the proof announces (`leanVmKnowledgeExtractorBudget`,
`announcedStackLog`), its output parsed as an execution (`decodeExecution`);
`none` if the program is larger, or the run fails, exceeds its budget, or outputs no execution's
encoding, which an accepted proof makes a break of `KnowledgeSoundness`. -/
def extractorComputedBy (knowledgeExtractorProgram : Cost.MachineProgram) : StraightLineExtractor :=
  fun program input transcript proof ↦
    (Cost.outputWithin knowledgeExtractorProgram leanVmKnowledgeExtractorSizeBound
        (Cost.leanVmKnowledgeExtractorBudget (Cost.announcedStackLog program proof)
          (permutationQueries transcript).length)
        (Cost.encodeLeanVmKnowledgeExtractorInput program input transcript proof)).bind
          (Cost.decodeExecution program)

end

end LeanVM
