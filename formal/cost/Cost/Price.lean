module

public import Cost.Lang

/-!
# The prices of the RAM's constructs

The heap stays below `heapCap = 2^(64·A)`, so every heap address, frame slot and record field has
at most `A = 3` limbs, and each construct's code (`Cost/Compile.lean`) costs at most a fixed
expression in `A` and its operands' values: its price here. A price is an upper bound of every run
of the construct's own code (the operand fetches, the body, the write of the value), its children
excluded; the core rules (`Cost/Rules/Core*.lean`) prove each bound, and a compiled function's
price (`f.price`) is the sum of its constructs' prices.

A leaf (a position, a literal, a constructor without fields) has no code: its consumer fetches its
operand (`fetch`, a slot's address and `load`). A leaf compiled into a destination (a `let`'s
body, a `case`'s alternative, a body) costs `leaf`, which the enclosing `letIn`, `case` and `body`
pay.
-/

namespace Cost.Ram

open Cost.Ram.Lang
open Cost.Ram.Lang (PrimitiveOperation)
open Cost.Machine
open Cost.Machine (Op limbs)

@[expose] public section

/-- The limbs of a heap address. -/
def A : ℕ := 3

/-- The heap's bound: every address the compiled code computes is below it, but the
dictionary's. -/
def heapCap : ℕ := 2 ^ (64 * A)

namespace Price

/-- An operand into a register: a slot's address (`add`) and `load`, or a `const`. -/
def fetch : ℕ := 2 * A

/-- A register into the destination: a slot's address and `store`, or `rRes`'s. -/
def put : ℕ := 2 * A

/-- A leaf into a destination: `fetch`, `put`. -/
def leaf : ℕ := fetch + put

/-- A constructor of `n` fields: its tag, each field fetched and stored, the pointer put, `rHP`
moved. -/
def ctor (n : ℕ) : ℕ := 4 * A * n + 4 * A + 1

/-- A closure of `n` captured values: its entry, its count, each value fetched and stored, the
pointer put, `rHP` moved. -/
def closure (n : ℕ) : ℕ := 4 * A * n + 6 * A + 2

/-- A field: the record fetched, the field's address and `load`, put. -/
def field : ℕ := 6 * A

/-- A `let`: its body may be a leaf. -/
def letIn : ℕ := leaf

/-- A `case` alternative's `n` fields, each loaded and put into a slot. -/
def fields (n : ℕ) : ℕ := 4 * A * n

@[simp] theorem fields_zero : fields 0 = 0 := rfl

/-- A `case` but its fields: the record fetched, its tag loaded, the dispatch (at most `6`), the
jump to the end, the alternative's body as a leaf. -/
def case : ℕ := 3 * A + 8 + leaf

/-- A call of `n` arguments: each argument fetched and stored in the callee's frame, the frame
pointer and the return address stored, the jump, the result put. -/
def call (n : ℕ) : ℕ := 4 * A * n + 6 * A + 3

/-- A body, from its entry to its return: the prologue, the return, the term as a leaf. -/
def body : ℕ := 4 * A + 1 + leaf

/-- A closure's `m` captured values, copied into the callee's frame (`copyLoopI`). -/
def capture (m : ℕ) : ℕ := (5 * A + 2) * m

/-- A closure applied to `n` arguments, its captured values but: the closure fetched, its header
read, the copy loop's entry and exit, each argument fetched and stored, the call, the result
put. -/
def apply (n : ℕ) : ℕ := 4 * A * n + 15 * A + 6

/-- A scalar primitive's own operations on `a` and `b` (`primBodyI`). -/
def opBody : PrimitiveOperation → ℕ → ℕ → ℕ
  | .bitwiseAnd, a, b => Op.price .and a b
  | .bitwiseXor, a, b => Op.price .xor a b
  | .shiftLeft, a, b => Op.price .shiftLeft a b
  | .shiftRight, a, b => Op.price .shiftRight a b
  | .add, a, b => Op.price .add a b
  | .truncatedSubtract, a, b => Op.price .sub a b
  | .multiply, a, b => Op.price .mul a b
  | .divide, a, b => Op.price .div a b
  | .carrylessMultiply, a, b => Op.price .carrylessMultiply a b
  | .bitwiseOr, a, b => Op.price .xor a b + Op.price .and a b + Op.price .xor (a ^^^ b) (a &&& b)
  | .modulo, a, b => Op.price .div a b + Op.price .mul b (a / b) + Op.price .sub a (b * (a / b))
  | .equal, a, b => Op.price .xor a b + 3
  | .lessThan, a, b => Op.price .lessThan a b + 2
  | _, _, _ => 0

/-- A scalar primitive on `a` and `b`: both fetched, its operations, the result put. -/
def op (o : PrimitiveOperation) (a b : ℕ) : ℕ := 2 * fetch + opBody o a b + put

/-- An array's size. -/
def arrSize : ℕ := fetch + A + put

/-- An array's entry or the default. -/
def arrGet : ℕ := 3 * fetch + 5 * A + 2 + put

/-- An array from a list of `n` values: a record at `rHP`, one round per value. -/
def arrOfList (n : ℕ) : ℕ := (7 * A + 4) * n + 10 * A + 4

/-- A list from an array of `n` entries: a cons record per entry, from the last. -/
def arrToList (n : ℕ) : ℕ := (10 * A + 2) * n + 8 * A + 5

/-- `n` copies of a value. -/
def arrReplicate (n : ℕ) : ℕ := (3 * A + 2) * n + 11 * A + 4

/-- The dictionary's cell of key `k`: `k + 1`, the shift, at `limbs (k + 1) + A` limbs. -/
def dictCell (k : ℕ) : ℕ := limbs (k + 1) + 1 + (limbs (k + 1) + A)

/-- The dictionary's value at `k`: the key fetched, its cell's address, `load`, put. -/
def dictGet (k : ℕ) : ℕ := fetch + dictCell k + (limbs (k + 1) + A) + put

/-- The dictionary's key `k` set: the key and the value fetched, the cell's address, `store`,
the dictionary's token put. -/
def dictSet (k : ℕ) : ℕ := 2 * fetch + dictCell k + (limbs (k + 1) + A) + put

end Price

end

end Cost.Ram
