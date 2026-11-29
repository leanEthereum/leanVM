module

public import LeanVM.Cost.Machine
public import LeanVM.Machine.Spec

/-!
# The compiler's machine translated to the statement's

The compiler's machine (`LeanVM.Cost`, `Cost/Machine.lean`) has constructors, arrays and closures,
`field`, `equal`, `bitwiseOr`, `modulo` and `arrayPush`; the statement's (`LeanVM.Machine`) has
none of them. `translate P` is `P` on the statement's machine:

* a constructor and an array are blocks (an array of tag `0`), a field a block's `get`;
* a closure is a block whose tag is its key, the function and the count of captured values
  (`Layout.keys`, every closure the program builds); applying it calls the dispatcher of its
  arity (`applyBody`), which matches on the key and calls the function on the captured values,
  then the arguments (defunctionalization);
* `bitwiseOr`, `equal` and `modulo` call three helpers after the program's bodies (`orBody`,
  `eqBody`, `modBody`); `arrayPush` appends a block of one value; `arrayExtract`, which no compiled
  program uses, is not translated (`Supported`).

Function `f` of `P` is function `f` of `translate P`; the helpers and the dispatchers follow.
-/

namespace LeanVM.Machine

open LeanVM.Cost (MachineValue PrimitiveOperation MachineProgram)

@[expose] public section

/-! ## The layout -/

mutual

/-- The keys of the closures a term builds: each closure's function and its captured count. -/
def closureKeys : Cost.Term → List (ℕ × ℕ)
  | .position _ | .literal _ => []
  | .primitive _ ts | .constructor _ ts | .call _ ts => closureKeysList ts
  | .field _ t => closureKeys t
  | .case t alts => closureKeys t ++ closureKeysList alts
  | .letIn t b => closureKeys t ++ closureKeys b
  | .closure f ts => (f, ts.length) :: closureKeysList ts
  | .applyClosure t ts => closureKeys t ++ closureKeysList ts

/-- The keys of the terms' closures. -/
def closureKeysList : List Cost.Term → List (ℕ × ℕ)
  | [] => []
  | t :: ts => closureKeys t ++ closureKeysList ts

end

mutual

/-- The arities at which a term applies closures. -/
def applyArities : Cost.Term → List ℕ
  | .position _ | .literal _ => []
  | .primitive _ ts | .constructor _ ts | .call _ ts | .closure _ ts => applyAritiesList ts
  | .field _ t => applyArities t
  | .case t alts => applyArities t ++ applyAritiesList alts
  | .letIn t b => applyArities t ++ applyArities b
  | .applyClosure t ts => ts.length :: (applyArities t ++ applyAritiesList ts)

/-- The arities of the terms' applications. -/
def applyAritiesList : List Cost.Term → List ℕ
  | [] => []
  | t :: ts => applyArities t ++ applyAritiesList ts

end

/-- Where the translation puts what it adds: the closures' keys, the dispatchers' arities, and the
index of the first helper (the program's size). -/
structure Layout where
  /-- The closures' keys. -/
  keys : List (ℕ × ℕ)
  /-- The arities of the dispatchers. -/
  arities : List ℕ
  /-- The index of the first helper. -/
  base : ℕ

/-- A program's layout: its closures' keys and its applications' arities, without repeats. -/
def Layout.ofProgram (P : MachineProgram) : Layout :=
  ⟨(P.toList.flatMap closureKeys).dedup, (P.toList.flatMap applyArities).dedup, Array.size P⟩

/-- The dispatcher of arity `n`. -/
def Layout.applyFn (L : Layout) (n : ℕ) : ℕ := L.base + 3 + L.arities.idxOf n

/-! ## Values -/

mutual

/-- A value on the statement's machine: a constructor and an array a block, a closure the block of
its key. -/
def trValue (keys : List (ℕ × ℕ)) : MachineValue → Value
  | .nat n => .nat n
  | .constructor k fs => .block k (trValues keys fs).toArray
  | .array xs => .block 0 (trValues keys xs.toList).toArray
  | .closure f us => .block (keys.idxOf (f, us.length)) (trValues keys us).toArray

/-- The values on the statement's machine. -/
def trValues (keys : List (ℕ × ℕ)) : List MachineValue → List Value
  | [] => []
  | v :: vs => trValue keys v :: trValues keys vs

end

/-! ## Terms -/

/-- `a ||| b`, as `(a ^^^ b) ^^^ (a &&& b)`. -/
def orBody : Term := .op .xor [.op .xor [.var 0, .var 1], .op .and [.var 0, .var 1]]

/-- `a = b`, as `(a ^^^ b) < 1`. -/
def eqBody : Term := .op .lessThan [.op .xor [.var 0, .var 1], .lit (.nat 1)]

/-- `a % b`, as `a - b · (a / b)`. -/
def modBody : Term := .op .sub [.var 0, .op .mul [.var 1, .op .div [.var 0, .var 1]]]

/-- The dispatcher of arity `n`: on a closure's block, the call of its function on the captured
values, then the arguments. -/
def applyBody (keys : List (ℕ × ℕ)) (n : ℕ) : Term :=
  .case (.var 0) (keys.map fun (f, m) ↦
    .call f ((List.range m).map .var ++ (List.range n).map fun i ↦ .var (m + 1 + i)))

/-- An operation on the translated terms. -/
def trPrim (L : Layout) : PrimitiveOperation → List Term → Term
  | .bitwiseAnd, ts => .op .and ts
  | .bitwiseOr, ts => .call L.base ts
  | .bitwiseXor, ts => .op .xor ts
  | .shiftLeft, ts => .op .shiftLeft ts
  | .shiftRight, ts => .op .shiftRight ts
  | .add, ts => .op .add ts
  | .truncatedSubtract, ts => .op .sub ts
  | .equal, ts => .call (L.base + 1) ts
  | .lessThan, ts => .op .lessThan ts
  | .multiply, ts => .op .mul ts
  | .divide, ts => .op .div ts
  | .modulo, ts => .call (L.base + 2) ts
  | .carrylessMultiply, ts => .op .carrylessMultiply ts
  | .arraySize, ts => .op .size ts
  | .arrayGet, ts => .op .get ts
  | .arraySet, ts => .op .set ts
  | .arrayPush, [t, u] => .op .append [t, .op (.make 0) [u]]
  | .arrayPush, ts => .op .append ts
  | .arrayOfList, ts => .op .ofList ts
  | .arrayToList, ts => .op .toList ts
  | .arrayAppend, ts => .op .append ts
  | .arrayExtract, ts => .case (.lit (.nat 0)) ts
  | .arrayReplicate, ts => .op .replicate ts

mutual

/-- A term on the statement's machine. -/
def trTerm (L : Layout) : Cost.Term → Term
  | .position i => .var i
  | .literal v => .lit (trValue L.keys v)
  | .primitive o ts => trPrim L o (trTerms L ts)
  | .constructor k ts => .op (.make k) (trTerms L ts)
  | .field i t => .op .get [trTerm L t, .lit (.nat i), .lit (.nat 0)]
  | .case t alts => .case (trTerm L t) (trTerms L alts)
  | .letIn t b => .letIn (trTerm L t) (trTerm L b)
  | .call f ts => .call f (trTerms L ts)
  | .closure f ts => .op (.make (L.keys.idxOf (f, ts.length))) (trTerms L ts)
  | .applyClosure t ts => .call (L.applyFn ts.length) (trTerm L t :: trTerms L ts)

/-- The terms on the statement's machine. -/
def trTerms (L : Layout) : List Cost.Term → List Term
  | [] => []
  | t :: ts => trTerm L t :: trTerms L ts

end

/-- **The translated program**: the bodies translated, then the helpers `orBody`, `eqBody`,
`modBody`, then the dispatchers. -/
def translate (P : MachineProgram) : Program :=
  let L := Layout.ofProgram P
  P.map (trTerm L) ++ #[orBody, eqBody, modBody] ++ (L.arities.map (applyBody L.keys)).toArray

/-! ## What the translation covers -/

mutual

/-- A value without closures. -/
def closureFree : MachineValue → Bool
  | .nat _ => true
  | .constructor _ fs => closureFreeList fs
  | .array xs => closureFreeList xs.toList
  | .closure _ _ => false

/-- Values without closures. -/
def closureFreeList : List MachineValue → Bool
  | [] => true
  | v :: vs => closureFree v && closureFreeList vs

end

mutual

/-- A term the translation covers: its literals without closures, and no `arrayExtract`. -/
def supported : Cost.Term → Bool
  | .position _ => true
  | .literal v => closureFree v
  | .primitive o ts => o != .arrayExtract && supportedList ts
  | .constructor _ ts | .call _ ts | .closure _ ts => supportedList ts
  | .field _ t => supported t
  | .case t alts => supported t && supportedList alts
  | .letIn t b => supported t && supported b
  | .applyClosure t ts => supported t && supportedList ts

/-- Terms the translation covers. -/
def supportedList : List Cost.Term → Bool
  | [] => true
  | t :: ts => supported t && supportedList ts

end

/-- **A program the translation covers**: each of its bodies. -/
def Supported (P : MachineProgram) : Prop := P.toList.all supported = true

end

end LeanVM.Machine
