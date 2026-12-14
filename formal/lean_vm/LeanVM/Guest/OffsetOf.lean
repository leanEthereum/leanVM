module

public meta import Lean.Elab.Command
public meta import Lean.Compiler.NoncomputableAttr

/-!
# The guest's blocks in offset form, read off the statement's

`offset_blocks b₁ … bₙ` reads each block `LeanVM.Guest.Data.bᵢ : List LeanIsaInstruction` of the
statement (`Statement/Data/`, imported with `import all`) and adds `bᵢ : List OffsetInstruction` in
the current namespace: `.xor (a i) (a j) (a l)` becomes `.xor i j l`, `.setConstant (a o) (k k0 k1 k2)`
becomes `.set o k0 k1 k2`, a `KECCAK`'s `quad (a m₀) … (a m₃)` and `pair (a x₀) (a x₁)` and a
`RANGE`'s vector literal `#v[a i, …]` their offsets,
and so on, with the statement's own argument terms, so that
`toLeanIsaInstruction` maps the new block back to the statement's up to unfolding `Data.a` and
`Data.k`, which the kernel checks (`LeanVM.Guest.blocks_eq`) without evaluating a power of `g`.
Nothing here is trusted: a wrong block fails that check. The blocks are noncomputable, data for the
kernel and the proofs: compiled code reads the statement's blocks (`LeanVM.Cli.guestFunctions`).
-/

public meta section

namespace LeanVM.Guest.OffsetOf

open Lean Elab Command

/-- The arguments of `f` applied to `n` arguments, or an error. -/
def argsOf (f : Name) (n : Nat) (e : Expr) : Except String (Array Expr) := do
  let e := e.consumeMData
  unless e.isAppOfArity f n do throw s!"not an instruction of the guest's code: {e}"
  return e.getAppArgs

/-- `i` of an operand `a i`. -/
def operand (e : Expr) : Except String Expr := return (← argsOf `LeanVM.Guest.Data.a 1 e)[0]!

/-- The `n` operands of `f (a i₁) … (a iₙ)`, `f` the statement's `quad` or `pair`. -/
def appOperands (f : Name) (n : Nat) (e : Expr) : Except String (Array Expr) := do
  let e := e.consumeMData
  unless e.isAppOfArity f (n + 1) do throw s!"not {n} operands under {f}: {e}"
  e.getAppArgs[1:n + 1].toArray.mapM operand

/-- The elements of a list literal. -/
partial def listElems (e : Expr) : Except String (Array Expr) := do
  let e := e.consumeMData
  if e.isAppOfArity ``List.cons 3 then return #[e.appFn!.appArg!] ++ (← listElems e.appArg!)
  if e.isAppOfArity ``List.nil 1 then return #[]
  throw s!"not a list literal: {e}"

/-- The operands of a vector literal `#v[a i₀, …]`: its array's list's elements. -/
def vectorOperands (e : Expr) : Except String (Array Expr) := do
  let e := e.consumeMData
  unless e.isAppOfArity ``Vector.mk 4 do throw s!"not a vector literal: {e}"
  let arr := e.getAppArgs[2]!.consumeMData
  let l ← if arr.isAppOfArity ``List.toArray 2 then pure arr.appArg!
    else if arr.isAppOfArity ``Array.mk 2 then pure arr.appArg!
    else throw s!"not an array literal: {arr}"
  (← listElems l).mapM operand

/-- The offset form of one instruction of the statement, `.xor (a i) (a j) (a l)` and so on: the
operands' and limbs' terms. -/
def toOffset (e : Expr) : Except String Expr := do
  let e := e.consumeMData
  let isa := `LeanVM.Semantics.LeanIsaInstruction
  let off (c : Name) (xs : Array Expr) := mkAppN (mkConst (`LeanVM.Guest.OffsetInstruction ++ c)) xs
  let .const n _ := e.getAppFn | throw s!"not an instruction of the guest's code: {e}"
  if n == isa ++ `xor || n == isa ++ `mulNative || n == isa ++ `jump then
    let c := if n == isa ++ `xor then `xor else if n == isa ++ `mulNative then `mul else `jump
    return off c (← (← argsOf n 3 e).mapM operand)
  if n == isa ++ `setConstant then
    let xs ← argsOf n 2 e
    let ks ← argsOf `LeanVM.Guest.Data.k 3 xs[1]!
    return off `set #[← operand xs[0]!, ks[0]!, ks[1]!, ks[2]!]
  if n == isa ++ `deref then
    let xs ← argsOf n 4 e
    return off `deref ((← xs[0:3].toArray.mapM operand).push xs[3]!)
  if n == isa ++ `keccak then
    let xs ← argsOf n 7 e
    return off `keccak ((← appOperands `LeanVM.Semantics.quad 4 xs[0]!) ++
      (← xs[1:5].toArray.mapM operand) ++ (← appOperands `LeanVM.Semantics.pair 2 xs[5]!) ++
      #[xs[6]!])
  if n == isa ++ `range then
    return off `range (← vectorOperands (← argsOf n 1 e)[0]!)
  throw s!"not an instruction of the guest's code: {e}"

/-- `e` with its leading `have`s substituted: a long list literal elaborates to nested `have`s of
its segments. -/
partial def unlet (e : Expr) : Expr := match e.consumeMData with
  | .letE _ _ v b _ => unlet (b.instantiate1 v)
  | e => e

/-- The offset form of a block: a list literal of instruction terms. -/
def blockOf (e : Expr) : Except String Expr := do
  let ty := mkConst `LeanVM.Guest.OffsetInstruction
  let mut xs := #[]
  let mut e := unlet e
  while e.isAppOfArity ``List.cons 3 do
    xs := xs.push (← toOffset e.appFn!.appArg!)
    e := unlet e.appArg!
  unless e.isAppOfArity ``List.nil 1 do throw s!"not a list literal: {e}"
  let nil := mkApp (mkConst ``List.nil [0]) ty
  return xs.foldr (fun x l ↦ mkApp3 (mkConst ``List.cons [0]) ty x l) nil

/-- `offset_blocks b₁ … bₙ`: the offset form of the statement's blocks `LeanVM.Guest.Data.bᵢ`. -/
syntax (name := offsetBlocks) "offset_blocks " ident+ : command

@[command_elab offsetBlocks] def elabOffsetBlocks : CommandElab := fun stx => do
  let ty := mkApp (mkConst ``List [0]) (mkConst `LeanVM.Guest.OffsetInstruction)
  for b in stx[1].getArgs do
    let src := `LeanVM.Guest.Data ++ b.getId
    let some (.defnInfo d) := (← getEnv).find? src
      | throwError "offset_blocks: no definition {src} with its value (an `import all` is missing)"
    match blockOf d.value with
    | .error msg => throwError "offset_blocks: {src}: {msg}"
    | .ok v =>
      let name := (← getCurrNamespace) ++ b.getId
      liftCoreM do
        addDecl (.defnDecl (mkDefinitionValEx name [] ty v (.regular 1) .safe []))
        modifyEnv (addNoncomputable · name)

end LeanVM.Guest.OffsetOf
