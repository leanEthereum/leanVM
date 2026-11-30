module

public meta import Lean.Elab.Command

/-!
# The guest's blocks in offset form, read off the statement's

`offset_blocks b₁ … bₙ` reads each block `LeanVM.Guest.Data.bᵢ : List LeanIsaInstruction` of the
statement (`Statement/Data/`, imported with `import all`) and adds `bᵢ : List OffsetInstruction` in
the current namespace: `Data.xor a b c` becomes `.xor a b c`, and so on, with the statement's own
argument terms, so that `toLeanIsaInstruction` maps the new block back to the statement's up to
unfolding its instructions, which the kernel checks (`LeanVM.Guest.blocks_eq`) without evaluating
a power of `g`. Nothing here is trusted: a wrong block fails that check.
-/

public meta section

namespace LeanVM.Guest.OffsetOf

open Lean Elab Command

/-- The offset form of one instruction of the statement, `Data.xor a b c` and so on: the same
arguments. -/
def toOffset (e : Expr) : Except String Expr := do
  let e := e.consumeMData
  let n ← match e.getAppFn with
    | .const n _ => pure n
    | _ => throw s!"not an instruction of the guest's code: {e}"
  let instructions := [(`xor, 3), (`mul, 3), (`set, 3), (`deref, 4), (`jump, 3), (`keccak, 11)]
  let some (c, arity) := instructions.find?
      fun (c, _) ↦ n == `LeanVM.Guest.Data ++ c
    | throw s!"not an instruction of the guest's code: {e}"
  unless e.getAppNumArgs == arity do throw s!"not an instruction of the guest's code: {e}"
  return mkAppN (mkConst (`LeanVM.Guest.OffsetInstruction ++ c)) e.getAppArgs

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
        compileDecls #[name]

end LeanVM.Guest.OffsetOf
