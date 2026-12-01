/-
  LeanVM.Generated

  `generated_module`: no linter runs on the rest of a generated module.
-/

module

public meta import Lean.Elab.Command

/-!
# Generated modules

Every module a generator writes says `generated_module` after its imports (`mark`, and
`scripts/genfiles.py`'s `mark` for the Python generators): no linter runs on the rest of the file.
Linters check what a person writes and find nothing in a generated module, yet each runs on every
declaration, and `set_option linter.all false` still runs them all, each to read the option. `lean`
elaborates one module per process, so no other module is affected.
-/

namespace LeanVM.Generated

/-- A generated module's text with `generated_module` after its imports, this module among them. -/
public def mark (text : String) : String :=
  let ls := text.splitOn "\n"
  -- an import, or a wrapped one's next line
  let isImport (l : String) : Bool :=
    l.startsWith " " || ["import", "public import", "meta import", "public meta import"].any fun p ↦ l.startsWith p
  match ls.findIdx? (· == "module") with
  | none => text
  | some m =>
    if ls.contains "generated_module" then text else
    let block := (ls.drop (m + 1)).takeWhile fun l ↦ isImport l || l.isEmpty
    let i := m + ((block.zipIdx.filter (isImport ·.1)).getLast?.map (·.2 + 1)).getD 0
    "\n".intercalate (ls.take (i + 1) ++ ["meta import LeanVM.Generated", "", "generated_module"] ++
      ls.drop (i + 1))

public meta section

open Lean Elab Command

/-- No linter runs on the rest of this module. -/
syntax (name := generatedModule) "generated_module" : command

@[command_elab generatedModule] def elabGeneratedModule : CommandElab := fun _ ↦ lintersRef.set #[]

end

end LeanVM.Generated
