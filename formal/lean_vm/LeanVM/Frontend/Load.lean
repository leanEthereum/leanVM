/-
  LeanVM.Frontend.Load

  The zkDSL programs of this repository as the back end's input: each read, parsed and expanded
  with its trace and its source lines.
-/

module

public import LeanVM.Frontend.Expand
public import LeanVM.Frontend.Parse
public import Std.Data.HashMap
public import Std.Data.HashSet

/-!
# Loading a program

Every tool that reads a zkDSL program (the guest, `guests/lean_ethereum.py`, its snippets and the
test programs) reads it through `load`, which parses it when it runs (`Frontend.parseWithConstants`),
and expands it through `expand`. A program is a file of this repository, read after the functions
another file defines before its `main` when it names one (a snippet over the guest's functions),
with the placeholders it names substituted (`Input`). Its source lines are its own file's
(`Parsed.srcLine`). The guest's placeholders are those `guest-export --placeholders K` wrote
(`guestPlaceholders`), so neither an edit of the guest nor another log size rebuilds a module.
-/

namespace LeanVM.Frontend

open LeanVM.Frontend.Source

@[expose] public section

/-- The guest's source, a path from the repository's root. -/
def guestFile : String := "guests/lean_ethereum.py"

/-- A path from the repository's root, from `lean_vm`, where the tools run. -/
def repoPath (file : String) : System.FilePath := "../.." / file

/-- What a program is read from: `file` (a path from the repository's root), after the functions
`library` defines before its `main` if it names a file, with the placeholders `replacements`
substituted. -/
structure Input where
  file : String
  library : Option String := none
  replacements : List (String × String) := []
  deriving BEq, Repr

/-- A program read: its AST, its global constants in source order, and the number of lines its
library takes before the file's own (their statements' lines count from the library's first). -/
structure Parsed where
  program : Program
  consts : List (String × Nat)
  libraryLines : Nat

/-- The file and line of a statement at line `l` of the text `p` is read from, `i`. -/
def Parsed.srcLine (i : Input) (p : Parsed) (l : Nat) : Compiler.SrcLine :=
  match i.library with
  | some lib =>
      if l ≤ p.libraryLines then { file := lib, line := l } else { file := i.file, line := l - p.libraryLines }
  | none => { file := i.file, line := l }

/-- A file of this repository, read. -/
def readSource (file : String) : IO String := IO.FS.readFile (repoPath file)

/-- The program `i` names, read and parsed. -/
def load (i : Input) : IO Parsed := do
  let own ← readSource i.file
  let (text, libraryLines) ← match i.library with
    | some lib =>
        let helpers := ((← readSource lib).splitOn "\ndef main():").headD ""
        pure (helpers ++ "\n" ++ own, (helpers.splitOn "\n").length)
    | none => pure (own, 0)
  match parseWithConstants i.file text i.replacements with
  | .ok (program, consts) => pure { program, consts := consts.map fun (n, v) => (n, v.toNat!), libraryLines }
  | .error e => throw (IO.userError (toString e))

/-- The guest's placeholders as `guest-export --placeholders K` writes them (`Guest/Data/Placeholders.txt`, from
`lean_vm`): the log size `K` they are computed for, their text (`NAME_PLACEHOLDER = value`, a line each, whose
Keccak-256 is their digest) and the substitutions it lists. -/
structure Placeholders where
  bytecodeLog : Nat
  text : String
  replacements : List (String × String)

/-- The guest's placeholders, read. -/
def guestPlaceholders : IO Placeholders := do
  let file := "LeanVM/Guest/Data/Placeholders.txt"
  let k :: lines := (← IO.FS.readFile file).splitOn "\n"
    | throw (IO.userError s!"{file}: empty")
  let some bytecodeLog := k.toNat? | throw (IO.userError s!"{file}: no log size on its first line")
  let replacements ← (lines.filter (· != "")).mapM fun l => match l.splitOn " = " with
    | [n, v] => pure (n, v)
    | _ => throw (IO.userError s!"{file}: `{l}` is no `NAME_PLACEHOLDER = value`")
  return { bytecodeLog, text := "\n".intercalate lines, replacements }

/-- The guest at its placeholders. -/
def guestInput (p : Placeholders) : Input := { file := guestFile, replacements := p.replacements }

/-- A snippet over the guest's functions: `file`'s `main` after them, at the guest's placeholders. -/
def snippetInput (p : Placeholders) (file : String) : Input :=
  { file, library := some guestFile, replacements := p.replacements }

/-- Every function the compiler lowers of the program `p` read from `i`, in its order, with its
trace and its source lines. -/
def expand (i : Input) (p : Parsed) : Except String (List Expand.Elab) :=
  (Expand.expandAll p.program).map (·.map fun e => (e.fn, e.lines.map fun (n, l) => (n, p.srcLine i l.line)))

/-- The functions statements call, in order: a branch's zero block before its other one, a
`match`'s arms in order. -/
partial def callees : List Core.Stmt → List String
  | [] => []
  | s :: ss => (match s with
      | .call f _ _ => [f]
      | .callIf _ f _ => [f]
      | .dispatch _ fs _ _ => fs
      | .ite _ z nz => callees z ++ callees nz
      | .match_ _ arms => arms.flatMap callees
      | _ => []) ++ callees ss

/-- What `root` reaches of the functions `fns`, in the order of a walk from it: each function's
callees in the order its body names them, each the first time it is named (a snippet's program). -/
def reached (fns : List Expand.Elab) (root : String) : List Expand.Elab := Id.run do
  let byName : Std.HashMap String Expand.Elab := fns.foldl (init := {}) fun m e => m.insert e.1.core.name e
  let mut order : Array String := #[root]
  let mut seen : Std.HashSet String := {root}
  let mut i := 0
  for _ in fns do
    let some f := order[i]? | break
    for c in callees ((byName[f]?.map (·.1.core.body)).getD []) do
      unless seen.contains c do
        order := order.push c
        seen := seen.insert c
    i := i + 1
  return order.toList.filterMap (byName[·]?)

/-- A result, or its error thrown, naming the program. -/
def orThrow {α : Type} (file : String) : Except String α → IO α
  | .ok a => pure a
  | .error e => throw (IO.userError s!"{file}: {e}")

/-- The guest read and expanded: every function the compiler lowers, in its order, with its trace
and its source lines. -/
def loadGuest : IO (List Expand.Elab) := do
  let i := guestInput (← guestPlaceholders)
  orThrow guestFile (expand i (← load i))

end
end LeanVM.Frontend
