/-
  LeanVM.Frontend.Load

  The zkDSL programs of this repository as the back end's input: each read, parsed and expanded
  with its trace and its source lines.
-/

module

public import LeanVM.Frontend.Expand
public import LeanVM.Frontend.Parse

/-!
# Loading a program

Every tool that reads a zkDSL program (the guest, `guests/lean_ethereum.py`, its snippets and the
test programs) reads it through `load`, which parses it when it runs (`Frontend.parseWithConstants`),
and expands it through `expand`. A program is a file of this repository, with the placeholders it
names substituted (`Input`), possibly over a library: another file, parsed on its own, whose functions
but its `main` and whose constants are the program's (`Frontend.parseOver`; a snippet over the guest's
functions). A statement's file and line are those it was read at (`Parsed.srcLine`), and so are an
error's. The guest's placeholders are those `guest-export --placeholders K` wrote
(`guestPlaceholders`), so neither an edit of the guest nor another log size rebuilds a module.
-/

namespace LeanVM.Frontend

open LeanVM.Frontend.Source

@[expose] public section

/-- The guest's source, a path from the repository's root. -/
def guestFile : String := "guests/lean_ethereum.py"

/-- A path from the repository's root, from `lean_vm`, where the tools run. -/
def repoPath (file : String) : System.FilePath := "../.." / file

/-- What a program is read from: `file` (a path from the repository's root), over the file
`library` if it names one, with the placeholders `replacements` substituted. -/
structure Input where
  file : String
  library : Option String := none
  replacements : List (String × String) := []
  deriving BEq, Repr

/-- A program read: its file's text, its AST, its own global constants in source order with their
values, and, over a library, its file's number of lines: the library's statements' lines are that
many further than their own (`Parsed.srcLine`). -/
structure Parsed where
  source : String
  program : Program
  consts : List (String × Nat)
  ownLines : Nat := 0

/-- The file and line of a statement at line `l` of the program `p` read from `i`. -/
def Parsed.srcLine (i : Input) (p : Parsed) (l : Nat) : Compiler.SrcLine :=
  match i.library with
  | some lib => if l ≤ p.ownLines then { file := i.file, line := l } else { file := lib, line := l - p.ownLines }
  | none => { file := i.file, line := l }

/-- A file of this repository, read. -/
def readSource (file : String) : IO String := IO.FS.readFile (repoPath file)

/-- The program `i` names, read and parsed. -/
def load (i : Input) : IO Parsed := do
  let source ← readSource i.file
  match i.library with
  | none =>
      let (program, consts) ← IO.ofExcept (parseWithConstants i.file source i.replacements)
      return { source, program, consts }
  | some lib =>
      let (lp, lc) ← IO.ofExcept (parseWithConstants lib (← readSource lib) i.replacements)
      let ownLines := (source.splitOn "\n").length
      let lp := { lp with funcs := lp.funcs.map fun f => { f with body := Stmt.shiftList ownLines f.body } }
      let (program, consts) ← IO.ofExcept (parseOver (lp, lc) i.file source i.replacements)
      return { source, program, consts, ownLines }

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

/-- Every function the compiler lowers of the program `p` read from `i`, in its order (`Expand.expandAll`), its
source lines and an error's at their files; with `snippet`, only what its `main` reaches. -/
def expand (i : Input) (p : Parsed) (snippet : Bool := false) : Except Error (List Expand.Expanded) :=
  match Expand.expandAll p.program snippet with
  | .ok es => .ok (es.map fun e => { e with lines := e.lines.map fun (n, l) => (n, p.srcLine i l.line) })
  | .error e =>
      let l := p.srcLine i e.line
      .error { file := l.file, line := l.line, msg := e.msg }

/-- The guest read and expanded: every function the compiler lowers, in its order, with its trace
and its source lines. -/
def loadGuest : IO (List Expand.Elab) := do
  let i := guestInput (← guestPlaceholders)
  return (← IO.ofExcept (expand i (← load i))).map (·.elab)

end
end LeanVM.Frontend
