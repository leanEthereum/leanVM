/-
  LeanVM.Frontend.Load

  The aggregation guest as the tools read it: `guests/lean_ethereum.py` parsed at its deployed
  placeholders when they run.
-/

module

public import LeanVM.Frontend.Parse

/-!
# Loading the guest

Every tool that reads the guest's source (`guest-core`, `guest-cert`, `guest-memory`, `guest-diff`,
`guest-source`) parses `guests/lean_ethereum.py` when it runs (`Frontend.parseWithConstants`), at the
placeholders `guest-export` wrote (`LeanVM/Guest/Data/Placeholders.txt`: `placeholder_map` at the
bytecode's log size), so an edit of the guest rebuilds no module. Tools run from `lean_vm`.
-/

namespace LeanVM.Frontend

open LeanVM.Guest.Source

@[expose] public section

/-- The guest's source, a path from the repository's root. -/
def guestFile : String := "guests/lean_ethereum.py"

/-- A file of the repository, from `lean_vm`. -/
def repoPath (file : String) : System.FilePath := "../.." / file

/-- The guest's placeholders as `guest-export` writes them (`Guest/Data/Placeholders.txt`): the log
size of the bytecode they are computed for, then a line `NAME = value` each. -/
structure Placeholders where
  bytecodeLog : Nat
  replacements : List (String × String)

/-- The guest's placeholders, read. -/
def guestPlaceholders : IO Placeholders := do
  let file := "LeanVM/Guest/Data/Placeholders.txt"
  let k :: lines := (← IO.FS.readFile file).splitOn "\n"
    | throw (IO.userError s!"{file}: empty")
  let some bytecodeLog := k.toNat? | throw (IO.userError s!"{file}: no log size on its first line")
  let replacements ← (lines.filter (· != "")).mapM fun l => match l.splitOn " = " with
    | [n, v] => pure (n, v)
    | _ => throw (IO.userError s!"{file}: `{l}` is no `NAME = value`")
  return { bytecodeLog, replacements }

/-- The zkDSL file `file` (from the repository's root) parsed with the placeholders `replacements`,
and its scalar global constants in declaration order with their values. -/
def loadWithConstants (file : String) (replacements : List (String × String) := []) :
    IO (Program × List (String × Nat)) := do
  IO.ofExcept ((parseWithConstants file (← IO.FS.readFile (repoPath file)) replacements).mapError toString)

/-- The guest at its deployed placeholders. -/
def loadGuest : IO Program := do
  return (← loadWithConstants guestFile (← guestPlaceholders).replacements).1

end
end LeanVM.Frontend
