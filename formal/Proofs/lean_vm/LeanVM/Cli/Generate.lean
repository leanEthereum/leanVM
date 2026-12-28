/-
  LeanVM.Cli.Generate

  What the executables that write the guest's generated files share: writing or checking the files, and printing lists,
  tries and constants as Lean terms. No proof imports it.
-/

module

public import LeanVM.Compiler.PlaceTable

/-!
# Writing generated files

`sync` writes a generator's files, or under `--check` compares them: no file whose text is unchanged is written again,
so nothing built from it is built again. `pList`, `pLong`, `pTrie` and `pKVal` print Lean terms, and `packBy` cuts a
long list into parts.
-/

@[expose] public section

namespace LeanVM.Cli

open LeanVM.Core LeanVM.Compiler

/-! ## Files -/

/-- A file's text, `""` when there is none. -/
def readOr (path : System.FilePath) : IO String := do
  if ← path.pathExists then IO.FS.readFile path else pure ""

/-- The Lean files of a directory, none when there is no such directory. -/
def leanFiles (dir : System.FilePath) : IO (List System.FilePath) := do
  if ← dir.isDir then
    return ((← dir.readDir).toList.map (·.path)).filter (·.extension == some "lean")
  return []

/-- Writes each of `files` whose text differs, and removes each of `existing`, the generator's files on disk, that is
not among them. Under `check` it touches nothing and names each stale file; the command `how` writes them. The exit
code: `1` when a file is stale under `check`. -/
def sync (how : String) (check : Bool) (files : List (System.FilePath × String))
    (existing : List System.FilePath := []) : IO UInt32 := do
  let mut stale := false
  for (path, text) in files do
    if (← readOr path) != text then
      if check then
        IO.eprintln s!"{path} is stale: run `{how}`"
        stale := true
      else
        if let some dir := path.parent then IO.FS.createDirAll dir
        -- whole at once: another build may read it
        let tmp := path.addExtension "tmp"
        IO.FS.writeFile tmp text
        IO.FS.rename tmp path
  let names := files.map (·.1)
  for path in existing.filter (!names.contains ·) do
    if check then
      IO.eprintln s!"{path} is not generated: run `{how}`"
      stale := true
    else IO.FS.removeFile path
  return if stale then 1 else 0

/-! ## Lean terms -/

def pList (items : List String) : String := "[" ++ ", ".intercalate items ++ "]"

/-- Lean's list literal elaborates a list of this many items or more through `have`s: such a list is written with
`::`, its term then plain constructors. -/
def shortList : Nat := 32

/-- As `pList`, a list of `shortList` items or more with `::`. -/
def pLong (items : List String) : String :=
  if items.length < shortList then pList items else s!"({" :: ".intercalate items} :: [])"

partial def pTrie {α : Type} (f : α → String) : Trie α → String
  | .nil => ".nil"
  | .node v l r => s!"(.node {match v with | none => "none" | some a => s!"(some {f a})"} {pTrie f l} {pTrie f r})"

/-- A constant of the code, its constructor printed in the namespace `ns`. -/
def pKVal (k : KVal) (ns : String := "") : String :=
  match k with
  | .frameSize => s!"{ns}.frameSize"
  | .const a b c => s!"({ns}.const {a} {b} {c})"
  | .entry f => s!"({ns}.entry {f})"
  | .endSentinel => s!"{ns}.endSentinel"
  | .local i => s!"({ns}.local {i})"
  | .at f i => s!"({ns}.at {f} {i})"

/-! ## Parts -/

/-- `xs` cut in runs of total size at most `most`, or of one element. -/
def packBy {α : Type} (most : Nat) (size : α → Nat) (xs : List α) : List (List α) := Id.run do
  let mut out : Array (List α) := #[]
  let mut cur : Array α := #[]
  let mut acc := 0
  for x in xs do
    if !cur.isEmpty && most < acc + size x then
      out := out.push cur.toList
      cur := #[]
      acc := 0
    cur := cur.push x
    acc := acc + size x
  if !cur.isEmpty then out := out.push cur.toList
  return out.toList

end LeanVM.Cli
