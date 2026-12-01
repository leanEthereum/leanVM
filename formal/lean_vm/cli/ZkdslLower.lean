import LeanVM.Frontend.Load
import LeanVM.Frontend.Lower.Compile

/-!
# `zkdsl-lower`: a zkDSL program compiled by the Lean back end

Run from `lean_vm`.

* `lake exe zkdsl-lower FILE [--placeholders | --replacements RFILE] [--out OUT]` parses `FILE` (a path from the
  repository's root, as `Frontend.load` reads it) with the Lean parser, at the guest's placeholders
  (`LeanVM/Guest/Data/Placeholders.txt`) or at the `NAME = value` lines of `RFILE`, compiles it with the port of the
  Rust back end (`LeanVM/Frontend/Lower/`), and writes the program in the line format of `crates/isa/src/text.rs`
  to `OUT` (stdout without), its source lines with no file. A program the back end rejects writes `PANIC: ` and the
  message instead, and exits `1`; one the parser rejects, `PARSE: ` and its error, exit `2`.
* `DBG_LOOPS=1` prints each `mul_range` loop the back end lifts, as the Rust compiler does.
-/

open LeanVM.Frontend LeanVM.Frontend.Lower

/-- The `NAME = value` lines of a file. -/
def readReplacements (file : String) : IO (List (String × String)) := do
  let lines := (← IO.FS.readFile file).splitOn "\n"
  lines.filter (· != "") |>.mapM fun l => match l.splitOn " = " with
    | [n, v] => pure (n, v)
    | _ => throw (IO.userError s!"{file}: `{l}` is no `NAME = value`")

def run (file : String) (replacements : List (String × String)) (out : Option String) : IO UInt32 := do
  let write (text : String) : IO Unit := match out with
    | some o => IO.FS.writeFile o text
    | none => IO.print text
  let source ← readSource file
  match parse file source replacements with
  | .error e => write s!"PARSE: {if e.line == 0 then e.msg else s!"line {e.line}: {e.msg}"}\n"; return 2
  | .ok program =>
      let start ← IO.monoMsNow
      match compile program with
      | .error e => write s!"PANIC: {e}\n"; return 1
      | .ok (c, dbg) =>
          if (← IO.getEnv "DBG_LOOPS").isSome then dbg.forM (IO.eprintln ·)
          let text := c.toText
          IO.eprintln s!"compiled in {(← IO.monoMsNow) - start} ms"
          write text
          return 0

def main (args : List String) : IO UInt32 := do
  let rec opts (rest : List String) (repl : List (String × String)) (out : Option String) :
      IO (List (String × String) × Option String) := match rest with
    | [] => pure (repl, out)
    | "--placeholders" :: r => do opts r (← guestPlaceholders).replacements out
    | "--replacements" :: f :: r => do opts r (← readReplacements f) out
    | "--out" :: o :: r => opts r repl (some o)
    | a :: _ => throw (IO.userError s!"unknown argument `{a}`")
  match args with
  | file :: rest =>
      let (repl, out) ← opts rest [] none
      run file repl out
  | [] =>
      IO.eprintln "usage: zkdsl-lower FILE [--placeholders | --replacements RFILE] [--out OUT]"
      return 2
