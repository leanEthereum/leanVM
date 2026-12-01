import LeanVM.Frontend.Load

/-!
# Test programs: their sources and inputs

A test program is a zkDSL file of this repository, read and expanded by the front end
(`Frontend.load`, `Frontend.expand`). `lake exe guest-backend export programs` compiles each one and
writes `DIR/<name>.txt` (the program in the line format of `crates/isa/src/text.rs`) and, for the
compiler's test programs, `DIR/<name>.inputs` (the public input and the streams their annotations
declare, `inputsText`), which the Rust tests read: `crates/zkdsl/tests/compiled/`.

* `basic`: the compiler's test programs, `crates/zkdsl/tests/programs/*.py`, each declaring its
  public input (`# public_input: A, B`) and its streams (`# witness NAME: W, ...`, one line per
  entry, in order);
* `vm`: the programs of the VM's and the prover's tests, `crates/zkdsl/tests/vm/*.py`,
  `keccak_steps` at each count its tests take;
* `chain`: the verifiers' fixture program (`crates/stable_prover/lean_vm_core/tests/verifiers/chain.py`)
  at each step count its users take;
* `fixes`: the programs of main's front-end fixes, `crates/zkdsl/tests/fixes/*.py`
  (`crates/zkdsl/tests/suite/fixes.rs`), and `rejected`, those of them the back end rejects;
* `snippets`: the aggregation tests' snippets, `crates/aggregation/snippets/*.py`, each a `main`
  over the guest's functions, compiled with what it reaches of them.

Tools run from `lean_vm`, and so do these.
-/

namespace LeanVMTests.Programs

open LeanVM.Parameters LeanVM.Core LeanVM.Frontend

/-- A test program: its name and what it is read from; a snippet is what its `main` reaches. -/
structure TestProgram where
  name : String
  input : Input
  snippet : Bool := false

/-- The program expanded: every function the compiler lowers, in its order, with its trace and its
source lines. -/
def TestProgram.expand (t : TestProgram) : IO (List Expand.Elab) := do
  return (← IO.ofExcept (LeanVM.Frontend.expand t.input (← load t.input) t.snippet)).map (·.elab)

/-- What a run of a test program reads: its public input and its witness streams, each a list of
entries popped in order. -/
structure Inputs where
  publicInput : List E := [0, 0]
  streams : List (String × List (List E)) := []

/-- `s` without its leading and trailing whitespace. -/
def strip (s : String) : String :=
  String.ofList ((s.toList.dropWhile Char.isWhitespace).reverse.dropWhile Char.isWhitespace).reverse

/-- `s` past its prefix `p`, if it starts with it. -/
def after (p s : String) : Option String :=
  if s.startsWith p then some (String.ofList (s.toList.drop p.length)) else none

/-- A constant of an annotation: `GEN ** k`, or an integer below `2^128`. -/
def constWord (s : String) : Option E :=
  match (strip s).splitOn "**" with
  | [b, k] => if strip b == "GEN" then (strip k).toNat?.map gpowE else none
  | _ => (strip s).toNat?.map litField

/-- The inputs a test program's annotations declare: `# public_input: A, B` and, per entry of a
stream in order, `# witness NAME: W, ...`; the streams in the order they first appear. -/
def TestProgram.inputs (t : TestProgram) : IO Inputs := do
  let words (s : String) : IO (List E) := (s.splitOn ",").mapM fun w =>
    match constWord w with
    | some x => pure x
    | none => throw (IO.userError s!"{t.input.file}: `{w}` is no constant")
  let mut out : Inputs := {}
  for line in (← IO.FS.readFile (repoPath t.input.file)).splitOn "\n" do
    let line := strip line
    if let some rest := after "# public_input:" line then
      out := { out with publicInput := ← words rest }
    if let some rest := after "# witness " line then
      let [name, vals] := rest.splitOn ":" | throw (IO.userError s!"{t.input.file}: `{line}`")
      let name := strip name
      let e ← words vals
      out := { out with streams :=
        if out.streams.any (·.1 == name) then out.streams.map fun (n, es) => (n, if n == name then es ++ [e] else es)
        else out.streams ++ [(name, [e])] }
  return out

/-- A word as the decimal integer its two limbs spell, the low limb first. -/
def wordText (x : E) : String :=
  let (c0, c1) := limbsOf x
  toString (c0 + c1 * 2 ^ 64)

/-- The `.inputs` text of a test program: `public A B`, then one `witness NAME W…` line per
entry of each stream, in order. -/
def inputsText (i : Inputs) : String :=
  let pub := "public " ++ " ".intercalate (i.publicInput.map wordText) ++ "\n"
  pub ++ String.join (i.streams.flatMap fun (s, es) =>
    es.map fun e => "witness " ++ s ++ " " ++ " ".intercalate (e.map wordText) ++ "\n")

/-- The `.py` files of a directory of this repository, sorted: each its name and its path. -/
def pyFiles (dir : String) : IO (List (String × String)) := do
  let es ← (repoPath dir).readDir
  let names := (es.toList.map (·.fileName)).filter (·.endsWith ".py")
  return (names.mergeSort (· ≤ ·)).map fun n => (String.ofList (n.toList.take (n.length - 3)), s!"{dir}/{n}")

/-- The programs of a directory, each named by its file, but those of `except`. -/
def dirPrograms (dir : String) (except : List String := []) : IO (List TestProgram) := do
  return ((← pyFiles dir).filter (!except.contains ·.1)).map fun (name, file) => { name, input := { file } }

/-- `file` at each count `n` of its placeholder `placeholder`, named `{name}{n}`. -/
def template (name file placeholder : String) (counts : List Nat) : List TestProgram :=
  counts.map fun n => { name := s!"{name}{n}", input := { file, replacements := [(placeholder, toString n)] } }

/-- The compiler's test programs. -/
def basic : IO (List TestProgram) := dirPrograms "crates/zkdsl/tests/programs"

/-- The programs of the VM's and the prover's tests, `keccak_steps` at each count they take. -/
def vm : IO (List TestProgram) := do
  let all ← dirPrograms "crates/zkdsl/tests/vm" ["keccak_steps"]
  let steps := template "keccak_steps" "crates/zkdsl/tests/vm/keccak_steps.py" "STEPS_PLACEHOLDER" [0, 1, 3, 512, 513]
  return all.filter (·.name < "keccak_steps") ++ steps ++ all.filter (·.name > "keccak_steps")

/-- The verifiers' fixture program at each step count: the fixture's own and `export-rust.sh`'s chain cases. -/
def chain : List TestProgram :=
  template "chain" "crates/stable_prover/lean_vm_core/tests/verifiers/chain.py" "LOOP_STEPS_PLACEHOLDER"
    [4, 16, 300, 1000, 5000, 16384]

/-- The names of the programs of main's front-end fixes the back end rejects: those passing a `HeapBuf` that
stays, then those not sized before the first call. -/
def rejectedNames : List String :=
  (List.range 3).map (s!"heap_buf_passing_{·}") ++ (List.range 4).map (s!"heap_buf_not_sized_{·}")

/-- The programs of main's front-end fixes the front end refuses, each with what its error says. -/
def refusedNames : List (String × String) :=
  [("refused_bits_exponent_past_40", "writes at most 40 bits"),
   ("refused_bits_start", "takes `(bits, value, nbits)`"),
   ("refused_digit_start_past_u32", "does not fit in u32"),
   ("refused_log2_ceil_past_128", "hint_log2_ceil reads at most 128 bits"),
   ("refused_main_returns_a_call", "`return` in `main` takes no value"),
   ("refused_main_returns_a_constant", "`return` in `main` takes no value"),
   ("refused_main_returns_a_value", "`return` in `main` takes no value")]

/-- The programs of main's front-end fixes that compile. -/
def fixes : IO (List TestProgram) :=
  dirPrograms "crates/zkdsl/tests/fixes" (rejectedNames ++ refusedNames.map (·.1))

/-- The programs of main's front-end fixes the back end rejects, in the order of `rejectedNames`. -/
def rejected : IO (List TestProgram) := do
  let all ← dirPrograms "crates/zkdsl/tests/fixes"
  return rejectedNames.filterMap fun n => all.find? (·.name == n)

/-- The programs of main's front-end fixes the front end refuses, each with what its error says. -/
def refused : IO (List (TestProgram × String)) := do
  let all ← dirPrograms "crates/zkdsl/tests/fixes"
  return refusedNames.filterMap fun (n, msg) => (all.find? (·.name == n)).map (·, msg)

/-- The aggregation tests' snippets. -/
def snippets : IO (List TestProgram) := do
  let p ← guestPlaceholders
  return (← pyFiles "crates/aggregation/snippets").map fun (name, file) =>
    { name, input := snippetInput p file, snippet := true }

end LeanVMTests.Programs
