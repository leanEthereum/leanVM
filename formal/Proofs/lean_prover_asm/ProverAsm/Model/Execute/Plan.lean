module

public import ProverAsm.Model.Execute.Equiv
public import ProverAsm.Model.Execute.Decode
public import ProverAsm.Model.Hints.Advice
public import Mathlib.Data.List.Forall2

/-!
# `Plan::new`: the hints by pc and the witness streams

The model of `Plan::new` (`crates/prover/lean_vm_core/src/cpu/execute.rs`), which flattens a
compiled program's hint map into a table by `pc` and resolves the witness streams by name, and the
proof that its plan is one of the statement's tabulated program (`PlanRel`, `StreamRel`), the
hypotheses of `executeOnce_eq'`.

The model follows the Rust:
* `at` and `lists`: the hint lists in the map's iteration order (`Compiled.hints`), each with the
  index of its first hint among all of them; `at[pc]` is one past the list's index, `0` without;
* the numbering of the streams by task: the lists in runs of `1024` (`LISTS`), each run's witness
  hints numbered in first-pop order with their pop counts (`numberTask`; the pool's tasks run
  sequentially here), then the runs renumbered into one table of streams in order (`renumber`),
  each stream's entries the witness's of its name;
* each list's mark: its first stream popped once in all with enough entries for a loop.

The Rust's map from names to numbers (`FastMap`) is a search of the names so far, and `NO_MARK`
(`u32::MAX`) is the number of a hint that pops no stream.

The statement's side: the compiled program's instruction `i` is the statement program's
(`Op.toIsa`, the bytecode `encode` writes), its advice the hints and streams as
`CompiledProgram::export_hints` writes them (`Compiled.advice`). On a program without print hints,
of distinct `pc`s inside it, offsets the statement reads back (`Op.Fits`) and fewer than
`NO_MARK` hints, with streams of distinct names, `planNew_rel` gives `PlanRel` and `StreamRel`,
and `executeOnce_planNew_eq` the executor's equivalence on the plan `Plan::new` builds.
-/

namespace ProverAsm.Model.Execute

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover

@[expose] public section

/-! ## The model -/

/-- `NO_MARK` (`execute.rs`): `u32::MAX`. -/
def noMark : Nat := 2 ^ 32 - 1

/-- `LISTS` in `Plan::new`: the hint lists a task numbers. -/
def listsPerTask : Nat := 2 ^ 10

/-- `segments::may_be_loop`: more entries than `FIRST + 2 · MIN_ITERATIONS` (`5 + 2 · 8`). -/
def mayBeLoop (entries : Nat) : Bool := decide (5 + 2 * 8 < entries)

/-- `Stream::len`: the entries in the stream. -/
def Stream.len (s : Stream) : Nat := s.entries.elim 0 Array.size

/-- The stream a hint pops, by name: a witness hint's. -/
def RHint.streamName : RHint → Option String
  | .witnessStack n .. | .witnessHeap n .. => some n
  | _ => none

/-- Whether a hint prints. -/
def RHint.isPrint : RHint → Bool
  | .print _ => true
  | _ => false

/-- A compiled program's parts `Plan::new` reads (`isa::CompiledProgram`): the bytecode, `main`'s
frame and the hint map, its entries in the map's iteration order. -/
structure Compiled where
  prog : Array Op
  mainFrame : Nat
  hints : List (Nat × List RHint)

/-- A task's numbering, one hint on: the names in first-pop order with their pops, the number of
each hint's stream (`NO_MARK` for none), whether one prints. -/
def numberStep (st : List (String × Nat) × List Nat × Bool) (h : RHint) :
    List (String × Nat) × List Nat × Bool :=
  let (names, ids, printing) := st
  match h.streamName with
  | some n =>
    let s := names.findIdx (·.1 == n)
    let names := if s < names.length then names else names ++ [(n, 0)]
    (names.modify s (fun p ↦ (p.1, p.2 + 1)), ids ++ [s], printing)
  | none => (names, ids ++ [noMark], printing || h.isPrint)

/-- A task's numbering of its run's hints. -/
def numberTask (hs : List RHint) : List (String × Nat) × List Nat × Bool :=
  hs.foldl numberStep ([], [], false)

/-- The entries of the witness stream `name`, if the witness has one. -/
def entriesOf (witness : List (String × List (List E))) (name : String) : Option (Array (List E)) :=
  (witness.find? (·.1 == name)).map (·.2.toArray)

/-- The renumbering's state: the streams' names, the streams, their pops, each hint's stream. -/
abbrev RenState := List String × List Stream × List Nat × List Nat × Bool

/-- A task's name, into the table of streams: its number there, the stream added if new. -/
def renameStep (witness : List (String × List (List E)))
    (st : List String × List Stream × List Nat × List Nat) (p : String × Nat) :
    List String × List Stream × List Nat × List Nat :=
  let (snames, streams, pops, global) := st
  let (name, n) := p
  let s := snames.findIdx (· == name)
  let (snames, streams, pops) := if s < snames.length then (snames, streams, pops)
    else (snames ++ [name], streams ++ [⟨entriesOf witness name, 0⟩], pops ++ [0])
  (snames, streams, pops.modify s (· + n), global ++ [s])

/-- A task's numbering into the table of streams: its names renamed, its hints' numbers mapped. -/
def renumberStep (witness : List (String × List (List E))) (st : RenState)
    (part : List (String × Nat) × List Nat × Bool) : RenState :=
  let (snames, streams, pops, hintStreams, printing) := st
  let (names, ids, p) := part
  let (snames, streams, pops, global) := names.foldl (renameStep witness) (snames, streams, pops, [])
  (snames, streams, pops,
    hintStreams ++ ids.map (fun s ↦ if s = noMark then s else global.getD s 0), printing || p)

/-- The runs of `1024` lists the tasks number. -/
def chunks {α : Type} (l : List α) : List (List α) :=
  (List.range ((l.length + listsPerTask - 1) / listsPerTask)).map fun t ↦
    (l.drop (t * listsPerTask)).take listsPerTask

/-- The hint table: `at`, `lists` (each list's hints and first hint's index) and the hints so far. -/
def listStep (st : List Nat × List (List RHint × Nat) × Nat) (e : Nat × List RHint) :
    List Nat × List (List RHint × Nat) × Nat :=
  let (atPc, lists, k) := st
  let lists := lists ++ [(e.2, k)]
  (atPc.set e.1 lists.length, lists, k + e.2.length)

/-- **`Plan::new`**: the plan, and the streams' names (the Rust's `Stream::name`). -/
def planNew (cp : Compiled) (witness : List (String × List (List E))) : Plan × Array String :=
  let (atPc, lists, _) := cp.hints.foldl listStep (List.replicate cp.prog.size 0, [], 0)
  let parts := (chunks lists).map fun run ↦ numberTask (run.flatMap (·.1))
  let (snames, streams, pops, hintStreams, _) :=
    parts.foldl (renumberStep witness) ([], [], [], [], false)
  let mark (hs : List RHint) (first : Nat) : Option Nat :=
    ((hintStreams.drop first).take hs.length).find? fun s ↦
      s != noMark && pops.getD s 0 == 1 && mayBeLoop ((streams.getD s ⟨none, 0⟩).len)
  let entry (l : List RHint × Nat) : HintList :=
    ⟨l.1.zip ((hintStreams.drop l.2).take l.1.length), mark l.1 l.2⟩
  (⟨cp.prog, cp.mainFrame, fun pc ↦ match atPc[pc]? with
      | some (j + 1) => lists[j]?.map entry
      | _ => none,
    streams.toArray⟩, snames.toArray)

/-! ## The statement's side -/

/-- A hint as the statement's (`export_hints`): field for field, a print hint none. -/
def RHint.toExec : RHint → Option Exec.Hint
  | .frameAddress o => some (.frameAddress o)
  | .allocFrames ptr size stop si tail => some (.allocFrames ptr size stop si tail)
  | .alloc ptr size => some (.alloc ptr size)
  | .allocDyn ptr size => some (.allocDyn ptr size)
  | .allocArm ptr sel sizes => some (.allocArm ptr sel sizes)
  | .cellAddress ptr cell => some (.cellAddress ptr cell)
  | .witnessStack n base len => some (.witnessStack n base len)
  | .witnessHeap n ptr lo len => some (.witnessHeap n ptr lo len)
  | .log2Ceil bits dst nbits floor => some (.log2Ceil bits dst nbits floor)
  | .bitDecompose value bits nbits => some (.bitDecompose value bits nbits)
  | .bitDecomposeExp value bits nbits => some (.bitDecomposeExp value bits nbits)
  | .digitDecomposeExp value dst nbits ndigits digitBits start startCell =>
    some (.digitDecomposeExp value dst nbits ndigits digitBits start startCell)
  | .windowsExp value dest pos start width count => some (.windowsExp value dest pos start width count)
  | .fieldLimbs value base len => some (.fieldLimbs value base len)
  | .inverse value dst => some (.inverse value dst)
  | .print _ => none

/-- The advice `export_hints` writes: `main`'s frame, each `pc`'s hints but its prints, the
witness streams. -/
def Compiled.advice (cp : Compiled) (witness : List (String × List (List E))) : Exec.Advice :=
  ⟨cp.mainFrame, cp.hints.map fun e ↦ (e.1, e.2.filterMap RHint.toExec), witness⟩

/-- The statement program is the compiled one: its instruction `i` is `encode`'s of the Rust's. -/
structure Compiled.Encodes (cp : Compiled) (prog : LeanIsaProgram) : Prop where
  size : cp.prog.size = 2 ^ prog.logSize
  ops : ∀ (i : Nat) (h : i < 2 ^ prog.logSize), prog.instructions ⟨i, h⟩ = (cp.prog[i]'(size ▸ h)).toIsa

/-- What `Plan::new` and the statement need of a compiled program: instructions that fit, hints
at distinct `pc`s inside the program, no print hint, fewer than `NO_MARK` hints. -/
structure Compiled.Good (cp : Compiled) : Prop where
  fits : ∀ op ∈ cp.prog, op.Fits
  pcs : (cp.hints.map (·.1)).Nodup
  pcLt : ∀ e ∈ cp.hints, e.1 < cp.prog.size
  noPrint : ∀ e ∈ cp.hints, ∀ h ∈ e.2, h.isPrint = false
  count : (cp.hints.flatMap (·.2)).length ≤ noMark

end

end ProverAsm.Model.Execute
