module

public import StackOffsetsX64.BodyCalls
public import StackOffsetsX64.EntrySetup
public import StackOffsetsX64.FileRanges
import all StackOffsetsX64.TextLookup

/-!
# The whole program in one executable

The stub theorems (`StackOffsetsX64.Admission`) hold for any executable with the stub's placements, and the body
theorems (`BodyCalls`, `Singleton`) for any executable with `FixtureAt`. A run from `_start` through the body and back
needs one executable with both. `programText` places the body, the stub, `__rust_alloc`, `__rust_alloc_zeroed`,
`memset` and the panic rows at their linked addresses, from `0x400120`, with zero bytes in place of the code and
padding between them, which the rows do not model: it is `BodyCalls.fixtureText` with `stockStubText` in the gap
between the body and `__rust_alloc`.

`ProgramAt e` states that `e` holds the fixture's rows (`FixtureAt e`), every directive of `stockStubText` at its
address, and the stub's labels as `stockStubText` binds them (`stockStubLabels`). `programTextAt` proves it for
`programText`: the fixture's rows as `BodyCalls.fixtureTextAt` proves them for `fixtureText`, and the stub's rows from
one closed check of the addresses around the stub (`stubFrame`), without deciding the stub's rows again. Its
consequences are the placements that the stub theorems take: `ProgramAt.cliSelection`, `ProgramAt.setupChecks`,
`ProgramAt.stackWindow`, `ProgramAt.caseSelection` and `ProgramAt.admission`, which holds with the reader of any file
whose bytes at `admissionRange` are `stockAdmissionBytes`. So `stockEntryOutcome` and `singletonOutcome` apply to the
same executable. A placement of other rows of the stub, such as the checks after the call returns, follows from its
placement in `stockStubText` by `ProgramAt.stubRow`, and
its labels from `ProgramAt.stubLabels`.

`stockProgramOfSlice` binds a file to `programText` as `stockStubOfSlice` binds it to `stockStubText`: it returns
`programText` when its argument is `stockStubBytes`. `stockProgramFilePlacements` gives, for the 555 bytes of a file
at `stubRange`, `ProgramAt` and the admission placement with that file's reader. Only the stub's bytes are compared in
Lean: the rows of the body, the allocator and the panic paths rest on their encoding replays, as for `fixtureText`.
-/

@[expose] public section

namespace StackOffsetsX64.Program

open Admission Allocator BodyCalls
open PanicPaths (PanicAt panicText)

/-- The body, the stub, `__rust_alloc`, `__rust_alloc_zeroed`, `memset` and the panic rows in one executable at
`0x400120`, at their linked addresses, with zero bytes in place of the code and padding between them. The parentheses
place the stub between the rows before it and those after it, the form that `stubRows` reads. -/
def programText : Executable :=
  ⟨0x400120, (Body.bodyText.program ++ allocatorGap 0x4002e4 0x4002f0) ++ stockStubText.program ++
    (allocatorGap 0x40051b 0x400520 ++ rustAllocText.program ++ allocatorGap 0x400575 0x400580 ++
      panicText.program.take 1 ++ allocatorGap 0x400582 0x400590 ++ rustAllocZeroedText.program ++
      allocatorGap 0x4005d8 0x400640 ++ memsetText.program ++ allocatorGap 0x40069e 0x4006a0 ++
      panicText.program.drop 2)⟩

/-- The labels that `stockStubText` binds, with their addresses. -/
def stockStubLabels : List (Kraken.Label × Int64) :=
  [("_start", 0x4002f0), ("reject_stack", 0x4004f3), ("reject_input", 0x4004fa), ("reject_range", 0x400501),
    ("reject_abi", 0x400508), ("fail", 0x40050f), ("exit", 0x400514)]

/-- The executable `e` holds the whole program: the fixture's rows (`FixtureAt`), at every address at which
`stockStubText` holds directives the same directives, and the labels of `stockStubLabels` at their addresses. -/
structure ProgramAt (e : Executable) : Prop where
  fixture : FixtureAt e
  stubRows : ∀ pc, stockStubText.directivesAtAddress pc ≠ [] →
    e.directivesAtAddress pc = stockStubText.directivesAtAddress pc
  stubLabels : ∀ name addr, (name, addr) ∈ stockStubLabels → e.labels.label? name = some addr

/-! ## `programText` -/

/-- The rows before the stub end at `0x4002f0` and lie below it, and the stub's rows lie in `[0x4002f0, 0x40051b)`,
where they end. -/
private theorem stubFrame :
    (TextLookup.endAddr 0x400120 (Body.bodyText.program ++ allocatorGap 0x4002e4 0x4002f0) == 0x4002f0 &&
      TextLookup.endAddr 0x4002f0 stockStubText.program == 0x40051b &&
      (TextLookup.addressed 0x400120 (Body.bodyText.program ++ allocatorGap 0x4002e4 0x4002f0)).all
        (fun d => decide (d.addr.toBitVec.toNat < 0x4002f0)) &&
      (TextLookup.addressed 0x4002f0 stockStubText.program).all
        (fun d => decide (0x4002f0 ≤ d.addr.toBitVec.toNat) && d.addr != 0x40051b)) = true := by
  decide +kernel

/-- An address at which an executable holds directives is the address of one of them. -/
private theorem addressOfPresent {start pc : Int64} {ds : List (Kraken.Sized Directive)}
    (present : (⟨start, ds⟩ : Executable).directivesAtAddress pc ≠ []) :
    ∃ d ∈ TextLookup.addressed start ds, d.addr = pc := by
  rw [TextLookup.directivesAtAddress_eq] at present
  obtain ⟨x, member⟩ := List.exists_mem_of_ne_nil _ present
  obtain ⟨d, held, -⟩ := List.mem_map.mp member
  exact ⟨d, (List.dropWhile_suffix _).subset ((List.takeWhile_sublist _).subset held),
    of_decide_eq_true (List.all_eq_true.mp List.all_takeWhile d held)⟩

/-- `programText` holds each directive of `stockStubText` at its address. -/
private theorem programTextStubRows (pc : Int64) (present : stockStubText.directivesAtAddress pc ≠ []) :
    programText.directivesAtAddress pc = stockStubText.directivesAtAddress pc := by
  have frame := stubFrame
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq, bne_iff_ne] at frame
  obtain ⟨⟨⟨before, stubEnd⟩, below⟩, inside⟩ := frame
  obtain ⟨d, member, rfl⟩ := addressOfPresent present
  obtain ⟨above, notEnd⟩ := inside d member
  have middle : (⟨0x400120, (Body.bodyText.program ++ allocatorGap 0x4002e4 0x4002f0) ++ stockStubText.program⟩ :
      Executable).directivesAtAddress d.addr = stockStubText.directivesAtAddress d.addr := by
    rw [TextLookup.directivesAtAddress_append_right (fun d' mem eq => by have := below d' mem; rw [eq] at this; omega),
      before]
    rfl
  unfold programText
  rw [TextLookup.directivesAtAddress_append_left (by rw [middle]; exact present)
    (by rw [TextLookup.endAddr_append, before, stubEnd]; exact Ne.symm notEnd), middle]

/-- `programText` places the body, `__rust_alloc`, `__rust_alloc_zeroed`, `memset` and the panic rows. The first four
placements follow from each part's own by `TextLookup.RowsAt.append`, as in `fixtureTextAt`; the panic rows, which
interleave with the allocator's, are checked in `programText` itself by `decide +kernel`. -/
private theorem programTextFixtureAt : FixtureAt programText := by
  refine ⟨?_, ?_, ?_, ?_, TextLookup.DirectivesAt.of_check (by decide +kernel)⟩
  · have placed := TextLookup.RowsAt.append (start := 0x400120) (mid := 0x400120) (stop := 0x4002e4) (ds₁ := [])
      (ds₂ := Body.bodyText.program)
      (ds₃ := allocatorGap 0x4002e4 0x4002f0 ++ stockStubText.program ++ allocatorGap 0x40051b 0x400520 ++
        rustAllocText.program ++ allocatorGap 0x400575 0x400580 ++ panicText.program.take 1 ++
        allocatorGap 0x400582 0x400590 ++ rustAllocZeroedText.program ++ allocatorGap 0x4005d8 0x400640 ++
        memsetText.program ++ allocatorGap 0x40069e 0x4006a0 ++ panicText.program.drop 2)
      Body.bodyTextAt (by decide +kernel)
    simpa only [programText, List.nil_append, List.append_assoc] using placed
  · have placed := TextLookup.RowsAt.append (start := 0x400120) (mid := 0x400520) (stop := 0x400575)
      (ds₁ := Body.bodyText.program ++ allocatorGap 0x4002e4 0x4002f0 ++ stockStubText.program ++
        allocatorGap 0x40051b 0x400520) (ds₂ := rustAllocText.program)
      (ds₃ := allocatorGap 0x400575 0x400580 ++ panicText.program.take 1 ++ allocatorGap 0x400582 0x400590 ++
        rustAllocZeroedText.program ++ allocatorGap 0x4005d8 0x400640 ++ memsetText.program ++
        allocatorGap 0x40069e 0x4006a0 ++ panicText.program.drop 2)
      rustAllocTextAt (by decide +kernel)
    simpa only [programText, List.append_assoc] using placed
  · have placed := TextLookup.RowsAt.append (start := 0x400120) (mid := 0x400590) (stop := 0x4005d8)
      (ds₁ := Body.bodyText.program ++ allocatorGap 0x4002e4 0x4002f0 ++ stockStubText.program ++
        allocatorGap 0x40051b 0x400520 ++ rustAllocText.program ++ allocatorGap 0x400575 0x400580 ++
        panicText.program.take 1 ++ allocatorGap 0x400582 0x400590)
      (ds₂ := rustAllocZeroedText.program)
      (ds₃ := allocatorGap 0x4005d8 0x400640 ++ memsetText.program ++ allocatorGap 0x40069e 0x4006a0 ++
        panicText.program.drop 2)
      rustAllocZeroedTextAt (by decide +kernel)
    simpa only [programText, List.append_assoc] using placed
  · have placed := TextLookup.RowsAt.append (start := 0x400120) (mid := 0x400640) (stop := 0x40069e)
      (ds₁ := Body.bodyText.program ++ allocatorGap 0x4002e4 0x4002f0 ++ stockStubText.program ++
        allocatorGap 0x40051b 0x400520 ++ rustAllocText.program ++ allocatorGap 0x400575 0x400580 ++
        panicText.program.take 1 ++ allocatorGap 0x400582 0x400590 ++ rustAllocZeroedText.program ++
        allocatorGap 0x4005d8 0x400640)
      (ds₂ := memsetText.program) (ds₃ := allocatorGap 0x40069e 0x4006a0 ++ panicText.program.drop 2)
      memsetTextAt (by decide +kernel)
    simpa only [programText, List.append_assoc] using placed

/-- `programText` holds the whole program (`ProgramAt`): the fixture's rows, the stub's directives and the stub's
labels. -/
theorem programTextAt : ProgramAt programText where
  fixture := programTextFixtureAt
  stubRows := programTextStubRows
  stubLabels _ _ label :=
    TextLookup.label?_of_labelAt (of_decide_eq_true (List.all_eq_true.mp
      (show TextLookup.labelsCheck stockStubLabels programText = true by decide +kernel) _ label))

/-! ## The placements that `ProgramAt` gives -/

variable {e : Executable}

/-- Under `ProgramAt e`, `e` holds the directives that `stockStubText` holds at `pc`, when there are some. -/
theorem ProgramAt.stubRow (placed : ProgramAt e) {pc : Int64} {ds : List (Kraken.Sized Directive)}
    (row : stockStubText.directivesAtAddress pc = ds) (present : ds ≠ []) : e.directivesAtAddress pc = ds := by
  rw [placed.stubRows pc (by rw [row]; exact present), row]

/-- Proves a placement structure of the stub's rows and labels for an executable under `ProgramAt` (`placed`) from its
proof for `stockStubText` (`stub`): each row by `ProgramAt.stubRow`, each label by `ProgramAt.stubLabels`. -/
local macro "from_stub " placed:term ", " stub:term : tactic => `(tactic| (
  have stub := $stub
  cases stub
  constructor <;> first
    | exact ($placed).stubLabels _ _ (by decide)
    | exact ($placed).stubRow (by assumption) (List.cons_ne_nil _ _)))

/-- Under `ProgramAt e`, `e` holds the rows of the command-line selection. -/
theorem ProgramAt.cliSelection (placed : ProgramAt e) : StockCliSelectionAt e := by
  from_stub placed, stockStubTextCliSelectionAt

/-- Under `ProgramAt e`, `e` holds the rows of the three host calls and their checks. -/
theorem ProgramAt.setupChecks (placed : ProgramAt e) : StockSetupChecksAt e := by
  from_stub placed, stockStubTextSetupChecksAt

/-- Under `ProgramAt e`, `e` holds the rows of the stack window. -/
theorem ProgramAt.stackWindow (placed : ProgramAt e) : StockStackWindowAt e := by
  from_stub placed, stockStubTextStackWindowAt

/-- Under `ProgramAt e`, `e` holds the four case-selection rows. -/
theorem ProgramAt.caseSelection (placed : ProgramAt e) : StockCaseSelectionAt e := by
  from_stub placed, stockStubTextCaseSelectionAt

/-- Under `ProgramAt e`, for a file whose bytes at `admissionRange` are `stockAdmissionBytes`, `e` satisfies
`StockAdmissionPlacement` with the reader `readStockAdmissionFile file`. -/
theorem ProgramAt.admission (placed : ProgramAt e) (file : List UInt8)
    (slice : admissionRange.slice file = stockAdmissionBytes) :
    StockAdmissionPlacement e (readStockAdmissionFile file) :=
  stockAdmissionPlacementOfFile e file slice
    (fun row member => placed.stubRow ((stockStubTextAdmissionPlacement file slice).directiveAt row member)
      (List.cons_ne_nil _ _))
    (placed.stubLabels _ _ (by decide)) (placed.stubLabels _ _ (by decide))

/-! ## The program bound to a file -/

/-- Returns `programText` when `slice` is `stockStubBytes`, and `none` otherwise: as `stockStubOfSlice`, for the whole
program. -/
def stockProgramOfSlice (slice : List UInt8) : Option Executable :=
  if slice = stockStubBytes then some programText else none

/-- If `stockProgramOfSlice` accepts the bytes of `file` at `stubRange` and returns `e`, then `e` holds the whole
program (`ProgramAt e`) and satisfies `StockAdmissionPlacement` with the reader `readStockAdmissionFile file`, whose
bytes come from the same file. -/
theorem stockProgramFilePlacements (file : List UInt8) {e : Executable}
    (accepted : stockProgramOfSlice (stubRange.slice file) = some e) :
    ProgramAt e ∧ StockAdmissionPlacement e (readStockAdmissionFile file) := by
  unfold stockProgramOfSlice at accepted
  split at accepted
  · cases accepted
    exact ⟨programTextAt, programTextAt.admission file (stockStubFileAdmissionSlice file ‹_›)⟩
  · contradiction

example : stockProgramOfSlice stockStubBytes = some programText := ite_eq_left rfl

example : stockProgramOfSlice (stockStubBytes.take 554) = none := by decide +kernel

end StackOffsetsX64.Program
