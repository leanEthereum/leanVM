module

public import LeanVM.Protocol.Extraction.Extractor
public import LeanVM.Protocol.Verifier.Phases

/-!
# The announced sizes, without the verifier's free monad

The extractor runs the verifier's first step, a `VerifierProgram`, by `runPure` (every permutation answered by
`default`). `VerifierProgram`'s constructors hold continuations
(`read : (E → VerifierProgram α) → VerifierProgram α`, …), which the cost compiler does not take.
Here the same step is made of plain state-passing functions in `Option`:

* `absorbPure`: the sponge's `absorb` with every permutation `default`; `readPure n`: read and
  absorb `n` scalars (`runPure_readScalars`);
* `readSizesPure`: `readAnnouncedSizes` (`runPure_readSizes`);

The lighter layout: the extractor reads of the layout only `logMemory`, `logBytecode`, `placements`,
`stackLog`, `stackLanes` and `tableLogHeights`. `buildLayoutLite` computes only these (no bus blocks, no
forms, no bytecode copy), and is `buildLayout` followed by `layoutLite` (`buildLayoutLite_eq`).

The run's algebra: `runPure_bind` (a sequence runs as its first program, then the continuation),
`runPure_readScalars_bind`.
-/

namespace LeanVM.Extraction.Fast

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Parameters.Whir LeanVM.Protocol.KeccakHash LeanVM.Extraction

public section

/-! ## The run's algebra -/

/-- `runPure` without `Id.run`: the run with every permutation answered by `default`. -/
abbrev runDefault {α : Type} (p : VerifierProgram α) (s : VerifierProgramState) : Option (α ×
    VerifierProgramState) :=
  Compile.run (m := Id) (fun _ ↦ default) p s

/-- A sequence runs as its first program, then the continuation on the first's value. -/
theorem runDefault_bind {α β : Type} (p : VerifierProgram α) (f : α → VerifierProgram β) (s :
    VerifierProgramState) :
    runDefault (p.bind f) s = (runDefault p s).bind fun r ↦ runDefault (f r.1) r.2 := by
  induction p generalizing s with
  | ret a => rfl
  | fail => rfl
  | read k ih =>
    simp only [runDefault, VerifierProgram.bind, Compile.run]
    split
    · exact ih _ _
    · rfl
  | sample k ih => exact ih _ _
  | grind b k ih =>
    simp only [runDefault, VerifierProgram.bind, Compile.run]
    split
    · show (if powOk b _ = true then _ else none) = Option.bind (if powOk b _ = true then _ else none) _
      split
      · exact ih _
      · rfl
    · rfl
  | commit h w r k ih =>
    simp only [runDefault, VerifierProgram.bind, Compile.run]
    split
    · exact ih _
    · rfl
  | query i ps k ih =>
    simp only [runDefault, VerifierProgram.bind, Compile.run]
    split
    · simp only [bind]
      split
      · exact ih _ _
      · rfl
    · rfl

/-- **`runPure` of a sequence**: the first program's run, then the continuation's. -/
theorem runPure_bind {α β : Type} (p : VerifierProgram α) (f : α → VerifierProgram β) (s :
    VerifierProgramState) :
    runPure (p >>= f) s = (runPure p s).bind fun r ↦ runPure (f r.1) r.2 :=
  runDefault_bind p f s

theorem runPure_liftOption {α : Type} (o : Option α) (s : VerifierProgramState) :
    runPure (liftOption o) s = o.map fun a ↦ (a, s) := by
  cases o <;> rfl

/-! ## The sponge and the reads -/

/-- `absorb` with every permutation answered by `default`: a full queue is replaced by the
default state with an empty queue, then the scalar joins the queue. -/
@[expose] def absorbPure (sp : Compile.Sponge) (x : E) (tag : ℕ) : Compile.Sponge :=
  let sp : Compile.Sponge := if sp.pending.length = rateScalars then ⟨default, [], sp.ground⟩ else sp
  { sp with pending := sp.pending ++ [(x, tag)] }

/-- Read `n` prover scalars off the proof's bytes, each absorbed with `dsObserve` and recorded
(`VerifierProgram.readScalars`). -/
@[expose] def readPure : ℕ → VerifierProgramState → Option (List E × VerifierProgramState)
  | 0, s => some ([], s)
  | n + 1, s =>
    match takeScalar s.proof, s.sponge.ground with
    | some (x, rest), none =>
      (readPure n { s with
        sponge := absorbPure s.sponge x dsObserve
        proof := rest
        read := { s.read with scalars := s.read.scalars ++ [x] } }).map fun r ↦ (x :: r.1, r.2)
    | _, _ => none

/-- One read, run. -/
theorem runPure_readScalar (s : VerifierProgramState) :
    runPure VerifierProgram.readScalar s = (readPure 1 s).map fun r ↦ (r.1.headD 0, r.2) := by
  simp only [runPure, VerifierProgram.readScalar, Compile.run, readPure]
  rcases takeScalar s.proof with _ | ⟨x, rest⟩ <;> rcases s.sponge.ground with _ | g
  · rfl
  · rfl
  · simp only [Compile.absorb, Compile.duplex, absorbPure]
    split <;> rfl
  · rfl

/-- **`readScalars`, run**, is `readPure`. -/
theorem runPure_readScalars (n : ℕ) (s : VerifierProgramState) :
    runPure (VerifierProgram.readScalars n) s = readPure n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    show runPure (VerifierProgram.readScalar >>= fun y ↦ VerifierProgram.readScalars n >>= fun ys
        ↦ pure (y :: ys)) s = _
    rw [runPure_bind, runPure_readScalar]
    simp only [readPure]
    split
    · simp only [Option.map_some, Option.bind_some, List.headD_cons, runPure_bind, ih]
      rcases readPure n _ with _ | r <;> rfl
    · rfl

theorem runPure_readScalars_bind {β : Type} (n : ℕ) (f : List E → VerifierProgram β) (s :
    VerifierProgramState) :
    runPure (VerifierProgram.readScalars n >>= f) s = (readPure n s).bind fun r ↦ runPure (f r.1)
        r.2 := by
  rw [runPure_bind, runPure_readScalars]

/-! ## Steps 1 and 2 -/

/-- `readAnnouncedSizes bytecode` (`Spec/Verifier/Lib.lean`), run: the announced sizes, read and
checked (`sizesOf`), and the layout they give. -/
@[expose] def readSizesPure (bytecode : List K) (s : VerifierProgramState) :
    Option ((Layout × ℕ) × VerifierProgramState) :=
  (readPure (2 + tables.length) s).bind fun r ↦ (sizesOf bytecode r.1).map fun x ↦ (x, r.2)

theorem runPure_readSizes (bytecode : List K) (s : VerifierProgramState) :
    runPure (readAnnouncedSizes bytecode) s = readSizesPure bytecode s := by
  simp only [readAnnouncedSizes_eq, readSizesPure, runPure_readScalars_bind, runPure_liftOption]

/-! ## The lighter layout -/

/-- The fields of a layout the extractor reads. -/
structure LayoutLite where
  logMemory : ℕ
  logBytecode : ℕ
  placements : List (Option Placement)
  stackLog : ℕ
  stackLanes : ℕ
  tableLogHeights : List ℕ

/-- A layout's fields the extractor reads. -/
@[expose] def layoutLite (layout : Layout) : LayoutLite :=
  ⟨layout.logMemory, layout.logBytecode, layout.placements, layout.stackLog, layout.stackLanes,
    layout.tableLogHeights⟩

/-- `buildLayoutLite`, from the bytecode's length: the layout reads no more of the bytecode. -/
@[expose] def layoutOfLength (length logMemory : ℕ) (tableRows : List ℕ) : Option LayoutLite :=
  match log2Strict length with
  | none => none
  | some logLength =>
    if busBits ≤ logLength ∧ 1 ≤ logMemory ∧ logMemory ≤ 30 ∧
        tableRows.all (· ≤ 2 ^ 30) ∧ logLength - busBits ≤ 30 ∧
        tableRows.length = tables.length then
      let logBytecode := logLength - busBits
      let tableLogHeights := List.zipWith (fun rows floor ↦ max (log2Ceil rows) floor) tableRows
        tableLogFloors
      let placed := placementsOf (columnKappas logMemory logBytecode tableLogHeights)
      some ⟨logMemory, logBytecode, placed.1, placed.2.1, placed.2.2, tableLogHeights⟩
    else none

/-- `buildLayout`, only the fields the extractor reads: no bus blocks, no copy of the bytecode. -/
@[expose] def buildLayoutLite (bytecode : List K) (logMemory : ℕ) (tableRows : List ℕ) :
    Option LayoutLite :=
  layoutOfLength bytecode.length logMemory tableRows

/-- **`buildLayoutLite` is `buildLayout`'s fields the extractor reads.** -/
theorem buildLayoutLite_eq (bytecode : List K) (logMemory : ℕ) (tableRows : List ℕ) :
    buildLayoutLite bytecode logMemory tableRows =
      (buildLayout bytecode logMemory tableRows).map layoutLite := by
  unfold buildLayoutLite layoutOfLength buildLayout minLogMem maxLogMem maxLogRows maxLogBytecode
  cases log2Strict bytecode.length with
  | none => rfl
  | some logLength =>
    dsimp only
    split_ifs <;> rfl

end

end LeanVM.Extraction.Fast
