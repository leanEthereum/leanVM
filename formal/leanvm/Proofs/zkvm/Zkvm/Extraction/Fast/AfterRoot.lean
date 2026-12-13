module

public import Zkvm.Extraction.Extractor
public import Zkvm.Verifier.Phases
public import Theory.Pcs.Scheme

/-!
# The stack's root, without the verifier's free monad

The extractor starts from `afterRoot` (`Extraction/Extractor.lean`): the verifier's steps 1 and 2,
`announceSizesAndRoot`, a `VerifierProgram` run by `runPure` (every permutation answered by
`default`).
`VerifierProgram`'s constructors hold continuations
(`read : (E → VerifierProgram α) → VerifierProgram α`, …), which the cost compiler does not take.
Here the same steps are plain state-passing functions in `Option`:

* `absorbPure`: the sponge's `absorb` with every permutation `default`; `readPure n`: read and
  absorb `n` scalars (`runPure_readScalars`); `commitPure`: read a root (`runPure_readCommitment`);
* `readSizesPure`, `commitStackPure`: `readAnnouncedSizes` and `commitStack` (`runPure_readSizes`,
  `runPure_commitStack`);
* **`afterRootDirect_eq`**: `afterRootDirect` is `afterRoot`;
* **`announced_of_afterRoot`**: the layout and the rate `afterRoot` returns are the ones the proof
  announces (`announced`, which the statement's budget reads).

The lighter layout: the extractor reads of the layout only `logMemory`, `logBytecode`,
`placements`, `stackLog`, `stackLanes` and `tableLogHeights`. `buildLayoutLite` computes only these (no bus
blocks, no forms, no bytecode copy), and is `buildLayout` followed by `layoutLite`
(`buildLayoutLite_eq`); `afterRootLite` is `afterRoot` with its layout so cut
(`afterRootLite_eq`).

The run's algebra: `runPure_bind` (a sequence runs as its first program, then the continuation),
`runPure_readScalars_bind`.
-/

namespace LeanVM.Extraction.Fast

open LeanVM.Parameters Pcs.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile Iop
  Common Common.Parameters Common.Transcript
open LeanVM.Protocol.Verifier Pcs.Verifier Common.KeccakHash LeanVM.Extraction

public section

/-! ## The run's algebra -/

/-- `runPure` without `Id.run`: the run with every permutation answered by `default`. -/
abbrev runDefault {α : Type} (p : VerifierProgram α) (s : VerifierProgramState) : Option (α ×
    VerifierProgramState) :=
  Iop.run (m := Id) (fun _ ↦ default) p s

/-- A sequence runs as its first program, then the continuation on the first's value. -/
theorem runDefault_bind {α β : Type} (p : VerifierProgram α) (f : α → VerifierProgram β) (s :
    VerifierProgramState) :
    runDefault (p.bind f) s = (runDefault p s).bind fun r ↦ runDefault (f r.1) r.2 := by
  induction p generalizing s with
  | ret a => rfl
  | fail => rfl
  | read k ih =>
    simp only [runDefault, VerifierProgram.bind, Iop.run]
    split
    · exact ih _ _
    · rfl
  | sample k ih => exact ih _ _
  | grind b k ih =>
    simp only [runDefault, VerifierProgram.bind, Iop.run]
    split
    · show (if powOk b _ = true then _ else none) = Option.bind (if powOk b _ = true then _ else none) _
      split
      · exact ih _
      · rfl
    · rfl
  | commit h w r k ih =>
    simp only [runDefault, VerifierProgram.bind, Iop.run]
    split
    · split
      · exact ih _
      · rfl
    · rfl
  | query i ps k ih =>
    simp only [runDefault, VerifierProgram.bind, Iop.run]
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
@[expose] def absorbPure (sp : Common.Transcript.Sponge) (x : E) (tag : ℕ) : Common.Transcript.Sponge :=
  let sp : Common.Transcript.Sponge := if sp.pending.length = rateScalars then ⟨default, [], sp.ground⟩ else sp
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
  simp only [runPure, VerifierProgram.readScalar, Iop.run, readPure]
  rcases takeScalar s.proof with _ | ⟨x, rest⟩ <;> rcases s.sponge.ground with _ | g
  · rfl
  · rfl
  · simp only [Common.Transcript.absorb, Common.Transcript.duplex, absorbPure]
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

/-- Read a root (`VerifierProgram.readCommitment height width row`): two scalars, absorbed and
recorded; the root is kept with its shape. -/
@[expose] def commitPure (height width row : ℕ) (s : VerifierProgramState) : Option (Unit ×
    VerifierProgramState) :=
  match takeScalar s.proof, s.sponge.ground with
  | some (x0, rest0), none =>
    match takeScalar rest0 with
    | some (x1, rest) =>
      some ((), { s with
        sponge := absorbPure (absorbPure s.sponge x0 dsObserve) x1 dsObserve
        proof := rest
        roots := s.roots ++ [(digestFromHalves (x0, x1), height, width, row)]
        read := { s.read with scalars := s.read.scalars ++ [x0, x1] } })
    | none => none
  | _, _ => none

theorem runPure_readCommitment (height width row : ℕ) (s : VerifierProgramState) :
    runPure (VerifierProgram.readCommitment height width row) s = commitPure height width row s := by
  simp only [runPure, VerifierProgram.readCommitment, Iop.run, commitPure]
  rcases takeScalar s.proof with _ | ⟨x0, rest0⟩ <;> rcases s.sponge.ground with _ | g
  · rfl
  · rfl
  · dsimp only
    rcases takeScalar rest0 with _ | ⟨x1, rest⟩
    · rfl
    · simp only [Common.Transcript.absorb, Common.Transcript.duplex, absorbPure]
      simp only [Id.run, bind, pure]
      split_ifs <;> simp_all
  · rfl

/-! ## Steps 1 and 2 -/

/-- `readAnnouncedSizes bytecode` (`Spec/Zkvm/Verifier/Lib.lean`), run: the announced sizes, read and
checked (`sizesOf`), and the layout they give. -/
@[expose] def readSizesPure (bytecode : List K) (s : VerifierProgramState) :
    Option ((Layout × ℕ) × VerifierProgramState) :=
  (readPure (2 + tables.length) s).bind fun r ↦ (sizesOf bytecode r.1).map fun x ↦ (x, r.2)

theorem runPure_readSizes (bytecode : List K) (s : VerifierProgramState) :
    runPure (readAnnouncedSizes bytecode) s = readSizesPure bytecode s := by
  simp only [readAnnouncedSizes_eq, readSizesPure, runPure_readScalars_bind, runPure_liftOption]

/-- `commitStack logN logInvRate lanes`, run: the stack's root, at the shape of the ladder's first
level, `lanes` words a leaf carried. -/
@[expose] def commitStackPure (logN logInvRate lanes : ℕ) (s : VerifierProgramState) :
    Option (Unit × VerifierProgramState) :=
  match Whir.ladder logN logInvRate with
  | some (level :: _) => commitPure (logN - level.fold + level.logInvRate) (2 ^ level.fold) lanes s
  | _ => none

theorem runPure_commitStack (logN logInvRate lanes : ℕ) (s : VerifierProgramState) :
    runPure (commitStack logN logInvRate lanes) s = commitStackPure logN logInvRate lanes s := by
  unfold commitStack commitStackPure
  cases Whir.ladder logN logInvRate with
  | none => rfl
  | some config =>
    cases config with
    | nil => rfl
    | cons level _ =>
      exact runPure_readCommitment (logN - level.fold + level.logInvRate) (2 ^ level.fold) lanes s

/-- The verifier's state at the start: the sponge's default state, the proof unread, no root. -/
@[expose] def initialState (π : Proof) : VerifierProgramState := ⟨⟨default, [], none⟩, π, [], {}⟩

/-- **`afterRoot`, direct**: the announced sizes, then the stack's root. -/
@[expose] def afterRootDirect (bytecode : List K) (π : Proof) :
    Option ((Layout × ℕ) × VerifierProgramState) :=
  (readSizesPure bytecode (initialState π)).bind fun r ↦
    (commitStackPure r.1.1.stackLog r.1.2 r.1.1.stackLanes r.2).map fun t ↦ (r.1, t.2)

/-- **`afterRootDirect` is `afterRoot`.** -/
theorem afterRootDirect_eq (bytecode : List K) (π : Proof) :
    afterRootDirect bytecode π = afterRoot bytecode π := by
  show _ = runPure (announceSizesAndRoot bytecode) (initialState π)
  unfold announceSizesAndRoot afterRootDirect
  rw [runPure_bind, runPure_readSizes]
  cases readSizesPure bytecode (initialState π) with
  | none => rfl
  | some r =>
    obtain ⟨⟨layout, R⟩, s1⟩ := r
    show (commitStackPure layout.stackLog R layout.stackLanes s1).map (fun t ↦ ((layout, R), t.2)) =
      runPure (commitStack layout.stackLog R layout.stackLanes >>= fun _ ↦ pure (layout, R)) s1
    rw [runPure_bind, runPure_commitStack]
    cases commitStackPure layout.stackLog R layout.stackLanes s1 <;> rfl

/-! ## The announced shape -/

/-- **The shape `afterRoot` reads is the one the proof announces** (`announced`, which the
statement's budget reads). -/
theorem announced_of_afterRoot {bytecode : List K} {π : Proof} {layout : Layout} {R : ℕ}
    {st : VerifierProgramState} (h : afterRoot bytecode π = some ((layout, R), st)) :
    announcedLayoutAndRate bytecode π = some (layout, R) := by
  rw [← afterRootDirect_eq] at h
  unfold afterRootDirect at h
  obtain ⟨r, hr, hc⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨t, -, ht⟩ := Option.map_eq_some_iff.1 hc
  have h1 : r.1 = (layout, R) := congrArg Prod.fst ht
  unfold announcedLayoutAndRate
  rw [runPure_readSizes, show (⟨⟨default, [], none⟩, π, [], {}⟩ : VerifierProgramState) =
    initialState π from rfl, hr]
  exact congrArg some h1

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
  unfold buildLayoutLite layoutOfLength buildLayout minLogMem maxLogMem
  cases log2Strict bytecode.length with
  | none => rfl
  | some logLength =>
    dsimp only
    split_ifs <;> rfl

/-- An `afterRoot` result with its layout cut to the fields the extractor reads. -/
@[expose] def liteResult (r : (Layout × ℕ) × VerifierProgramState) : (LayoutLite × ℕ) ×
    VerifierProgramState :=
  ((layoutLite r.1.1, r.1.2), r.2)

/-- `readSizesPure` with the lighter layout. -/
@[expose] def readSizesLite (bytecode : List K) (s : VerifierProgramState) :
    Option ((LayoutLite × ℕ) × VerifierProgramState) :=
  (readPure (2 + tables.length) s).bind fun r ↦
    if (r.1.all fun value ↦ value.limb 1 = 0) then
      let logMemory := kToNat ((r.1.headD 0).limb 0)
      let tableRows := ((r.1.drop 1).take tables.length).map fun value ↦ kToNat (value.limb 0)
      let logInverseRate := kToNat ((r.1.getLastD 0).limb 0)
      if 1 ≤ logInverseRate ∧ logInverseRate ≤ 4 then
        (buildLayoutLite bytecode logMemory tableRows).bind fun layout ↦
          if Whir.minLogStack ≤ layout.stackLog ∧ layout.stackLog ≤ Whir.maxLogStack then
            some ((layout, logInverseRate), r.2)
          else none
      else none
    else none

theorem bind_map_layoutLite (o : Option Layout) (R : ℕ) (st : VerifierProgramState) :
    (o.map layoutLite).bind (fun layout ↦
        if Whir.minLogStack ≤ layout.stackLog ∧ layout.stackLog ≤ Whir.maxLogStack then
          some ((layout, R), st)
        else none) =
      Option.map liteResult ((o.bind fun layout ↦
        if Whir.minLogStack ≤ layout.stackLog ∧ layout.stackLog ≤ Whir.maxLogStack then
          some (layout, R)
        else none).map fun x ↦ (x, st)) := by
  cases o with
  | none => rfl
  | some layout =>
    show (if Whir.minLogStack ≤ layout.stackLog ∧ layout.stackLog ≤ Whir.maxLogStack then
        some ((layoutLite layout, R), st) else none) =
      Option.map liteResult ((if Whir.minLogStack ≤ layout.stackLog ∧
        layout.stackLog ≤ Whir.maxLogStack then some (layout, R) else none).map fun x ↦ (x, st))
    split_ifs <;> rfl

theorem readSizesLite_eq (bytecode : List K) (s : VerifierProgramState) :
    readSizesLite bytecode s = (readSizesPure bytecode s).map liteResult := by
  unfold readSizesLite readSizesPure sizesOf
  cases readPure (2 + tables.length) s with
  | none => rfl
  | some r =>
    simp only [Option.bind_some]
    split_ifs <;>
      first
      | (rw [buildLayoutLite_eq]; exact bind_map_layoutLite _ _ _)
      | rfl

/-- `afterRootDirect` with the lighter layout. -/
@[expose] def afterRootLite (bytecode : List K) (π : Proof) :
    Option ((LayoutLite × ℕ) × VerifierProgramState) :=
  (readSizesLite bytecode (initialState π)).bind fun r ↦
    (commitStackPure r.1.1.stackLog r.1.2 r.1.1.stackLanes r.2).map fun t ↦ (r.1, t.2)

/-- **`afterRootLite` is `afterRoot`, its layout cut to the fields the extractor reads.** -/
theorem afterRootLite_eq (bytecode : List K) (π : Proof) :
    afterRootLite bytecode π = (afterRoot bytecode π).map liteResult := by
  rw [← afterRootDirect_eq]
  unfold afterRootLite afterRootDirect
  rw [readSizesLite_eq]
  cases readSizesPure bytecode (initialState π) with
  | none => rfl
  | some r =>
    show Option.map _ (commitStackPure r.1.1.stackLog r.1.2 r.1.1.stackLanes r.2) =
      Option.map liteResult
        (Option.map _ (commitStackPure r.1.1.stackLog r.1.2 r.1.1.stackLanes r.2))
    cases commitStackPure r.1.1.stackLog r.1.2 r.1.1.stackLanes r.2 <;> rfl

end

end LeanVM.Extraction.Fast
