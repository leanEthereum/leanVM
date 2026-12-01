/-
  LeanVM.FvEntry.Replay

  The unchecked replay of a proof (`verifier::replay_unchecked`, `crates/verifier/src/lib.rs`): the summary
  `aggregate` reads out of a child's proof, or the error it fails with.
-/

module

public import Statement.Verifier.Lib

/-!
# The unchecked replay (`replay_unchecked`, `crates/verifier/src/lib.rs`)

`replayUnchecked bytecodeLen iv publicInput proof` is the Rust's
`replay_unchecked(bytecode_len, fiat_shamir_iv, public_input, proof)`, function by function: `replay`, `replay_bus`,
`replay_sumcheck`, `replay_keccak`, `replay_whir` and `sample_queries` over the transcript's operations with its
checks off (`Transcript::new(.., false)`): `next_scalar`, `sample`, `grind_check` (the nonce read and absorbed, its
proof of work not checked), `merkle_paths` (the phase's shape and positions, no root) and `finish`. It computes no
value of the protocol: it fails, with the Rust's `VerifierError`, only on a proof it cannot walk (an announced size
out of range, a stream or openings of the wrong length, a phase of the wrong shape or at positions the protocol did
not sample), and returns the walk's `Summary`. The sponge is the statement's (`absorb`, `squeeze`, `absorbNonce`
over Keccak-f[1600]). `leanvm-verify --replay-batch` runs it, and `scripts/fuzz-verifier.py --replay` compares it
with the Rust's on the verifier fixtures and their mutations.
-/

@[expose] public section

namespace LeanVM.FvEntry.Replay

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

/-- The `VerifierError`s a replay can return (`lib.rs`), and the assertion of `Sponge::absorb` (`transcript.rs`),
a panic in the Rust that the replay's order never reaches. -/
inductive ReplayError where
  | notPowerOfTwo
  | streamExhausted
  | merkleOpeningMissing
  | merkleOpeningShape
  | merkleOpeningPosition
  | streamNotConsumed
  | merkleNotConsumed
  | announcedTableSizes
  | whirShape
  | queryCountLadder
  | announcedHighLimb
  | pcsInverseRate
  | committedSize
  | groundPending
  deriving DecidableEq

/-- The Rust's name of the error (`VerifierError`'s `Debug`). -/
def ReplayError.name : ReplayError → String
  | .notPowerOfTwo => "NotPowerOfTwo"
  | .streamExhausted => "StreamExhausted"
  | .merkleOpeningMissing => "MerkleOpeningMissing"
  | .merkleOpeningShape => "MerkleOpeningShape"
  | .merkleOpeningPosition => "MerkleOpeningPosition"
  | .streamNotConsumed => "StreamNotConsumed"
  | .merkleNotConsumed => "MerkleNotConsumed"
  | .announcedTableSizes => "AnnouncedTableSizes"
  | .whirShape => "WhirShape"
  | .queryCountLadder => "QueryCountLadder"
  | .announcedHighLimb => "AnnouncedHighLimb"
  | .pcsInverseRate => "PcsInverseRate"
  | .committedSize => "CommittedSize"
  | .groundPending => "GroundPending"

/-- What a replay leaves (`Summary`, `lib.rs`): the announced sizes, the point the bus's bytecode sumcheck leaves the
stacked bytecode at, and the stream positions the Keccak reduction reads (`start`, `end`). -/
structure Summary where
  /-- The memory's log size. -/
  logMemory : ℕ
  /-- Each table's announced row count. -/
  tableRows : List ℕ
  /-- The rate exponent. -/
  logInvRate : ℕ
  /-- `bytecode_point`. -/
  bytecodePoint : List E
  /-- `keccak_scalars`. -/
  keccakScalars : ℕ × ℕ

/-! ## The transcript, its checks off (`transcript.rs`) -/

/-- A replay's transcript: the sponge, the scalars not yet read, how many were read (`stream_offset`), and the phases
of openings not yet read. -/
structure Transcript where
  /-- The sponge. -/
  sponge : Sponge
  /-- The scalars not yet read. -/
  stream : List E
  /-- How many scalars were read. -/
  offset : ℕ
  /-- The phases not yet read. -/
  openings : List (List Opening)

/-- A step of the replay. -/
abbrev ReplayM : Type → Type := StateT Transcript (Except ReplayError)

/-- `require(condition, error)`. -/
def require (condition : Bool) (error : ReplayError) : ReplayM Unit :=
  unless condition do throw error

/-- `next`: the next scalar, not absorbed. -/
def next : ReplayM E := do
  let t ← get
  match t.stream with
  | [] => throw .streamExhausted
  | x :: xs =>
    set { t with stream := xs, offset := t.offset + 1 }
    pure x

/-- `Sponge::absorb`'s assertion: no grind's challenge waits. -/
def noGround : ReplayM Unit := do
  require (← get).sponge.ground.isNone .groundPending

/-- `next_scalar`: the next scalar, absorbed. -/
def nextScalar : ReplayM E := do
  let x ← next
  noGround
  modify fun t ↦ { t with sponge := Id.run (absorb keccakF1600 t.sponge x dsObserve) }
  pure x

/-- `next_scalars(count)`. -/
def nextScalars (count : ℕ) : ReplayM (List E) :=
  (List.range count).mapM fun _ ↦ nextScalar

/-- `skip_scalars(count)`. -/
def skipScalars (count : ℕ) : ReplayM Unit := do
  for _ in [0:count] do
    discard nextScalar

/-- `sample`. -/
def sample : ReplayM E := do
  let t ← get
  let (c, sponge) := Id.run (squeeze keccakF1600 t.sponge)
  set { t with sponge := sponge }
  pure c

/-- `samples(count)`. -/
def samples (count : ℕ) : ReplayM (List E) :=
  (List.range count).mapM fun _ ↦ sample

/-- `skip_samples(count)`. -/
def skipSamples (count : ℕ) : ReplayM Unit := do
  for _ in [0:count] do
    discard sample

/-- `grind_check(bits)` unchecked: nothing at zero bits, else the nonce read and absorbed with its tag and permuted
(`absorb_nonce`), its proof of work not checked. -/
def grindCheck (bits : ℕ) : ReplayM Unit :=
  if bits = 0 then pure ()
  else do
    let nonce ← next
    noGround
    modify fun t ↦ { t with sponge := (Id.run (absorbNonce keccakF1600 t.sponge nonce)).2 }

/-- `merkle_paths(block_length, queries, leaf_words)`: the next phase, every path of `leaf_words` words and
`log2_strict(block_length)` siblings, at the positions `queries`, in order. -/
def merklePaths (blockLength : ℕ) (queries : List ℕ) (leafWords : ℕ) : ReplayM Unit := do
  let some height := log2Strict blockLength | throw .notPowerOfTwo
  let t ← get
  match t.openings with
  | [] => throw .merkleOpeningMissing
  | paths :: rest =>
    set { t with openings := rest }
    require (paths.all fun path ↦ path.leaf.length == leafWords && path.path.length == height)
      .merkleOpeningShape
    require (paths.map (·.leafIndex) == queries) .merkleOpeningPosition

/-- `finish`: nothing of the proof is left unread. -/
def finish : ReplayM Unit := do
  let t ← get
  require t.stream.isEmpty .streamNotConsumed
  require t.openings.isEmpty .merkleNotConsumed

/-- `replay_sumcheck(transcript, count, rounds, eq_factor, challenges)`: each round its `count - 1` coefficients, its
grind and its challenge, appended to `challenges`. -/
def replaySumcheck (count : ℕ) (eqFactor : Bool) (rounds : ℕ) (challenges : List E) : ReplayM (List E) := do
  let mut challenges := challenges
  for _ in [0:rounds] do
    skipScalars (count - 1)
    grindCheck (grindingBits (count - 1 + if eqFactor then 1 else 0))
    challenges := challenges ++ [← sample]
  return challenges

/-! ## The layout's sizes (`layout.rs`) -/

/-- `N_TABLES`. -/
def nTables : ℕ := 6

/-- `PUSH_BLOCKS`: each table's blocks on the bus's push side. -/
def pushBlocks : List ℕ := [5, 5, 3, 5, 5, 28]

/-- `N_CONSTRAINTS`: the tables' constraints. -/
def nConstraints : ℕ := 2

/-- `STACKED_WIDTHS`: each table's columns with a block of their own in the stack, the `KECCAK` table's but its input
and output lanes and its spare slots' columns. -/
def stackedWidths : List ℕ :=
  tableWidths.zipIdx.map fun (width, t) ↦ if t = opKeccak then width - (2 * 25 + qkeccakSpare) else width

/-- `Sizes`: the layout's sizes alone, the Keccak reduction's shape by its `log_steps`. -/
structure Sizes where
  /-- `log_memory`. -/
  logMemory : ℕ
  /-- `log_bytecode`, in tuples of `2 ^ BUS_BITS` words. -/
  logBytecode : ℕ
  /-- `stack_log`. -/
  stackLog : ℕ
  /-- `table_log_heights`. -/
  tableLogHeights : List ℕ
  /-- `keccak.log_steps`. -/
  keccakLogSteps : ℕ

/-- `sizes(bytecode_len, log_memory, table_rows)`, with `build_layout`'s checks of the announced sizes. -/
def sizes (bytecodeLen logMemory : ℕ) (tableRows : List ℕ) : Except ReplayError Sizes := do
  let some logBytecode := log2Strict bytecodeLen | throw .notPowerOfTwo
  unless 1 ≤ logMemory ∧ logMemory ≤ 30 ∧ tableRows.all (· ≤ 2 ^ 30) ∧ busBits ≤ logBytecode ∧
      logBytecode ≤ 30 + busBits do
    throw .announcedTableSizes
  let logBytecode := logBytecode - busBits
  let heights := List.zipWith (fun rows floor ↦ max (log2Ceil rows) floor) tableRows tableLogFloors
  let logSteps := heights.getD opKeccak 0
  let words := 3 * 2 ^ logMemory + 2 ^ logBytecode + 2 ^ (logSteps + qkeccakSlotBits) +
    (List.zipWith (fun columns height ↦ columns * 2 ^ height) stackedWidths heights).sum
  pure ⟨logMemory, logBytecode, max Whir.minLogStack (log2Ceil words), heights, logSteps⟩

/-! ## The bus (`bus.rs`) -/

/-- One iteration of `replay_bus`'s GKR loop, of `step` layers, the last one if `last`: the point `y`, then `x`. -/
def gkrStep (step : ℕ) (last : Bool) (point : List E) : ReplayM (List E) := do
  grindCheck (grindingBits (nTrees - 1))
  let _ ← sample
  let x ← replaySumcheck (2 ^ step + 1) true point.length []
  skipScalars (nTrees * 2 ^ step)
  grindCheck (grindingBits (if last then 2 * step else step))
  let y ← samples step
  pure (y ++ x)

/-- `replay_bus`'s GKR loop over `depth` layers, `while layer > 0`: one layer when the count left is odd, two
otherwise; at most `depth` iterations. -/
def gkrLayers (depth : ℕ) : ReplayM (List E) := do
  let mut layer := depth
  let mut point := []
  for _ in [0:depth] do
    if 0 < layer then
      let step := if layer % 2 = 1 then 1 else 2
      point ← gkrStep step (layer == step) point
      layer := layer - step
  return point

/-- The push side's depth in `replay_bus`, from its blocks' rows: the framework's, then each table's. -/
def busDepth (sz : Sizes) : ℕ :=
  log2Ceil (1 + 2 ^ sz.logMemory + 2 ^ sz.logBytecode +
    (List.zipWith (fun blocks height ↦ blocks * 2 ^ height) pushBlocks sz.tableLogHeights).sum)

/-- `replay_bus(sizes, transcript)`: where the bytecode sumcheck leaves the stacked bytecode. -/
def replayBus (sz : Sizes) : ReplayM (List E) := do
  let depth := busDepth sz
  require (depth < 64) .announcedTableSizes
  grindCheck (busGrindingBits depth)
  skipSamples (2 ^ busBits + 1)
  skipScalars 2
  let point ← gkrLayers depth
  skipScalars 5
  let point ← replaySumcheck 3 false busBits (point.take sz.logBytecode)
  let _ ← nextScalar
  pure point

/-! ## The Keccak reduction (`keccak.rs`) -/

/-- `PACK_BITS`. -/
def keccakPackBits : ℕ := 4

/-- `replay_keccak`'s layers, `depth` of them, on `log_steps` rows. -/
def keccakLayers (logSteps depth : ℕ) : ReplayM Unit := do
  for _ in [0:depth] do
    skipScalars productBits
    grindCheck (grindingBits (productBits - 1))
    discard sample
    discard (replaySumcheck 3 true (logSteps - keccakPackBits + keccakSegmentBits) [])
    discard (replaySumcheck 4 false keccakLocalBits [])
    skipScalars 3
    grindCheck (grindingBits 2)
    discard sample

/-- `replay_keccak(transcript, shape, log_steps)`, the shape's `log_steps` `shapeSteps` and its depth
`KECCAK_DEPTH`. -/
def replayKeccak (shapeSteps logSteps : ℕ) : ReplayM Unit := do
  require (logSteps == shapeSteps && keccakPackBits ≤ shapeSteps) .announcedTableSizes
  grindCheck (grindingBits (keccakSegmentBits + keccakLaneBits))
  skipSamples (keccakSegmentBits + keccakLaneBits)
  if 1 < keccakSegments then
    discard nextScalar
  keccakLayers shapeSteps keccakDepth
  if 1 < keccakSegments then
    let _ ← replaySumcheck 3 false qkeccakSlotBits []
    discard nextScalar
  let _ ← replaySumcheck 3 false keccakPackBits []
  let _ ← replaySumcheck 3 false qkeccakSlotBits []
  skipScalars kBits

/-! ## The opening (`whir.rs`) -/

/-- `sample_queries(transcript, block_length, count)`: `while` fewer than `count` positions, a sample yields up to
`128 / depth` positions of `depth` bits, low bits first, from the 128-bit integer of its two limbs; at most `count`
iterations, each yielding one at least. -/
def sampleQueries (blockLength count : ℕ) : ReplayM (List ℕ) := do
  let some depth := log2Strict blockLength | throw .notPowerOfTwo
  let mut result := []
  for _ in [0:count] do
    if result.length < count then
      let word := eToNat (← sample)
      let n := min (128 / depth) (count - result.length)
      result := result ++ (List.range n).map fun c ↦ (word >>> (c * depth)) % 2 ^ depth
  return result

/-- `replay_whir(transcript, log_n, log_inv_rate)`, its levels `derive_config`'s (`Whir.ladder`): each level's
rounds (four scalars, a grind, two challenges each); a non-final level's next root and high part, OOD sample, queries
and `lambda`, then its paths; the final level's folded lane, queries, paths and closing sumcheck. -/
def replayWhir (logN logInvRate : ℕ) : ReplayM Unit := do
  let some config := Whir.ladder logN logInvRate
    | throw (if Whir.Admissible logN logInvRate then .queryCountLadder else .whirShape)
  let mut folded := 0
  for (lv, level) in config.zipIdx do
    for _ in [0:lv.fold] do
      skipScalars 4
      grindCheck Whir.foldGrindingBits
      skipSamples 2
    folded := folded + lv.fold
    let mu := logN - folded
    let blockLength := 2 ^ (mu + lv.logInvRate)
    let leafWords := if level = 0 then 2 ^ lv.fold else 2 * 2 ^ lv.fold
    if level = config.length - 1 then
      skipScalars (2 ^ mu + lv.fold)
      grindCheck Whir.queryGrindingBits
      let queries ← sampleQueries blockLength lv.queries
      merklePaths blockLength queries leafWords
      discard (replaySumcheck 3 false mu [])
      break
    skipScalars (2 + lv.fold)
    grindCheck Whir.oodGrindingBits
    skipSamples mu
    discard nextScalar
    grindCheck Whir.queryGrindingBits
    let queries ← sampleQueries blockLength lv.queries
    discard sample
    merklePaths blockLength queries leafWords

/-! ## The replay (`lib.rs`) -/

/-- `replay(bytecode_len, ..)`'s walk: the announced sizes and their checks, the root and its OOD sample, the bus, the
table sumcheck and the tables' columns, the public input's challenge, the Keccak reduction, the ring switch's map
challenges and the batching challenge, the opening, then `finish`. -/
def replay (bytecodeLen : ℕ) : ReplayM Summary := do
  let announced ← nextScalars (2 + nTables)
  require (announced.all fun value ↦ value.limb 1 == 0) .announcedHighLimb
  let logMemory := kToNat ((announced.headD 0).limb 0)
  let tableRows := ((announced.drop 1).take nTables).map fun value ↦ kToNat (value.limb 0)
  let logInverseRate := kToNat ((announced.getLastD 0).limb 0)
  require (1 ≤ logInverseRate && logInverseRate ≤ 4) .pcsInverseRate
  let sz ← sizes bytecodeLen logMemory tableRows
  require (Whir.minLogStack ≤ sz.stackLog && sz.stackLog ≤ Whir.maxLogStack) .committedSize
  skipScalars 2
  grindCheck Whir.oodGrindingBits
  skipSamples sz.stackLog
  let _ ← nextScalar
  let bytecodePoint ← replayBus sz
  grindCheck (grindingBits (nConstraints + nTrees - 1))
  let _ ← sample
  let _ ← replaySumcheck 4 false (sz.tableLogHeights.foldl max 0) []
  for width in tableWidths do
    skipScalars width
  let _ ← sample
  let keccakStart := (← get).offset
  replayKeccak sz.keccakLogSteps (sz.tableLogHeights.getD opKeccak 0)
  let keccakEnd := (← get).offset
  grindCheck Whir.batchGrindingBits
  skipSamples (2 * ringMapWidth)
  let _ ← sample
  replayWhir sz.stackLog logInverseRate
  finish
  pure ⟨sz.logMemory, tableRows, logInverseRate, bytecodePoint, (keccakStart, keccakEnd)⟩

/-- **`replay_unchecked(bytecode_len, fiat_shamir_iv, public_input, proof)`**: the summary of `proof`, read out
without checking it, under the IV `iv` and the public input `publicInput`, for a bytecode of `bytecodeLen` words;
the Rust's error where it cannot walk the proof. -/
def replayUnchecked (bytecodeLen : ℕ) (iv publicInput : Digest) (proof : Proof) : Except ReplayError Summary :=
  (replay bytecodeLen).run'
    ⟨⟨keccakF1600 (seedInput iv publicInput), [], none⟩, proof.stream, 0, proof.openings⟩

end LeanVM.FvEntry.Replay

end
