module

public import Common.RandomPermutation
public import Common.FieldLaws
public import Statement.Prover.Witness
public import LeanVM.Protocol.Extraction.Hinted

/-!
# The knowledge extractor's pieces

The pieces of the straight-line extractor the agreement-set extractor (`Extraction/AS/Lite.lean`,
`LeanVM.transcriptExtractor`, `Ram/End/Extractor.lean`) is built from and proved against. They read
the statement (the program, its bytecode and the public input), the proof and the Keccak-256
evaluations of the adversary's transcript, and nothing else; every definition is computable and
deterministic.

1. **The announced sizes and the stack's root** (`afterRoot`): read off the proof as the
   verifier's steps 1 and 2 read them (`crates/verifier/src/lib.rs`), with every hash and
   permutation answered by a constant (`runPure`): what they read does not depend on the sponge.
2. **A committed word** (`committedLeaves`, `leafAt`): the Merkle tree under a root inverted
   through the evaluations, top down: a node's children are the two digests its unique answered
   64-byte preimage holds, a leaf the words of its unique answered preimage; an unanswered node
   gives zero leaves.
3. **The subspace polynomials** (`subspacePoly`).
4. **Novel-basis coefficients from evaluations** (`novelInv`): the inverse additive NTT of
   Annex D (`doc/leanvm/body/d-novel-basis.tex`); `stackOf`, the stack of `2^μ` words of `64`
   lanes' low parts.
5. **The execution** (`candidateExecutionIn`): a stack's hinted values (`keccakFreeOf`: each
   announced `KECCAK` row's `pc`, `fp` and hinted value), and its memory image run with them
   (`freeAt`, the first row's value at a step's registers) from the initial state for at most as
   many steps as the announced tables have rows (`stepCap`; a halting run never repeats a state and
   each of its steps takes a row of its own, so a valid execution a stack represents halts within
   the cap, proved), kept if it halts with the public input at its boundary.
6. **The transcript's evaluations** (`keccakEvaluationsOfTranscript`, `lookupEvaluation`): the
   byte strings whose whole padded sponge path the transcript holds as a chain of forward queries.

**Not the statement.** The end statement takes the extractor as a cost-machine program within a
size bound and a budget (`LeanVM.extractorComputedBy`, `Statement/CostMachine.lean`). The address
indices and the public boundary (`powIndex`, `gLogIn`, `boundaryOK`,
`Statement/Prover/Witness.lean`) are the statement's, for the honest prover.

**Credits.** `K`'s field laws are read through CompPoly's `BF64` (`Common.FieldLaws`;
github.com/Verified-zkEVM/CompPoly at
`572f997390aa4fc131ef30b1186fa1dcf292ca10`, Apache-2.0, Nicolas Schleicher). The inverse
novel-basis transform is the inverse additive NTT of Lin, Chung and Han (FOCS 2014), as in
Diamond and Posen, *Polylogarithmic proofs for multilinears over binary towers* (2024),
Algorithm 2, in the point order of CompPoly's `AdditiveNTT` (Chung Thai Nguyen and Quang Dao); no
code of it is copied.
-/

@[expose] public section

namespace LeanVM.Extraction

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Parameters.Whir LeanVM.Protocol.KeccakHash
/-! ### 1. The announced sizes and the stack's root -/

/-- `verify_execution`'s steps 1 and 2 (`lib.rs`): read the announced sizes, then
the stack's root; the layout and the WHIR rate exponent. -/
def announceSizesAndRoot (bytecode : List K) : VerifierProgram (Layout × ℕ) := do
  let (layout, logInverseRate) ← readAnnouncedSizes bytecode
  commitStack layout.stackLog logInverseRate layout.stackLanes
  return (layout, logInverseRate)

/-- The verifier's state after its steps 1 and 2 on the proof `π`: the announced layout and rate
exponent, and the state, whose first root is the stack's; `none` if the steps reject. The layout
and the rate are the ones the proof announces (`announced`, which the statement's budget reads):
`LeanVM.Extraction.Fast.announced_of_afterRoot`. -/
def afterRoot (bytecode : List K) (π : Proof) : Option ((Layout × ℕ) × VerifierProgramState) :=
  runPure (announceSizesAndRoot bytecode) ⟨⟨default, [], none⟩, π, [], {}⟩

/-! ### 2. The committed word -/

/-- The little-endian 64-bit word of the first eight bytes (the inverse of `wordBytes`). -/
def bytesWord (b : Bytes) : UInt64 :=
  UInt64.ofNat ((b.take 8).foldr (fun x acc ↦ x.toNat + 256 * acc) 0)

/-- The first `L` little-endian 64-bit words of a byte string. -/
def bytesLanes : ℕ → Bytes → List UInt64
  | 0, _ => []
  | L + 1, b => bytesWord b :: bytesLanes L (b.drop 8)

/-- The digest of the first 32 bytes (the inverse of `digestBytes`). -/
def bytesDigest (b : Bytes) : Digest256 := Vector.ofFn fun i : Fin 4 ↦ (bytesLanes 4 b).getD i.val 0

/-- The `w` words of `K` of the first `8w` bytes (the inverse of `flatMap kBytes`). -/
def bytesWords (w : ℕ) (b : Bytes) : List K := (bytesLanes w b).map K.ofLane

/-- The two children of a node, from the 64 bytes it hashes. -/
def splitNode (b : Bytes) : Digest256 × Digest256 := (bytesDigest b, bytesDigest (b.drop 32))

/-- The answered pairs `(x, answers x)` of the keys, one call of `answers` per key. -/
def answerPairs (answers : Bytes → Option Digest256) (keys : List Bytes) :
    List (Bytes × Digest256) :=
  keys.filterMap fun x ↦ (answers x).map (x, ·)

/-- The byte string of length `len` answered by `d`, if exactly one is; `none` otherwise. -/
def preimage (pairs : List (Bytes × Digest256)) (d : Digest256) (len : ℕ) : Option Bytes :=
  let hit : Bytes × Digest256 → Bool := fun p ↦
    decide (p.2.toList = d.toList) && decide (p.1.length = len)
  match pairs.find? hit with
  | none => none
  | some p => if pairs.all (fun p' ↦ !hit p' || decide (p'.1 = p.1)) then some p.1 else none

/-- The leaf under a digest: the `w` words of its preimage of `8w` bytes, zeros if there is none. -/
def leafOf (pairs : List (Bytes × Digest256)) (w : ℕ) (d : Digest256) : List K :=
  match preimage pairs d (8 * w) with
  | some x => bytesWords w x
  | none => List.replicate w 0

/-- The `2^h` leaves under the digest `d` at height `h`, left to right: a node's children are the
halves of its 64-byte preimage; zero leaves under a node without one. -/
def subtreeLeaves (pairs : List (Bytes × Digest256)) (w : ℕ) : ℕ → Digest256 → Array (List K)
  | 0, d => #[leafOf pairs w d]
  | h + 1, d =>
    match preimage pairs d 64 with
    | some x => subtreeLeaves pairs w h (splitNode x).1 ++ subtreeLeaves pairs w h (splitNode x).2
    | none => Array.replicate (2 ^ (h + 1)) (List.replicate w 0)

/-- **The committed leaves**: the `2^height` leaves of `width` words under `root`, read off the
answers to the keys. -/
def committedLeaves (answers : Bytes → Option Digest256) (keys : List Bytes) (root : Digest256)
    (height width : ℕ) : Array (List K) :=
  subtreeLeaves (answerPairs answers keys) width height root

/-- Position `v` of the committed word: leaf `v mod 2^height` (`width` zeros if absent). -/
def leafAt (leaves : Array (List K)) (height width v : ℕ) : List K :=
  leaves.getD (v % 2 ^ height) (List.replicate width 0)

/-! ### 3. The subspace polynomials -/

/-- The subspace polynomial `W_i(a) = ∏_{v < 2^i} (a + x_v)`, `x_v = K.ofBits v`: it vanishes
exactly on `U_i = {x_v | v < 2^i}`. -/
def subspacePoly (i : ℕ) (a : K) : K := ∏ v ∈ Finset.range (2 ^ i), (a + K.ofBits v)

/-! ### 4. Novel-basis coefficients from evaluations

The inverse additive NTT in the novel basis `X_j(a) = ∏_{i < 64, bit i of j} Ŵ_i(a)`, `Ŵ_i` the
normalized subspace polynomial `W_i(a) / W_i(x_{2^i})`, on the points `x_v`. Stage `i` pairs the
positions `p` and `p + 2^i` (bit `i` of `p` clear) with the twiddle
`t = Ŵ_i(x_{⌊p/2^(i+1)⌋·2^(i+1)})` and maps `(lo, hi)` to `(lo + t·(lo + hi), lo + hi)`. -/

/-- Stage `i`'s twiddles over a buffer of `2^m`: entry `w` is `Ŵ_i(x_{w·2^(i+1)})`. -/
def novelTwiddles (m i : ℕ) : Array K :=
  let nrm := (subspacePoly i (K.ofBits (2 ^ i)))⁻¹
  Array.ofFn fun w : Fin (2 ^ (m - (i + 1))) ↦ subspacePoly i (K.ofBits (w.val * 2 ^ (i + 1))) * nrm

/-- The inverse butterfly stage `i` over a buffer of `2^m`. -/
def novelInvStage (m i : ℕ) (b : Array K) : Array K :=
  let tw := novelTwiddles m i
  Array.ofFn fun p : Fin (2 ^ m) ↦
    let t := tw.getD (p.val / 2 ^ (i + 1)) 0
    if p.val.testBit i then
      b.getD (p.val - 2 ^ i) 0 + b.getD p.val 0
    else
      b.getD p.val 0 + t * (b.getD p.val 0 + b.getD (p.val + 2 ^ i) 0)

/-- **The inverse transform** on `U_κ`: the evaluations `y_v`, `v < 2^κ`, through stages
`0, …, κ − 1`, give the novel-basis coefficients. -/
def novelInv (κ : ℕ) (y : Array K) : Array K :=
  (List.range κ).foldl (fun b i ↦ novelInvStage κ i b) y

end LeanVM.Extraction

namespace LeanVM.Extraction

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Parameters.Whir LeanVM.Protocol.KeccakHash
/-- The stack of `2^μ` words whose lane `u` is `cs[u]`: cell `i` is entry `i mod 2^κ` of lane
`⌊i / 2^κ⌋`, `κ = μ − 6` (of a decoded lane's `2^(κ+1)` coefficients, its low part). -/
def stackOf (μ : ℕ) (cs : List (Array K)) : Vector K (2 ^ μ) :=
  Vector.ofFn fun i ↦
    (cs.getD (i.val / 2 ^ (μ - initialFold)) #[]).getD (i.val % 2 ^ (μ - initialFold)) 0

/-! ### 5. The execution -/

/-- **The memory image of a stack**: `2^logMemory` words, word `i` the two limbs at cell `i` of
the memory columns `MEMORY_0`, `MEMORY_1` (`layout.rs`), each at its placement's offset on the
stack. -/
def memoryImage (layout : Layout) {μ : ℕ} (q : Vector K (2 ^ μ)) : MemoryImage layout.logMemory :=
  fun i ↦
    let limb (column : ℕ) : K := q.getD ((layout.placement column).index + i) 0
    E.ofLimbs (limb memory0) (limb memory1)

/-- The hinted value of the registers `r` in the list `rows`: the first entry's for `r`, zeros if
none (`Execution.keccakFreeAt` of an execution with these entries). -/
def freeAt (rows : List (Registers K × Vector UInt8 18)) (r : Registers K) : Vector UInt8 18 :=
  ((rows.find? (·.1 = r)).map (·.2)).getD (Vector.replicate 18 0)

/-- One step (`step`, computed) with the memory index `memIdx`, the bytecode index `codeIdx` and
the hinted values `free`: fetch the instruction at `pc`, then execute it (`executeWith`), reading
the memory through `memIdx`. -/
def stepIn (memIdx codeIdx : Std.HashMap UInt64 ℕ) (prog : LeanIsaProgram) {κ : ℕ}
    (L : MemoryImage κ) (free : Registers K → Vector UInt8 18) (r : Registers K) :
    Option (Registers K) :=
  (gLogIn codeIdx prog.logSize r.pc).map prog.instructions >>=
    executeWith (fun a ↦ (gLogIn memIdx κ a).map L) free r

/-- The halting search from `r`, reached after `n` steps, with at most `fuel` more steps: `some m`
when the run is in the final state after `m` steps in all; `none` if a step fails or the fuel runs
out first. -/
def haltLoop (memIdx codeIdx : Std.HashMap UInt64 ℕ) (prog : LeanIsaProgram) {κ : ℕ}
    (L : MemoryImage κ) (free : Registers K → Vector UInt8 18) : ℕ → ℕ → Registers K → Option ℕ
  | 0, n, r => if r = Registers.final prog then some n else none
  | fuel + 1, n, r =>
    if r = Registers.final prog then some n
    else
      match stepIn memIdx codeIdx prog L free r with
      | none => none
      | some r' => haltLoop memIdx codeIdx prog L free fuel (n + 1) r'

/-- The image, run with the hinted values `rows` (`freeAt`) from the initial state
`(pcInitial, fpInitial)` for the least number `n ≤ cap` of steps after which it is in the final
state `(pcFinal, fpFinal)`, if any. -/
def haltingRunIn (memIdx codeIdx : Std.HashMap UInt64 ℕ) (prog : LeanIsaProgram) {κ : ℕ}
    (image : MemoryImage κ) (cap : ℕ) (rows : List (Registers K × Vector UInt8 18)) :
    Option (Execution prog) :=
  (haltLoop memIdx codeIdx prog image (freeAt rows) cap 0 Registers.initial).map
    fun n ↦ ⟨κ, image, n, rows⟩

/-- **The step cap of a layout**: the rows its tables hold, `2^τ_j` for each opcode table's
log-height `τ_j`, the `2^logMemory` words of the memory and the `2^logBytecode` slots of the
bytecode. -/
def stepCap (layout : Layout) : ℕ :=
  (layout.tableLogHeights.map (2 ^ ·)).sum + 2 ^ layout.logMemory + 2 ^ layout.logBytecode

/-- The `KECCAK` table's announced row count: its push blocks' rows. -/
def keccakRowCount (layout : Layout) : ℕ :=
  ((layout.push.find? (·.owner = opKeccak)).map (·.rows)).getD 0

/-- Row `x` of the `KECCAK` table, its columns at the stack offsets `off c` of the global columns
`c`: its `pc` and `fp`, and its hinted value (`hintedValueOf` of its flag word and input lanes). -/
def keccakStackRow {μ : ℕ} (q : Vector K (2 ^ μ)) (off : ℕ → ℕ) (x : ℕ) :
    Registers K × Vector UInt8 18 :=
  let base := globalColumnBases.getD opKeccak 0
  let cell (c : ℕ) : K := q.getD (off c + x) 0
  (⟨cell base, cell (base + 1)⟩,
    hintedValueOf (cell (base + keccakFlagColumn)).lane fun l ↦ (cell (base + keccakIn + l)).lane)

/-- **The hinted values of a stack**: each announced `KECCAK` row's `pc`, `fp` and hinted value
(`keccakStackRow`), in order, read at their columns' placements (`q_keccak`'s slots). -/
def keccakFreeOf (layout : Layout) {μ : ℕ} (q : Vector K (2 ^ μ)) :
    List (Registers K × Vector UInt8 18) :=
  (List.range (keccakRowCount layout)).map (keccakStackRow q fun c ↦ (layout.placement c).index)

/-- **The execution of a stack**: the halting run of its memory image with its hinted values
within the layout's step cap, if it has the public boundary of `input`; `memIdx` and `codeIdx`
index the memory's and the bytecode's addresses. -/
def candidateExecutionIn (memIdx codeIdx : Std.HashMap UInt64 ℕ) (prog : LeanIsaProgram)
    (input : PublicInput) (layout : Layout) {μ : ℕ} (q : Vector K (2 ^ μ)) :
      Option (Execution prog) :=
  (haltingRunIn memIdx codeIdx prog (memoryImage layout q) (stepCap layout)
    (keccakFreeOf layout q)).filter (boundaryOK input)

end LeanVM.Extraction

namespace LeanVM

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open Common

/-! ## The transcript's extractor -/

/-- The bytes Keccak-256 absorbs for the message `m`: its whole blocks of `136` bytes, then the
padded last block (`padBlock`, as `keccak256With` absorbs them). -/
def keccakPadded (m : Bytes) : Bytes :=
  m.take (rate * (m.length / rate)) ++ padBlock (m.drop (rate * (m.length / rate)))

/-- The message whose padding is `bs`, if any: the prefix of `bs` short of `1` to `136` bytes
that pads to `bs` (there is at most one). -/
def keccakUnpadded (bs : Bytes) : Option Bytes :=
  ((List.range rate).map fun k ↦ bs.take (bs.length - 1 - k)).find? (keccakPadded · = bs)

/-- The extractor's bookkeeping of a transcript: the edges `(x, π x)` fixed so far, newest first,
and the states that a chain of forward queries reaches from the zero state, each with the bytes
its path absorbed, newest first. -/
structure TranscriptReplay where
  /-- The edges `(x, π x)` fixed so far, newest first. -/
  edges : PermutationEdges KeccakState
  /-- The states reached from the zero state, with the bytes their paths absorbed. -/
  spongePaths : List (KeccakState × Bytes)

/-- One query and its answer. A forward query `π x` that fixes a new edge extends the chain of a
state `s` with the capacity of `x` (lanes `17 … 24`), if there is one, by the block that takes
`s` to `x`: the bytes of their rates' XOR, lanes `0 … 16`. An inverse query extends no chain. -/
def TranscriptReplay.step (σ : TranscriptReplay) :
    PermutationQuery KeccakState × KeccakState → TranscriptReplay
  | (.forward x, y) =>
    match Common.forwardLookup σ.edges x with
    | some _ => σ
    | none =>
      match σ.spongePaths.find? (fun p ↦ p.1.toList.drop 17 = x.toList.drop 17) with
      | some (s, bs) =>
        ⟨(x, y) :: σ.edges, (y, bs ++ (List.range 17).flatMap fun i ↦
          wordBytes (Keccak.lane s i ^^^ Keccak.lane x i)) :: σ.spongePaths⟩
      | none => ⟨(x, y) :: σ.edges, σ.spongePaths⟩
  | (.inverse y, x) =>
    match Common.inverseLookup σ.edges y with
    | some _ => σ
    | none => ⟨(x, y) :: σ.edges, σ.spongePaths⟩

/-- **The Keccak-256 evaluations a transcript holds**: the byte strings whose whole padded sponge
path the transcript (oldest first) holds as a chain of forward queries from the zero state, each
query absorbing the next block into the answer of the one before and each the query that first
fixed its edge (an edge first fixed by an inverse query extends no path), with the first four lanes
of the path's last answer. -/
def keccakEvaluationsOfTranscript (T : List (PermutationQuery KeccakState × KeccakState)) :
    List (Bytes × Digest256) :=
  (T.foldl TranscriptReplay.step ⟨[], [(Vector.replicate 25 0, [])]⟩).spongePaths.filterMap fun p ↦
    (keccakUnpadded p.2).map fun m ↦ (m, #v[p.1[0], p.1[1], p.1[2], p.1[3]])

/-- The Keccak-256 evaluation of `x` among the paths `P`, if `P` holds one. -/
def lookupEvaluation (P : List (Bytes × Digest256)) (x : Bytes) : Option Digest256 :=
  (P.find? (·.1 = x)).map (·.2)

end LeanVM

end
