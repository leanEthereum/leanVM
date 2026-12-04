/-
  Zkvm.Cli.WireRead

  The wire decoding (`Zkvm.Statement.Wire`) compiled in linear time, for the drivers of `cli/`.
  No proof imports it.
-/

module

public import Zkvm.Wire.Encoding
public import Zkvm.Statement.Verifier.Lib

/-!
# The wire decoding, read in linear time

`readProof` reads a list of bytes: `readBytes` measures the whole rest of the input at every read,
`readWords` reads word `i` by walking `8 i` bytes from the head of what it took, and the stream's
scalars are paired by indexing the words, so the reading takes time quadratic in the proof's size.
`readProofLinear` is the same reading with each read walking only the bytes it takes
(`readBytesLinear`), the words read eight bytes at a time (`wordsGo`) and the scalars paired as they
come (`pairsGo`); it is proved equal to `readProof` (`readProofLinear_eq`), and `Proof.fromBytes`
compiles as `fromBytesLinear`, which reads with it, in every module that imports this one
(`@[csimp]`). Speed only: nothing here changes what the decoding means.
-/

@[expose] public section

namespace LeanVM.Protocol.Compile.Linear

open Common Common.Transcript

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol Common.KeccakHash Iop Common
  Common.Parameters

/-! ## The reads -/

/-- The first `n` bytes and the rest, the bytes taken gathered reversed in `acc`; `none` past the
end. -/
def splitGo : ℕ → Bytes → Bytes → Option (Bytes × Bytes)
  | 0, input, acc => some (acc.reverse, input)
  | _ + 1, [], _ => none
  | n + 1, b :: input, acc => splitGo n input (b :: acc)

theorem splitGo_eq : ∀ (n : ℕ) (input acc : Bytes), splitGo n input acc =
    if n ≤ input.length then some (acc.reverse ++ input.take n, input.drop n) else none
  | 0, input, acc => by simp [splitGo]
  | n + 1, [], acc => by simp [splitGo]
  | n + 1, b :: input, acc => by
    rw [splitGo, splitGo_eq n input (b :: acc)]
    simp

/-- `readBytes`, walking only the bytes it takes. -/
def readBytesLinear (length : ℕ) (input : Bytes) : Option (Bytes × Bytes) :=
  splitGo length input []

theorem readBytesLinear_eq : readBytesLinear = readBytes := by
  funext length input
  simp [readBytesLinear, splitGo_eq, readBytes]

theorem littleEndianLane_drop (bytes : Bytes) (i : ℕ) :
    littleEndianLane (bytes.drop 8) i = littleEndianLane bytes (i + 1) := by
  have h : ∀ k, 8 + (8 * i + k) = 8 * (i + 1) + k := fun k ↦ by omega
  simp only [littleEndianLane, List.getD_eq_getElem?_getD, List.getElem?_drop, h]

/-- `count` words of `K`, eight little-endian bytes each from the head of `bytes`, after the
words `acc` holds reversed. -/
def wordsGo : ℕ → Bytes → List K → List K
  | 0, _, acc => acc.reverse
  | count + 1, bytes, acc => wordsGo count (bytes.drop 8) (K.ofLane (littleEndianLane bytes 0) :: acc)

theorem wordsGo_eq : ∀ (count : ℕ) (bytes : Bytes) (acc : List K), wordsGo count bytes acc =
    acc.reverse ++ (List.range count).map fun i ↦ K.ofLane (littleEndianLane bytes i)
  | 0, bytes, acc => by simp [wordsGo]
  | count + 1, bytes, acc => by
    rw [wordsGo, wordsGo_eq count, List.range_succ_eq_map]
    simp [littleEndianLane_drop]

/-- `readWords`, the words read eight bytes at a time. -/
def readWordsLinear (count : ℕ) (input : Bytes) : Option (List K × Bytes) :=
  (readBytesLinear (8 * count) input).map fun (head, rest) ↦ (wordsGo count head [], rest)

theorem readWordsLinear_eq : readWordsLinear = readWords := by
  funext count input
  simp only [readWordsLinear, readWords, readBytesLinear_eq, wordsGo_eq, List.reverse_nil,
    List.nil_append]

/-- `count` scalars, each two words `c0, c1` from the head of `words`, after the scalars `acc`
holds reversed. -/
def pairsGo : ℕ → List K → List E → List E
  | 0, _, acc => acc.reverse
  | count + 1, words, acc => pairsGo count (words.drop 2) (E.ofLimbs (words.getD 0 0) (words.getD 1 0) :: acc)

theorem pairsGo_eq : ∀ (count : ℕ) (words : List K) (acc : List E), pairsGo count words acc =
    acc.reverse ++ (List.range count).map fun i ↦
      E.ofLimbs (words.getD (2 * i) 0) (words.getD (2 * i + 1) 0)
  | 0, words, acc => by simp [pairsGo]
  | count + 1, words, acc => by
    rw [pairsGo, pairsGo_eq count, List.range_succ_eq_map]
    have h0 : ∀ i, 2 + 2 * i = 2 * (i + 1) := fun i ↦ by omega
    have h1 : ∀ i, 2 + (2 * i + 1) = 2 * (i + 1) + 1 := fun i ↦ by omega
    simp [List.getD_eq_getElem?_getD, List.getElem?_drop, h0, h1]

/-! ## The reading, each read linear -/

/-- `readU32`. -/
def readU32Linear (input : Bytes) : Option (ℕ × Bytes) :=
  (readBytesLinear 4 input).map fun (head, rest) ↦ ((littleEndianLane head 0).toNat, rest)

theorem readU32Linear_eq : readU32Linear = readU32 := by
  funext input
  simp only [readU32Linear, readU32, readBytesLinear_eq]

/-- `readU32s`. -/
def readU32sLinear : (count : ℕ) → Bytes → Option (List ℕ × Bytes)
  | 0, input => some ([], input)
  | count + 1, input => do
    let (value, input) ← readU32Linear input
    let (values, input) ← readU32sLinear count input
    some (value :: values, input)

theorem readU32sLinear_eq : readU32sLinear = readU32s := by
  funext count
  induction count with
  | zero => funext input; simp [readU32sLinear, readU32s]
  | succ count ih => funext input; simp only [readU32sLinear, readU32s, readU32Linear_eq, ih]

/-- `readDigest`. -/
def readDigestLinear (input : Bytes) : Option (Digest256 × Bytes) :=
  (readBytesLinear 32 input).map fun (head, rest) ↦
    (#v[littleEndianLane head 0, littleEndianLane head 1, littleEndianLane head 2,
      littleEndianLane head 3], rest)

theorem readDigestLinear_eq : readDigestLinear = readDigest := by
  funext input
  simp only [readDigestLinear, readDigest, readBytesLinear_eq]

/-- `readDigests`. -/
def readDigestsLinear : (count : ℕ) → Bytes → Option (List Digest256 × Bytes)
  | 0, input => some ([], input)
  | count + 1, input => do
    let (digest, input) ← readDigestLinear input
    let (digests, input) ← readDigestsLinear count input
    some (digest :: digests, input)

theorem readDigestsLinear_eq : readDigestsLinear = readDigests := by
  funext count
  induction count with
  | zero => funext input; simp [readDigestsLinear, readDigests]
  | succ count ih => funext input; simp only [readDigestsLinear, readDigests, readDigestLinear_eq, ih]

/-- `readRows`. -/
def readRowsLinear (rowWords : ℕ) : (count : ℕ) → Bytes → Option (List (List K) × Bytes)
  | 0, input => some ([], input)
  | count + 1, input => do
    let (row, input) ← readWordsLinear rowWords input
    let (rows, input) ← readRowsLinear rowWords count input
    some (row :: rows, input)

theorem readRowsLinear_eq : readRowsLinear = readRows := by
  funext rowWords count
  induction count with
  | zero => funext input; simp [readRowsLinear, readRows]
  | succ count ih => funext input; simp only [readRowsLinear, readRows, readWordsLinear_eq, ih]

/-- `readCarriedSiblings`. -/
def readCarriedSiblingsLinear (positions : List ℕ) :
    (level remaining : ℕ) → Bytes → Option (List (List (ℕ × Digest256)) × Bytes)
  | _, 0, input => some ([], input)
  | level, remaining + 1, input => do
    let carried := carriedSiblings (levelNodes positions level)
    let (digests, input) ← readDigestsLinear carried.length input
    let (above, input) ← readCarriedSiblingsLinear positions (level + 1) remaining input
    some (carried.zip digests :: above, input)

theorem readCarriedSiblingsLinear_eq : readCarriedSiblingsLinear = readCarriedSiblings := by
  funext positions level remaining
  induction remaining generalizing level with
  | zero => funext input; simp [readCarriedSiblingsLinear, readCarriedSiblings]
  | succ remaining ih =>
    funext input
    simp only [readCarriedSiblingsLinear, readCarriedSiblings, readDigestsLinear_eq, ih]

/-- `readPhase`. -/
def readPhaseLinear (input : Bytes) : Option (PrunedPhase × Bytes) := do
  let (count, input) ← readU32Linear input
  guard (count ≤ wireMaxQueries)
  let (queries, input) ← readU32sLinear count input
  let (height, input) ← readU32Linear input
  let (leafWords, input) ← readU32Linear input
  let (rowWords, input) ← readU32Linear input
  let positions := distinctPositions queries
  guard (height ≤ wireMaxHeight ∧ leafWords ≤ wireMaxLeafWords ∧ rowWords ≤ leafWords ∧
    ∃ last ∈ positions.getLast?, last >>> height = 0)
  let (rows, input) ← readRowsLinear rowWords positions.length input
  let leaves := rows.map fun row ↦ paddedLeaf row leafWords
  guard ¬ (0 < rowWords ∧ ∀ leaf ∈ leaves, leaf.getD (leafWords - rowWords) 0 = 0)
  let (carried, input) ← readCarriedSiblingsLinear positions 0 height input
  some (⟨queries, height, leafWords, positions, leaves, carried⟩, input)

theorem readPhaseLinear_eq : readPhaseLinear = readPhase := by
  funext input
  simp only [readPhaseLinear, readPhase, readU32Linear_eq, readU32sLinear_eq, readRowsLinear_eq,
    readCarriedSiblingsLinear_eq]

/-- `readPhases`. -/
def readPhasesLinear : (count : ℕ) → Bytes → Option (List PrunedPhase × Bytes)
  | 0, input => some ([], input)
  | count + 1, input => do
    let (phase, input) ← readPhaseLinear input
    let (phases, input) ← readPhasesLinear count input
    some (phase :: phases, input)

theorem readPhasesLinear_eq : readPhasesLinear = readPhases := by
  funext count
  induction count with
  | zero => funext input; simp [readPhasesLinear, readPhases]
  | succ count ih => funext input; simp only [readPhasesLinear, readPhases, readPhaseLinear_eq, ih]

/-- `readProof`, each read linear and the scalars paired as they come. -/
def readProofLinear (bytes : Bytes) : Option (List E × List PrunedPhase) := do
  let (length, input) ← readU32Linear bytes
  let (words, input) ← readWordsLinear (2 * length) input
  let stream := pairsGo length words []
  let (phaseCount, input) ← readU32Linear input
  guard (phaseCount ≤ wireMaxPhases)
  let (phases, input) ← readPhasesLinear phaseCount input
  guard input.isEmpty
  some (stream, phases)

theorem readProofLinear_eq : readProofLinear = readProof := by
  funext bytes
  simp only [readProofLinear, readProof, readU32Linear_eq, readWordsLinear_eq, readPhasesLinear_eq,
    pairsGo_eq, List.reverse_nil, List.nil_append]

/-! ## The decoding -/

/-- `Proof.fromBytes`, reading with `readProofLinear`. -/
def fromBytesLinear {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState) (bytes : Bytes) :
    m (Option Proof) :=
  match readProofLinear bytes with
  | none => pure none
  | some (stream, phases) => do
    let openings ← phases.mapM (unprunePhase π)
    pure (some ⟨stream, openings⟩)

/-- `Proof.fromBytes` compiles as `fromBytesLinear`. -/
@[csimp] theorem fromBytes_eq_fromBytesLinear : @Proof.fromBytes = @fromBytesLinear := by
  funext m _ π bytes
  rw [Proof.fromBytes, fromBytesLinear, readProofLinear_eq]
  rcases readProof bytes with _ | ⟨stream, phases⟩ <;> rfl

end LeanVM.Protocol.Compile.Linear
