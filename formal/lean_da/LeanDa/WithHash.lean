module

public import Statement.LeanDa
public import EthLib.Cryptography.Proofs.Hash.Keccak.Lanes

open EthLib.Cryptography.Hash.Keccak (State Lanes4 lanes4BytesEquiv)

/-!
# LeanDA with a hash of its own

The statement's LeanDA (`Statement/LeanDa.lean`) hashes with Keccak-256 over the permutation it is
given (EthLib's `keccak256ToLanesWith`), to four-lane digests. Benedikt Wagner's framework and its
proofs reason with the hash a parameter of its own, `H`, answering `32` bytes, beside the sponge's
permutation `P`: these are LeanDA's algorithms in that form, each the statement's definition with
the hash a parameter and its digests as bytes (the commitment, the openings, the relation). The
membership challenge is the statement's own transcript (`seedInput`, `grindWith`), its IV the
hash of the label.

The framework is Benedikt Wagner's (https://github.com/b-wagn/fv-pq-da, Apache-2.0,
`lean_da/NOTICE`), moved to the random-permutation model.
-/

@[expose] public section

open Polynomial OracleComp OracleSpec ENNReal Common MeasureTheory

set_option linter.unusedSectionVars false

namespace LeanDa

open LeanVM.Parameters (K.toBytes E.toBytes)
open LeanVM.Protocol.Compile (seedInput)

/-! ## Digests as bytes

The statement's LeanDA hashes to leanVM's digests (`Lanes4`, four words); Benedikt Wagner's
framework and its random oracle answer `32` bytes (`Vector UInt8 32`). These are the statement's
byte-level pieces in that form, related to the statement's through EthLib's `Lanes4.bytes` and
its inverse (`lanes4BytesEquiv`). -/

/-- Keccak-256 over `π`, its digest as `32` bytes (EthLib's `keccak256With`): the hash of the
framework's form over a permutation. -/
def keccakDigestBytes {m : Type → Type} [Monad m] (π : State → m State)
    (bytes : List UInt8) : m (Vector UInt8 32) :=
  EthLib.Cryptography.Hash.Keccak.keccak256With π ⟨bytes.toArray⟩

/-- The 64 bytes of a pair of digests (`hash_pair`, `fill_levels`). -/
def pairBytes (a b : Vector UInt8 32) : List UInt8 := a.toList ++ b.toList

/-- The row count as the commitment hashes it, as bytes (`countDigest`, `mix_in_count`). -/
def countBytes (r : ℕ) : Vector UInt8 32 := (countDigest r).bytes

/-- The opening of a cell with its digests as bytes (the statement's `CellOpening`). -/
structure ByteOpening where
  /-- The siblings from the cell's leaf up to the commitment, `7 + logMaxRows` of them. -/
  path : List (Vector UInt8 32)
deriving Inhabited

/-- An opening's bytes. -/
def CellOpening.toBytes (opening : CellOpening) : ByteOpening :=
  ⟨opening.path.map Lanes4.bytes⟩

/-! ## The commitment with a hash of its own -/

/-- Keccak-256 over `π`, LeanDA's 32 bytes: the hash of the deployed algorithms over a
permutation. -/
abbrev hashOver (π : State → State) (bytes : List UInt8) : Vector UInt8 32 :=
  Id.run (keccakDigestBytes π bytes)

/-- Cell `j` of a codeword given as a list of symbols. -/
def listCell (row : List E) (j : ℕ) : List E := (row.drop (j * cellSymbols)).take cellSymbols

section Pure

variable (H : List UInt8 → Vector UInt8 32)

/-- The digest of a cell (`hash_cells`). -/
def cellDigestWithHash (x : Cell) : Vector UInt8 32 := H (cellBytes x)

/-- One level up a Merkle tree: node `i` hashes nodes `2i` and `2i + 1`. -/
def upWithHash (f : ℕ → Vector UInt8 32) (i : ℕ) : Vector UInt8 32 :=
  H (pairBytes (f (2 * i)) (f (2 * i + 1)))

/-- The root of the Merkle tree over the leaves `f 0 … f (2^d - 1)` (`merkle_nodes_from_leaves`). -/
def merkleRootWithHash : ℕ → (ℕ → Vector UInt8 32) → Vector UInt8 32
  | 0, f => f 0
  | d + 1, f => merkleRootWithHash d (upWithHash H f)

/-- The authentication path of leaf `idx`, siblings from the bottom. -/
def merklePathWithHash : ℕ → (ℕ → Vector UInt8 32) → ℕ → List (Vector UInt8 32)
  | 0, _, _ => []
  | d + 1, f, idx => f (sibling idx) :: merklePathWithHash d (upWithHash H f) (idx / 2)

/-- The leaves of padded row `i`'s tree: its `128` cell digests (`blob_merkle_nodes`). -/
def cellLeavesWithHash {r : ℕ} (c : Fin (r * 128) → Cell) (i j : ℕ) : Vector UInt8 32 :=
  cellDigestWithHash H (paddedCell c i j)

/-- The blob root of padded row `i`: the Merkle root of its cell digests (`blob_merkle_nodes`). -/
def blobRootWithHash {r : ℕ} (c : Fin (r * 128) → Cell) (i : ℕ) : Vector UInt8 32 :=
  merkleRootWithHash H 7 (cellLeavesWithHash H c i)

/-- **The commitment to a matrix** (`BlobMatrix::commitment`): the Merkle root of the padded rows'
blob roots, hashed with the row count. -/
def commitCellsWithHash {r : ℕ} (c : Fin (r * 128) → Cell) : Vector UInt8 32 :=
  H (pairBytes (merkleRootWithHash H logMaxRows (blobRootWithHash H c)) (countBytes r))

/-- The honest opening of a position: the cell's path in its blob's tree, then its blob root's in
the tree over the blob roots. -/
def openCellWithHash {r : ℕ} (c : Fin (r * 128) → Cell) (p : Fin (r * 128)) : ByteOpening :=
  ⟨merklePathWithHash H 7 (cellLeavesWithHash H c (positionRow p)) (positionCell p) ++
    merklePathWithHash H logMaxRows (blobRootWithHash H c) (positionRow p)⟩

/-- One level of a Merkle tree: the digests of neighbouring pairs (`merkle_nodes_from_leaves`). -/
def treeLevelWithHash (nodes : List (Vector UInt8 32)) : List (Vector UInt8 32) :=
  (List.range (nodes.length / 2)).map (upWithHash H fun i ↦ nodes.getD i default)

/-- The root of the Merkle tree over a power-of-two number of digests (`merkle_nodes_from_leaves`; on
other lengths, which `commitCodewords` never passes, the crate panics). -/
def treeRootWithHash (nodes : List (Vector UInt8 32)) : Vector UInt8 32 :=
  if nodes.length ≤ 1 then nodes.headD default else treeRootWithHash (treeLevelWithHash H nodes)
termination_by nodes.length
decreasing_by simp only [treeLevelWithHash, List.length_map, List.length_range]; omega

/-- The digest of cell `j` of a codeword (`hash_cells`). -/
def listCellDigestWithHash (row : List E) (j : ℕ) : Vector UInt8 32 :=
  H ((listCell row j).flatMap E.toBytes)

/-- The blob root of a codeword: the Merkle root of its `128` cell digests, built level by level
(`blob_merkle_nodes`, `fill_levels`). -/
def listBlobRootWithHash (row : List E) : Vector UInt8 32 :=
  treeRootWithHash H ((List.range cellsPerRow).map (listCellDigestWithHash H row))

/-- The digest of the zero cell (`root_of_padding_blob`'s leaves). -/
def paddingCellWithHash : Vector UInt8 32 := H ((List.replicate cellSymbols 0).flatMap E.toBytes)

/-- The blob root of the zero codeword, which pads the tree over the blob roots
(`root_of_padding_blob`, `commit.rs`). -/
def paddingBlobRootWithHash : Vector UInt8 32 :=
  treeRootWithHash H (List.replicate cellsPerRow (paddingCellWithHash H))

/-- **The commitment to a matrix of codewords, as the crate computes it** (`BlobMatrix::commitment`):
the rows padded to `maxRows` with zero codewords, the tree over their blob roots, hashed with the
row count. -/
def commitCodewordsWithHash (rows : List (List E)) : Vector UInt8 32 :=
  H (pairBytes (treeRootWithHash H (rows.map (listBlobRootWithHash H) ++
    List.replicate (maxRows - rows.length) (paddingBlobRootWithHash H))) (countBytes rows.length))

end Pure

/-- **The commitment to a matrix of codewords, as the crate computes it** (`BlobMatrix::commitment`,
`commit.rs`), over a permutation `π`: on codewords of `2^14` symbols it is the statement's
`commitCells π (cellsOfRows rows)` as bytes (`commitCodewords_eq_commitCells`, `LeanDa.Commitment`,
and `commitCells_eq_withHash`). The
blob roots in the crate's order, each tree built level by level, as compiled code computes it
fast. -/
def commitCodewords (π : State → State) (rows : List (List E)) : Vector UInt8 32 :=
  commitCodewordsWithHash (hashOver π) rows

section Monadic

variable {m : Type → Type} [Monad m] (H : List UInt8 → m (Vector UInt8 32))
  (P : State → m State)

/-- **The challenge `z` of a root** (`membership_challenge`, `verifier/src/da.rs`): the
transcript's sponge seeded with the hash of the label as its IV and the root as its public input
(`seedInput`), then the statement's nonce search (`grindWith`). -/
def membershipChallengeMWithHash (root : Vector UInt8 32) : m (Option E) := do
  let iv ← H membershipLabel
  let state ← P (seedInput (lanes4BytesEquiv.symm iv) (lanes4BytesEquiv.symm root))
  grindWith P ⟨state, [], none⟩ 0 nonceCount

/-- Climb from `node` at index `idx` along the siblings `path`. -/
def walkMWithHash : ℕ → Vector UInt8 32 → List (Vector UInt8 32) → m (Vector UInt8 32)
  | _, node, [] => pure node
  | idx, node, s :: rest => do
    let d ← H (if idx % 2 = 0 then pairBytes node s else pairBytes s node)
    walkMWithHash (idx / 2) d rest

/-- **Verification of a cell opening**: a path of `7 + logMaxRows` siblings, then the row count's
word, that climbs from the cell's digest, at index `128 i + j` (the position), to the commitment. -/
def verifyCellMWithHash (r : ℕ) (com : Vector UInt8 32) (p : Fin (r * 128)) (x : Cell)
    (τ : ByteOpening) : m Bool := do
  let d ← H (cellBytes x)
  let root ← walkMWithHash H (p : ℕ) d (τ.path ++ [countBytes r])
  pure (decide (τ.path.length = 7 + logMaxRows) && decide (root = com))

/-- One level up a Merkle tree over an oracle (`up`). -/
def upMWithHash (f : ℕ → m (Vector UInt8 32)) (i : ℕ) : m (Vector UInt8 32) := do
  let a ← f (2 * i)
  let b ← f (2 * i + 1)
  H (pairBytes a b)

/-- The root of a Merkle tree over an oracle (`merkleRoot`). -/
def merkleRootMWithHash : ℕ → (ℕ → m (Vector UInt8 32)) → m (Vector UInt8 32)
  | 0, f => f 0
  | d + 1, f => merkleRootMWithHash d (upMWithHash H f)

/-- The leaves of padded row `i`'s tree over an oracle (`cellLeavesWithHash`). -/
def cellLeavesMWithHash {r : ℕ} (c : Fin (r * 128) → Cell) (i j : ℕ) : m (Vector UInt8 32) :=
  H (cellBytes (paddedCell c i j))

/-- The blob root of padded row `i` over an oracle (`blobRootWithHash`). -/
def blobRootMWithHash {r : ℕ} (c : Fin (r * 128) → Cell) (i : ℕ) : m (Vector UInt8 32) :=
  merkleRootMWithHash H 7 (cellLeavesMWithHash H c i)

/-- **The commitment to a matrix over an oracle** (`commitCells`): the tree over the blob roots,
hashed with the row count. -/
def commitCellsMWithHash {r : ℕ} (c : Fin (r * 128) → Cell) : m (Vector UInt8 32) := do
  let t ← merkleRootMWithHash H logMaxRows (blobRootMWithHash H c)
  H (pairBytes t (countBytes r))

end Monadic

/-- **LeanDA's relation**, with a hash `H` and the sponge's permutation `P` in any
monad: the cells commit to the root and pass the membership test on the root's challenge, drawn
by the deployed duplex (`membershipChallengeWith`). In the games `H` is the hash oracle and `P`
the permutation. -/
noncomputable def relationMWithHash {m : Type → Type} [Monad m] (H : List UInt8 → m (Vector UInt8 32))
    (P : State → m State) {r : ℕ} (root : Vector UInt8 32) (c : Fin (r * 128) → Cell) :
      m Bool := do
  let z ← membershipChallengeMWithHash H P root
  let d ← commitCellsMWithHash H c
  pure (decide (d = root) && membershipCheckOpt z c)

/-! ## The statement's definitions in this form

Each statement definition, its digests read as bytes (EthLib's `Lanes4.bytes`, injective), is the
hash-parameter one with the hash Keccak-256 over the permutation (`hashOver π`,
`keccakDigestBytes P`): by unfolding, and by induction for the recursive ones. -/

open EthLib.Cryptography.Hash.Keccak (keccak256ToLanesWith)
open LeanVM.Protocol.Compile (climb)

theorem pairBytes_bytes (a b : Lanes4) :
    (⟨(pairBytes a.bytes b.bytes).toArray⟩ : ByteArray) = ⟨(a.bytes ++ b.bytes).toArray⟩ := by
  rw [pairBytes, Vector.toArray_append, ← Array.toList_append]
  simp [Vector.toList]

/-- One level up, over a pure permutation, is one level up with its digests as bytes. -/
theorem upWithHash_bytes (π : State → State) (f : ℕ → Lanes4) (i : ℕ) :
    upWithHash (hashOver π) (fun i ↦ (f i).bytes) i =
      (Id.run (keccak256ToLanesWith (fun x ↦ pure (π x))
        ⟨((f (2 * i)).bytes ++ (f (2 * i + 1)).bytes).toArray⟩)).bytes := by
  simp only [upWithHash, hashOver, keccakDigestBytes, pairBytes_bytes,
    ← EthLib.Cryptography.Hash.Keccak.map_bytes_keccak256ToLanesWith, Id.run_map]
  rfl

section Pure

variable (π : State → State)

theorem merkleRootWith_id : ∀ (d : ℕ) (f : ℕ → Lanes4),
    (Id.run (merkleRootWith (fun x ↦ pure (π x)) d fun i ↦ pure (f i))).bytes =
      merkleRootWithHash (hashOver π) d fun i ↦ (f i).bytes
  | 0, _ => rfl
  | d + 1, f => by
    refine (merkleRootWith_id d fun i ↦ Id.run (keccak256ToLanesWith (fun x ↦ pure (π x))
      ⟨((f (2 * i)).bytes ++ (f (2 * i + 1)).bytes).toArray⟩)).trans ?_
    simp only [merkleRootWithHash]
    exact congrArg (merkleRootWithHash (hashOver π) d) (funext fun i ↦ (upWithHash_bytes π f i).symm)

theorem merklePathWith_id : ∀ (d : ℕ) (f : ℕ → Lanes4) (index : ℕ),
    (Id.run (merklePathWith (fun x ↦ pure (π x)) d (fun i ↦ pure (f i)) index)).map Lanes4.bytes =
      merklePathWithHash (hashOver π) d (fun i ↦ (f i).bytes) index
  | 0, _, _ => rfl
  | d + 1, f, index => by
    have h := merklePathWith_id d (fun i ↦ Id.run (keccak256ToLanesWith (fun x ↦ pure (π x))
      ⟨((f (2 * i)).bytes ++ (f (2 * i + 1)).bytes).toArray⟩)) (index / 2)
    show (f (sibling index)).bytes :: (Id.run (merklePathWith (fun x ↦ pure (π x)) d (fun i ↦
      pure (Id.run (keccak256ToLanesWith (fun x ↦ pure (π x))
        ⟨((f (2 * i)).bytes ++ (f (2 * i + 1)).bytes).toArray⟩))) (index / 2))).map
          Lanes4.bytes = _
    rw [h]
    simp only [merklePathWithHash, List.cons.injEq, true_and]
    exact congrArg (merklePathWithHash (hashOver π) d · (index / 2))
      (funext fun i ↦ (upWithHash_bytes π f i).symm)

theorem blobRoot_id {r : ℕ} (c : Fin (r * 128) → Cell) (i : ℕ) :
    (Id.run (blobRootWith (fun x ↦ pure (π x)) c i)).bytes = blobRootWithHash (hashOver π) c i :=
  merkleRootWith_id π 7 _

theorem commitCells_eq_withHash {r : ℕ} (c : Fin (r * 128) → Cell) :
    (commitCells π c).bytes = commitCellsWithHash (hashOver π) c := by
  have h := merkleRootWith_id π logMaxRows fun i ↦ Id.run (blobRootWith (fun x ↦ pure (π x)) c i)
  rw [funext (blobRoot_id π c)] at h
  simp only [commitCellsWithHash, ← h, countBytes, hashOver, keccakDigestBytes, pairBytes_bytes]
  rfl

theorem openCell_eq_withHash {r : ℕ} (c : Fin (r * 128) → Cell) (p : Fin (r * 128)) :
    (openCell π c p).toBytes = openCellWithHash (hashOver π) c p := by
  have h1 := merklePathWith_id π 7 (fun j ↦ Id.run (keccak256ToLanesWith (fun x ↦ pure (π x))
    ⟨(cellBytes (paddedCell c (positionRow p) j)).toArray⟩)) (positionCell p)
  have h2 := merklePathWith_id π logMaxRows
    (fun i ↦ Id.run (blobRootWith (fun x ↦ pure (π x)) c i)) (positionRow p)
  rw [funext (blobRoot_id π c)] at h2
  show (⟨(Id.run (merklePathWith (fun x ↦ pure (π x)) 7 (fun j ↦ pure
      (Id.run (keccak256ToLanesWith (fun x ↦ pure (π x))
        ⟨(cellBytes (paddedCell c (positionRow p) j)).toArray⟩))) (positionCell p)) ++
    Id.run (merklePathWith (fun x ↦ pure (π x)) logMaxRows
      (fun i ↦ pure (Id.run (blobRootWith (fun x ↦ pure (π x)) c i)))
      (positionRow p))).map Lanes4.bytes⟩ : ByteOpening) = _
  rw [List.map_append, h1, h2]
  rfl

end Pure

section Monadic

variable {m : Type → Type} [Monad m] [LawfulMonad m] (P : State → m State)

/-- **The statement's challenge is this form's**, its IV the label's hash as bytes. -/
theorem membershipChallengeM_eq_withHash (root : Lanes4) :
    membershipChallengeWith P root =
      membershipChallengeMWithHash (keccakDigestBytes P) P root.bytes := by
  simp only [membershipChallengeWith, membershipChallengeMWithHash, keccakDigestBytes,
    ← EthLib.Cryptography.Hash.Keccak.map_bytes_keccak256ToLanesWith, bind_map_left]
  refine bind_congr fun iv ↦ ?_
  simp only [show ∀ d : Lanes4, lanes4BytesEquiv.symm d.bytes = d from
    fun d ↦ lanes4BytesEquiv.symm_apply_apply d]

theorem walkM_eq_withHash : ∀ (idx : ℕ) (node : Lanes4) (path : List Lanes4),
    Lanes4.bytes <$> climb P node idx path =
      walkMWithHash (keccakDigestBytes P) idx node.bytes (path.map Lanes4.bytes)
  | _, _, [] => by simp [climb, walkMWithHash]
  | idx, node, s :: rest => by
    have ih := fun parent ↦ walkM_eq_withHash (idx / 2) parent rest
    by_cases h : idx % 2 = 0 <;>
      simp [climb, walkMWithHash, h, keccakDigestBytes, pairBytes_bytes, ih,
        ← EthLib.Cryptography.Hash.Keccak.map_bytes_keccak256ToLanesWith]

theorem verifyCellM_eq_withHash (r : ℕ) (com : Lanes4) (p : Fin (r * 128))
    (x : Cell) (τ : CellOpening) :
    verifyCellWith P r com p x τ =
      verifyCellMWithHash (keccakDigestBytes P) r com.bytes p x τ.toBytes := by
  have hpath : τ.toBytes.path ++ [countBytes r] =
      (τ.path ++ [countDigest r]).map Lanes4.bytes := by
    simp [CellOpening.toBytes, countBytes]
  simp only [verifyCellWith, verifyCellMWithHash, keccakDigestBytes,
    ← EthLib.Cryptography.Hash.Keccak.map_bytes_keccak256ToLanesWith, bind_map_left, hpath,
    ← walkM_eq_withHash]
  refine bind_congr fun d ↦ ?_
  simp [CellOpening.toBytes, EthLib.Cryptography.Hash.Keccak.Lanes4.bytes_injective.eq_iff]

theorem merkleRootM_eq_withHash : ∀ (d : ℕ) (f : ℕ → m Lanes4),
    Lanes4.bytes <$> merkleRootWith P d f =
      merkleRootMWithHash (keccakDigestBytes P) d fun i ↦ Lanes4.bytes <$> f i
  | 0, _ => rfl
  | d + 1, f => by
    rw [merkleRootWith, merkleRootMWithHash, merkleRootM_eq_withHash d]
    congr 1
    funext i
    simp [merkleLevelUpWith, upMWithHash, keccakDigestBytes, pairBytes_bytes,
      ← EthLib.Cryptography.Hash.Keccak.map_bytes_keccak256ToLanesWith]

theorem blobRootM_eq_withHash {r : ℕ} (c : Fin (r * 128) → Cell) (i : ℕ) :
    Lanes4.bytes <$> blobRootWith P c i = blobRootMWithHash (keccakDigestBytes P) c i := by
  rw [blobRootWith, blobRootMWithHash, merkleRootM_eq_withHash]
  rfl

theorem commitCellsM_eq_withHash {r : ℕ} (c : Fin (r * 128) → Cell) :
    Lanes4.bytes <$> commitCellsWith P c = commitCellsMWithHash (keccakDigestBytes P) c := by
  rw [commitCellsMWithHash, ← funext (blobRootM_eq_withHash P c), ← merkleRootM_eq_withHash,
    commitCellsWith, map_bind, bind_map_left]
  simp [keccakDigestBytes, countBytes, pairBytes_bytes,
    ← EthLib.Cryptography.Hash.Keccak.map_bytes_keccak256ToLanesWith]

theorem relationM_eq_withHash {r : ℕ} (root : Lanes4) (c : Fin (r * 128) → Cell) :
    relationWith P root c = relationMWithHash (keccakDigestBytes P) P root.bytes c := by
  simp only [relationWith, relationMWithHash, membershipChallengeM_eq_withHash,
    ← commitCellsM_eq_withHash, bind_map_left,
    EthLib.Cryptography.Hash.Keccak.Lanes4.bytes_injective.eq_iff]

end Monadic

end LeanDa

end
