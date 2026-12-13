module

public import LeanDa.WithHash
public import Common.Lanes
public import Common.WithHash

/-!
# The statement's LeanDA is the hash-parameter form, the hash over the permutation

The statement's LeanDA hashes with Keccak-256 over the permutation it is given (`keccak256With`)
to leanVM's digests; Benedikt Wagner's framework and its proofs take the hash as a parameter of its
own (`LeanDa.WithHash`), answering `32` bytes. Each statement definition, its digests read as
bytes (`Digest256.toBytes`, injective), is the hash-parameter one with the hash Keccak-256 over the
permutation (`hashOver π`, `keccakDigestBytes P`), by unfolding, and by induction for the
recursive ones (`merkleRootWith_id`, `walkM_eq_withHash`, `merkleRootM_eq_withHash`); the
statement's membership challenge, drawn with the leanVM verifier's sponge, is the proofs' duplex's
(`membershipChallengeM_eq_withHash`).

This module is part of the instantiation of Benedikt Wagner's framework for erasure code
commitments (`PqDas`, ported from https://github.com/b-wagn/fv-pq-da) with LeanDA.
-/

@[expose] public section

open OracleComp OracleSpec ENNReal Common

namespace LeanDa

open LeanVM.Semantics (KeccakState)

/-! ## Digests and their bytes

The statement's digests are four words (`Digest256`), the framework's `32` bytes: `Digest256.toBytes`,
injective (`digestOfBytes_toBytes`), carries every statement definition to the framework's. -/

open LeanVM.Protocol (Digest256)
open LeanVM.Protocol.KeccakHash (digestBytes keccak256With)
open LeanVM.Protocol.Compile (climb)

theorem toBytes_toList (d : Digest256) : d.toBytes.toList = digestBytes d := by
  simp [LeanVM.Protocol.Digest256.toBytes, Vector.toList]

theorem pairBytes_toBytes (a b : Digest256) :
    pairBytes a.toBytes b.toBytes = digestBytes a ++ digestBytes b := by
  simp [pairBytes, toBytes_toList]

theorem digestOfBytes_toBytes (d : Digest256) : digestOfBytes d.toBytes = d := by
  apply Vector.ext
  intro i hi
  have hd : d.toBytes.toList = LeanVM.RpmVcv.lanesBytes d.toList := by
    simp [LeanVM.Protocol.Digest256.toBytes, digestBytes, LeanVM.RpmVcv.lanesBytes, Vector.toList]
  simp only [digestOfBytes, Vector.getElem_ofFn]
  rw [hd, LeanVM.RpmVcv.leLane_lanesBytes _ _ (by simpa using hi), Vector.getElem_toList]

theorem toBytes_injective : Function.Injective LeanVM.Protocol.Digest256.toBytes := fun a b h ↦ by
  rw [← digestOfBytes_toBytes a, h, digestOfBytes_toBytes]

/-! ## The commitment over a pure permutation -/

section Pure

variable (π : KeccakState → KeccakState)

/-- `π` as a permutation in `Id`. -/
abbrev pureIn (x : KeccakState) : Id KeccakState := pure (π x)

theorem hashOver_eq (bytes : List UInt8) :
    hashOver π bytes = (Id.run (keccak256With (pureIn π) bytes)).toBytes := rfl

theorem merkleRootWith_id : ∀ (d : ℕ) (f : ℕ → Digest256),
    (Id.run (merkleRootWith (pureIn π) d fun i ↦ pure (f i))).toBytes =
      merkleRootWithHash (hashOver π) d fun i ↦ (f i).toBytes
  | 0, _ => rfl
  | d + 1, f => by
    have h := merkleRootWith_id d fun i ↦
      Id.run (keccak256With (pureIn π) (digestBytes (f (2 * i)) ++ digestBytes (f (2 * i + 1))))
    refine h.trans ?_
    simp only [merkleRootWithHash]
    congr 1

theorem merklePathWith_id : ∀ (d : ℕ) (f : ℕ → Digest256) (index : ℕ),
    (Id.run (merklePathWith (pureIn π) d (fun i ↦ pure (f i)) index)).map Digest256.toBytes =
      merklePathWithHash (hashOver π) d (fun i ↦ (f i).toBytes) index
  | 0, _, _ => rfl
  | d + 1, f, index => by
    have h := merklePathWith_id d (fun i ↦
      Id.run (keccak256With (pureIn π) (digestBytes (f (2 * i)) ++ digestBytes (f (2 * i + 1)))))
      (index / 2)
    show (f (sibling index)).toBytes :: (Id.run (merklePathWith (pureIn π) d (fun i ↦
      pure (Id.run (keccak256With (pureIn π) (digestBytes (f (2 * i)) ++
        digestBytes (f (2 * i + 1)))))) (index / 2))).map Digest256.toBytes = _
    rw [h]
    simp only [merklePathWithHash, List.cons.injEq, true_and]
    congr 1

theorem blobRoot_id {r : ℕ} (c : Fin (r * 128) → Cell) (i : ℕ) :
    (Id.run (blobRootWith (pureIn π) c i)).toBytes = blobRootWithHash (hashOver π) c i :=
  merkleRootWith_id π 7 _

theorem commitCells_eq_withHash {r : ℕ} (c : Fin (r * 128) → Cell) :
    (commitCells π c).toBytes = commitCellsWithHash (hashOver π) c := by
  have h := merkleRootWith_id π logMaxRows fun i ↦ Id.run (blobRootWith (pureIn π) c i)
  rw [funext (blobRoot_id π c)] at h
  simp only [commitCellsWithHash, ← h, countBytes, pairBytes_toBytes, hashOver_eq]
  rfl

theorem openCell_eq_withHash {r : ℕ} (c : Fin (r * 128) → Cell) (p : Fin (r * 128)) :
    (openCell π c p).toBytes = openCellWithHash (hashOver π) c p := by
  have h1 := merklePathWith_id π 7 (fun j ↦
    Id.run (keccak256With (pureIn π) (cellBytes (paddedCell c (positionRow p) j)))) (positionCell p)
  have h2 := merklePathWith_id π logMaxRows (fun i ↦ Id.run (blobRootWith (pureIn π) c i))
    (positionRow p)
  rw [funext (blobRoot_id π c)] at h2
  show (⟨(Id.run (merklePathWith (pureIn π) 7 (fun j ↦ pure (Id.run (keccak256With (pureIn π)
      (cellBytes (paddedCell c (positionRow p) j))))) (positionCell p)) ++
    Id.run (merklePathWith (pureIn π) logMaxRows (fun i ↦ pure (Id.run (blobRootWith (pureIn π) c i)))
      (positionRow p))).map Digest256.toBytes⟩ : ByteOpening) = _
  rw [List.map_append, h1, h2]
  rfl

end Pure

/-! ## The challenge's sponge -/

open LeanVM.Protocol.Compile (challengeOf seedInput)

theorem challengeOf_eq (state : KeccakState) : challengeOf state = chalOfState state := by
  simp [challengeOf, chalOfState, LeanVM.Semantics.Keccak.lane]

/-- A squeeze with nothing absorbed permutes `squeezeInput`. -/
theorem duplexInput_squeeze (y : KeccakState) :
    LeanVM.Protocol.Compile.duplexInput ⟨y, [], none⟩ = squeezeInput y := by
  apply Vector.ext
  intro i hi
  by_cases h : i < 16 <;>
    simp [LeanVM.Protocol.Compile.duplexInput, squeezeInput, rateLanes,
      LeanVM.Protocol.Compile.pendingLanes, LeanVM.Semantics.Keccak.lane, h]

section Monadic

variable {m : Type → Type} [Monad m] (P : KeccakState → m KeccakState)

/-- The IV's words are the words of its bytes, the root's those of `digestOfBytes`. -/
theorem freshSpongeInput_toBytes (iv : LeanVM.Protocol.Digest256) (root : DigestBytes) :
    freshSpongeInput iv.toBytes root = seedInput iv (digestOfBytes root) := by
  apply Vector.ext
  intro i hi
  have hiv : iv.toBytes.toList = LeanVM.RpmVcv.lanesBytes iv.toList := by
    simp [LeanVM.Protocol.Digest256.toBytes, LeanVM.Protocol.KeccakHash.digestBytes,
      LeanVM.RpmVcv.lanesBytes, Vector.toList]
  simp only [freshSpongeInput, seedInput, Vector.getElem_ofFn, digestWord, digestOfBytes]
  split_ifs with h1 h2 <;> try rfl
  rw [hiv, LeanVM.RpmVcv.leLane_lanesBytes _ _ (by simpa using h1), Vector.getElem_toList]

/-- **The statement's challenge is the proofs' duplex's.** -/
theorem membershipChallengeM_eq_withHash [LawfulMonad m] (root : Digest256) :
    membershipChallengeWith P root =
      membershipChallengeMWithHash (keccakDigestBytes P) P root.toBytes := by
  simp only [membershipChallengeWith, membershipChallengeMWithHash, keccakDigestBytes,
    LeanVM.Protocol.Compile.squeeze, LeanVM.Protocol.Compile.duplex, map_eq_bind_pure_comp,
    bind_assoc, pure_bind, Function.comp_apply, duplexInput_squeeze, challengeOf_eq]
  refine bind_congr fun iv ↦ ?_
  rw [freshSpongeInput_toBytes, digestOfBytes_toBytes]

theorem walkM_eq_withHash [LawfulMonad m] : ∀ (idx : ℕ) (node : Digest256) (path : List Digest256),
    Digest256.toBytes <$> climb P node idx path =
      walkMWithHash (keccakDigestBytes P) idx node.toBytes (path.map Digest256.toBytes)
  | _, _, [] => by simp [climb, walkMWithHash]
  | idx, node, s :: rest => by
    have ih := fun parent ↦ walkM_eq_withHash (idx / 2) parent rest
    by_cases h : idx % 2 = 0 <;>
      simp [climb, walkMWithHash, h, keccakDigestBytes, pairBytes_toBytes, ih]

theorem verifyCellM_eq_withHash [LawfulMonad m] (r : ℕ) (com : Digest256) (p : Fin (r * 128))
    (x : Cell) (τ : CellOpening) :
    verifyCellWith P r com p x τ =
      verifyCellMWithHash (keccakDigestBytes P) r com.toBytes p x τ.toBytes := by
  have hpath : τ.toBytes.path ++ [countBytes r] = (τ.path ++ [countDigest r]).map Digest256.toBytes := by
    simp [CellOpening.toBytes, countBytes]
  simp only [verifyCellWith, verifyCellMWithHash, keccakDigestBytes, bind_map_left, hpath,
    ← walkM_eq_withHash]
  refine bind_congr fun d ↦ ?_
  simp [CellOpening.toBytes, toBytes_injective.eq_iff]

theorem merkleRootM_eq_withHash [LawfulMonad m] : ∀ (d : ℕ) (f : ℕ → m Digest256),
    Digest256.toBytes <$> merkleRootWith P d f =
      merkleRootMWithHash (keccakDigestBytes P) d fun i ↦ Digest256.toBytes <$> f i
  | 0, _ => rfl
  | d + 1, f => by
    rw [merkleRootWith, merkleRootMWithHash, merkleRootM_eq_withHash d]
    congr 1
    funext i
    simp [merkleLevelUpWith, upMWithHash, keccakDigestBytes, pairBytes_toBytes]

theorem blobRootM_eq_withHash [LawfulMonad m] {r : ℕ} (c : Fin (r * 128) → Cell) (i : ℕ) :
    Digest256.toBytes <$> blobRootWith P c i = blobRootMWithHash (keccakDigestBytes P) c i := by
  rw [blobRootWith, blobRootMWithHash, merkleRootM_eq_withHash]
  rfl

theorem commitCellsM_eq_withHash [LawfulMonad m] {r : ℕ} (c : Fin (r * 128) → Cell) :
    Digest256.toBytes <$> commitCellsWith P c = commitCellsMWithHash (keccakDigestBytes P) c := by
  rw [commitCellsMWithHash, ← funext (blobRootM_eq_withHash P c), ← merkleRootM_eq_withHash,
    commitCellsWith, map_bind, bind_map_left]
  simp [keccakDigestBytes, countBytes, pairBytes_toBytes]

theorem relationM_eq_withHash [LawfulMonad m] {r : ℕ} (root : Digest256) (c : Fin (r * 128) → Cell) :
    relationWith P root c = relationMWithHash (keccakDigestBytes P) P root.toBytes c := by
  simp only [relationWith, relationMWithHash, membershipChallengeM_eq_withHash,
    ← commitCellsM_eq_withHash, bind_map_left, toBytes_injective.eq_iff]

end Monadic

/-! ## The model's hash -/

/-- Keccak-256 over the model's `π` is `keccak256OverPermutation`. -/
theorem keccakDigestBytes_queryPermutation :
    keccakDigestBytes queryPermutation = keccak256OverPermutation := rfl

end LeanDa

end
