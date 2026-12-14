module

public import Common.LeanDa.WithHash
public import Common.Lanes
public import Common.RandomPermutation

/-!
# The statement's LeanDA is the hash-parameter form, the hash over the permutation

The statement's LeanDA hashes with Keccak-256 over the permutation it is given (`keccak256With`)
to leanVM's digests; Benedikt Wagner's framework and its proofs take the hash as a parameter of its
own (`Common.LeanDa.WithHash`), answering `32` bytes. Each statement definition, its digests read as
bytes (`Digest256.toBytes`, injective), is the hash-parameter one with the hash Keccak-256 over the
permutation (`hashOver π`), by unfolding, and by induction for the recursive one
(`merkleRootWith_id`).

This module comes from the instantiation of Benedikt Wagner's framework for erasure code
commitments (https://github.com/b-wagn/fv-pq-da) with LeanDA.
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

theorem blobRoot_id {r : ℕ} (c : Fin (r * 128) → Cell) (i : ℕ) :
    (Id.run (blobRootWith (pureIn π) c i)).toBytes = blobRootWithHash (hashOver π) c i :=
  merkleRootWith_id π 7 _

theorem commitCells_eq_withHash {r : ℕ} (c : Fin (r * 128) → Cell) :
    (commitCells π c).toBytes = commitCellsWithHash (hashOver π) c := by
  have h := merkleRootWith_id π logMaxRows fun i ↦ Id.run (blobRootWith (pureIn π) c i)
  rw [funext (blobRoot_id π c)] at h
  simp only [commitCellsWithHash, ← h, countBytes, pairBytes_toBytes, hashOver_eq]
  rfl

end Pure

end LeanDa

end
