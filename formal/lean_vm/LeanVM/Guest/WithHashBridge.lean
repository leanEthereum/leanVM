/-
  LeanVM.Guest.WithHashBridge

  The guest's deployed definitions, over Keccak-f[1600] in the statement, are the proofs' forms with
  the deployed Keccak-256 and Keccak-f[1600] (`LeanVM.Guest.WithHash`).
-/

module

import LeanVM.Protocol.WithHashBridge
public import LeanVM.Guest.WithHash
import LeanDa.Commitment
public import LeanVM.Guest.AcceptableChild
public import LeanDa.WithHash
public import LeanVM.Facts.MerkleLeaf

open EthLib.Cryptography.Hash.Keccak (State keccakF Lanes4 keccak256ToLanesWith keccak256ToLanes)

/-!
# The guest's deployed definitions are the forms with a hash

The statement's guest specification computes over Keccak-f[1600], with EthLib's Keccak-256 over it;
the proofs' forms take Keccak-256 as a function of its own. At the deployed hash
(`keccak256ToLanesWith keccakF` in `Id`):

* the batching's run and the openings' climb (`runBatching_deployed`, `climbTo_eq_withHash`);
* LeanDA's commitment (`commitCells_keccakF1600`).
-/

@[expose] public section

namespace LeanVM

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

namespace Da

/-- LeanDA's hash over Keccak-f[1600] is Keccak-256 as LeanDA's hash. -/
theorem hashOver_keccakF1600 : LeanDa.hashOver keccakF = keccak256Bytes := rfl

/-- The statement's commitment to the matrix of codewords `rows`, as bytes, is the crate's, computed
level by level (`LeanDa.commitCodewords_eq_commitCells`). -/
theorem commitCells_keccakF1600 (rows : List (List E))
    (hrows : ∀ row ∈ rows, row.length = 2 ^ LeanDa.logM) (hle : rows.length ≤ LeanDa.maxRows) :
    (LeanDa.commitCells keccakF (LeanDa.cellsOfRows rows)).bytes =
      LeanDa.commitCodewordsWithHash keccak256Bytes rows := by
  rw [LeanDa.commitCells_eq_withHash, hashOver_keccakF1600,
    LeanDa.commitCodewords_eq_commitCells _ rows hrows hle]

end Da

namespace Guest

theorem Batch.runBatching_deployed (prog : VerifierProgram Bool) (proof : Proof) :
    Batch.runBatching (m := Id) keccakF prog proof =
      Batch.runBatchingWithHash (m := Id)
          (fun b ↦ keccak256ToLanes ⟨b.toArray⟩)
        keccakF prog proof := by
  simp only [Batch.runBatching, Batch.runBatchingWithHash, runProof_eq_withHash]
  rfl

theorem Limits.climbTo_eq_withHash (node : Lanes4) (q : ℕ) (path : List Lanes4) :
    Limits.climbTo node q path = Id.run (climbWithHash (m := Id)
      (fun b ↦ keccak256ToLanes ⟨b.toArray⟩) node q path) := by
  rw [Limits.climbTo, climb_eq_withHash]
  rfl

end Guest

end LeanVM

end
