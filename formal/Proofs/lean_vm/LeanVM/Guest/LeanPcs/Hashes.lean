/-
  LeanVM.Guest.LeanPcs.Hashes

  leanPCS's hashes beside its tree's, over Keccak-f[1600]: the 40-byte tagged hash, the
  out-of-domain point and the seed.
-/

module

public import LeanVM.Guest.LeanPcs.ShakeChain
public import LeanVM.Protocol.LeanPcs.Claim
import LeanVM.Protocol.KeccakHash

/-!
# The tagged hash of a claim and of a statement

`h40With` is the SHAKE256-320 hash of the tag padded to `32` bytes, then the data. Over
Keccak-f[1600], the statement of a list of claims, an opening proof's out-of-domain point and its
seed are the explicit hashes below.
-/

@[expose] public section

namespace LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile (Bytes mapM_id)
open LeanVM.Core.Value.Keccak

/-- A tag then zeros to `32` bytes. -/
def tag32 (tag : Bytes) : Bytes := tag ++ List.replicate (32 - tag.length) 0

/-- **The `40`-byte hash with a tag** over Keccak-f[1600]. -/
def h40 (tag x : Bytes) : Bytes := h40With (M := Id) keccakF1600 tag x

theorem h40_eq (tag x : Bytes) : h40 tag x = digestBytes (shake256_320 (tag32 tag ++ x)) := rfl

/-- **The five words of a tagged hash** are SHAKE256-320's of the padded tag and the data. -/
theorem digestOfBytes_h40 (tag x : Bytes) :
    digestOfBytes (h40 tag x) = shake256_320 (tag32 tag ++ x) := by
  rw [h40_eq, digestOfBytes_digestBytes]

/-- Keccak-256 over Keccak-f[1600] in `Id` is the deployed Keccak-256. -/
theorem keccak256With_keccakF1600 : keccak256With (m := Id) keccakF1600 = keccak256 := rfl

/-! ## The statement of a list of claims -/

/-- **The statement of claim hashes over Keccak-f[1600]** is the tagged hash of the hashes, then
their count, one byte. -/
theorem statementOfHashesWith_keccakF1600 (hashes : List Bytes) (h1 : 1 ≤ hashes.length)
    (h255 : hashes.length ≤ maxClaimsPerStatement) :
    statementOfHashesWith (M := Id) keccakF1600 hashes =
      some (h40 "leanPCS-statement".toUTF8.toList (hashes.flatten ++ [hashes.length.toUInt8])) := by
  rw [statementOfHashesWith, ite_eq_left ⟨h1, h255⟩]
  rfl

/-- **The statement of a list of claims over Keccak-f[1600]** is the tagged hash of the claims'
tagged hashes, then their count, one byte. -/
theorem statementWith_keccakF1600 (claims : List Bytes) (h1 : 1 ≤ claims.length)
    (h255 : claims.length ≤ maxClaimsPerStatement) :
    statementWith (M := Id) keccakF1600 claims =
      some (h40 "leanPCS-statement".toUTF8.toList
        ((claims.map (h40 "leanPCS-claim".toUTF8.toList)).flatten ++
          [claims.length.toUInt8])) := by
  rw [statementWith, mapM_id]
  have h := statementOfHashesWith_keccakF1600 (claims.map (h40 "leanPCS-claim".toUTF8.toList))
    (by simpa using h1) (by simpa using h255)
  rw [List.length_map] at h
  exact h

/-! ## The out-of-domain point and the seed of an opening proof -/

/-- The out-of-domain point of a root over a permutation in `Id`: a coordinate the element of the
last `24` bytes of one Keccak-256 hash. -/
theorem oodPointWith_id (F : KeccakState → Id KeccakState) (n : ℕ) (root : Digest320) :
    oodPointWith (M := Id) F n root =
      (List.range n).map fun b ↦
        elementOfBytes ((KeccakHash.digestBytes (keccak256With (m := Id) F
          ("leanPCS-ood".toUTF8.toList ++ [version.toUInt8, n.toUInt8] ++ digestBytes root ++
            [b.toUInt8]))).drop (32 - 24)) := by
  rw [oodPointWith, mapM_id]
  rfl

/-- **The out-of-domain point of a root over Keccak-f[1600]**: coordinate `b` the element of the
last `24` bytes of one Keccak-256 hash. -/
theorem oodPointWith_keccakF1600 (n : ℕ) (root : Digest320) :
    oodPointWith (M := Id) keccakF1600 n root =
      (List.range n).map fun b ↦
        elementOfBytes ((KeccakHash.digestBytes (keccak256 ("leanPCS-ood".toUTF8.toList ++
          [version.toUInt8, n.toUInt8] ++ digestBytes root ++ [b.toUInt8]))).drop
            (32 - 24)) := by
  rw [oodPointWith_id, keccak256With_keccakF1600]

/-- The seed of an opening proof over a permutation in `Id`: the permutation of leanVM's seed input
from the five words of the SHAKE256-320 hash of the claim's bytes. -/
theorem claimSeedWith_id (F : KeccakState → Id KeccakState) (claim : Claim) :
    claimSeedWith (M := Id) F claim =
      F (Compile.seedInput
        #v[(Id.run (shake256_320With (M := Id) F claim.encode))[0],
          (Id.run (shake256_320With (M := Id) F claim.encode))[1],
          (Id.run (shake256_320With (M := Id) F claim.encode))[2],
          (Id.run (shake256_320With (M := Id) F claim.encode))[3]]
        #v[(Id.run (shake256_320With (M := Id) F claim.encode))[4], 0, 0, 0]) := rfl

/-- **The seed of an opening proof over Keccak-f[1600]**: the permutation of leanVM's seed input
from the five words of the SHAKE256-320 hash of the claim's bytes. -/
theorem claimSeedWith_keccakF1600 (claim : Claim) :
    claimSeedWith (M := Id) keccakF1600 claim =
      keccakF1600 (Compile.seedInput
        #v[(shake256_320 claim.encode)[0], (shake256_320 claim.encode)[1],
          (shake256_320 claim.encode)[2], (shake256_320 claim.encode)[3]]
        #v[(shake256_320 claim.encode)[4], 0, 0, 0]) :=
  claimSeedWith_id keccakF1600 claim

end LeanPcs

end
