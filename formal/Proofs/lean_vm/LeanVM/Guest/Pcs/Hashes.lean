/-
  LeanVM.Guest.Pcs.Hashes

  leanPCS's hashes beside its tree's, over Keccak-f[1600]: the 40-byte tagged hash, whose two
  Keccak-256 hashes share every block but the last, the out-of-domain point and the seed.
-/

module

public import LeanVM.Guest.Pcs.ShakeChain
public import LeanVM.Protocol.Pcs.Claim
import LeanVM.Protocol.KeccakHash

/-!
# The tagged hash of a claim and of a statement

`h40With` hashes the tag padded to `32` bytes, the data and a counter byte `0`, then the same with
the counter `1`, and keeps `40` bytes.

* `statementWith_keccakF1600`: the statement of a list of claims is `h40` of their `h40`s;
* `oodPointWith_keccakF1600`, `claimSeedWith_keccakF1600`: an opening's out-of-domain point, one
  Keccak-256 hash a coordinate, and its seed, Keccak-f[1600] of the stock seed input from the
  SHAKE256-320 hash of the claim's bytes.
-/

@[expose] public section

namespace LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile (Bytes mapM_id)
open LeanVM.Guest.Value.Keccak

/-- A tag then zeros to `32` bytes. -/
def tag32 (tag : Bytes) : Bytes := tag ++ List.replicate (32 - tag.length) 0

/-- **The `40`-byte hash with a tag** over Keccak-f[1600]. -/
def h40 (tag x : Bytes) : Bytes := h40With (M := Id) keccakF1600 tag x

theorem h40_eq (tag x : Bytes) :
    h40 tag x = KeccakHash.digestBytes (keccak256 (tag32 tag ++ x ++ [0])) ++
      (KeccakHash.digestBytes (keccak256 (tag32 tag ++ x ++ [1]))).take 8 := rfl

/-- One block absorbed. -/
theorem absorbChunks_one (state : KeccakState) (bytes : Bytes) :
    absorbChunks 1 state bytes = absorbBlock state bytes :=
  absorbBlock_take state bytes

/-- A Keccak-256 digest's bytes are its state's first four lanes'. -/
theorem digestBytes_digestOf (state : KeccakState) :
    KeccakHash.digestBytes (digestOf state) =
      [Keccak.lane state 0, Keccak.lane state 1, Keccak.lane state 2,
        Keccak.lane state 3].flatMap wordBytes := rfl

/-- The first eight bytes of words' bytes are the first word's. -/
theorem take_flatMap_wordBytes (w : UInt64) (ws : List UInt64) :
    ((w :: ws).flatMap wordBytes).take 8 = wordBytes w := by
  rw [List.flatMap_cons, List.take_left' (wordBytes_length w)]

/-! ## A tag and data of whole words, by lanes -/

/-- Keccak-256 over Keccak-f[1600] in `Id` is the deployed Keccak-256. -/
theorem keccak256With_keccakF1600 : keccak256With (m := Id) keccakF1600 = keccak256 := rfl

/-! ## The statement of a list of claims -/

/-- **The statement of a list of claims over Keccak-f[1600]** is the tagged hash of the claims'
tagged hashes. -/
theorem statementWith_keccakF1600 (claims : List Bytes) (h1 : 1 ≤ claims.length)
    (h16 : claims.length ≤ maxClaimsPerStatement) :
    statementWith (M := Id) keccakF1600 claims =
      some (h40 "leanPCS-statement".toUTF8.toList
        (claims.map (h40 "leanPCS-claim".toUTF8.toList)).flatten) := by
  rw [statementWith, ite_eq_left ⟨h1, h16⟩, mapM_id]
  rfl

/-! ## The out-of-domain point and the seed of an opening -/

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

/-- The seed of an opening over a permutation in `Id`: the permutation of the stock seed input from
the five words of the SHAKE256-320 hash of the claim's bytes. -/
theorem claimSeedWith_id (F : KeccakState → Id KeccakState) {n : ℕ}
    (commitment : Commitment) (claim : PcsClaim n) :
    claimSeedWith (M := Id) F commitment claim =
      F (Compile.seedInput
        #v[(Id.run (shake256_320With (M := Id) F (claimBytes commitment claim)))[0],
          (Id.run (shake256_320With (M := Id) F (claimBytes commitment claim)))[1],
          (Id.run (shake256_320With (M := Id) F (claimBytes commitment claim)))[2],
          (Id.run (shake256_320With (M := Id) F (claimBytes commitment claim)))[3]]
        #v[(Id.run (shake256_320With (M := Id) F (claimBytes commitment claim)))[4],
            0, 0, 0]) := rfl

/-- **The seed of an opening over Keccak-f[1600]**: the permutation of the stock seed input from
the five words of the SHAKE256-320 hash of the claim's bytes. -/
theorem claimSeedWith_keccakF1600 {n : ℕ} (commitment : Commitment) (claim : PcsClaim n) :
    claimSeedWith (M := Id) keccakF1600 commitment claim =
      keccakF1600 (Compile.seedInput
        #v[(shake256_320 (claimBytes commitment claim))[0],
          (shake256_320 (claimBytes commitment claim))[1],
          (shake256_320 (claimBytes commitment claim))[2],
          (shake256_320 (claimBytes commitment claim))[3]]
        #v[(shake256_320 (claimBytes commitment claim))[4], 0, 0, 0]) :=
  claimSeedWith_id keccakF1600 commitment claim

end LeanPcs

end
