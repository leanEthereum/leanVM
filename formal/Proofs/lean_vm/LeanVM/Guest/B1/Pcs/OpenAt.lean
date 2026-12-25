/-
  LeanVM.Guest.B1.Pcs.OpenAt

  `pcs_open`'s placed completeness: the statement.
-/

module

public import LeanVM.Guest.B1.Pcs.Placed
public import LeanVM.Guest.B1.Pcs.Roles

/-!
# `pcs_open`, placed: the statement

`PcsOpenPlaced` is what `pcs_claim_opening`'s placed completeness takes of `pcs_open`, in the form
of `Placed.lean`. For a claim `claim` on `commitment`, of `2^n` words, whose opening `proof` the
verifier accepts (`Prover.pcsRead` of the claim's bytes gives what its run read, `read`), on a
memory whose layout holds the exponent table, the claim's record (`pcs_claim`'s `out`), its point
and the commitment's out-of-domain point, the call

    pcs_open(g^(n - PCS_MIN_VARIABLES), crec, point, oodp, tabs)

returns nothing, by a tree of the shape `openShp n`, exact at every node, within that shape's words,
which pops the opening's scalars, zero padded to `PCS_STREAM_CAP` (`pcs_stream`), then every level's
Merkle hints (`Prover.pcsMerkleHints`): the entries of `Prover.pcsOpeningHints` after the claim's.

Definitions only: the module that proves it imports the levels' placed lemmas.
-/

namespace LeanVM.Guest.B1.Pcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value
open LeanVM.Core.Memory LeanVM.Guest.Memory LeanVM.Guest.B1 LeanVM.Guest.Budget
open LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier (gen)
open LeanVM.Protocol.Compile (Bytes Proof)
open LeanVM.Guest.B1.Main (Layout)
open LeanPcs

@[expose] public section

variable {cert : FnId → V → ℕ}

/-- The entries `pcs_open` pops for an opening whose run read `read`: its scalars, zero padded to
`PCS_STREAM_CAP`, then each level's Merkle hints. -/
def pcsOpenHints (read : LeanPcs.Read) : List Pop :=
  ("pcs_stream",
      read.scalars ++ List.replicate (LeanVM.Guest.Prover.pcsStreamCap - read.scalars.length) 0) ::
    LeanVM.Guest.Prover.pcsMerkleHints true read.openings

/-- The words of a call of `pcs_open` on a claim of `2^n` words whose record is at `crecE`, its
point at `pointE`, the out-of-domain point at `oodpE`, on a memory whose exponent table is at
`sqE`. -/
noncomputable def pcsOpenArgs (n crecE pointE oodpE sqE : ℕ) : List E :=
  [gen ^ (n - pcsMinVars), VerifySub.ptr crecE, VerifySub.ptr pointE, VerifySub.ptr oodpE,
    VerifySub.ptr sqE * gen ^ winTabAt]

/-- **`pcs_open` is complete, placed, on every accepted opening.** -/
def PcsOpenPlaced (cert : FnId → V → ℕ) : Prop :=
  ∀ (n : ℕ) (commitment : Commitment) (claim : PcsClaim n) (proof : Proof) (read : LeanPcs.Read),
    LeanVM.Guest.Prover.pcsRead (claimBytes commitment claim) proof = some (n, read) →
    ∀ (sqE crecE pointE oodpE : ℕ) (Lin : Layout), (sqE, expTabAllWords) ∈ Lin →
      (crecE, (claimRecOf n commitment claim).cells) ∈ Lin →
      (pointE, claim.point.toList) ∈ Lin →
      (oodpE, oodPointWith (M := Id) keccakF1600 n commitment.root) ∈ Lin →
      PlacedAt cert fn_idx% «pcs_open» Lin (pcsOpenArgs n crecE pointE oodpE sqE) (Returns [])
        (openShp n) (pcsOpenHints read)

end
end LeanVM.Guest.B1.Pcs
