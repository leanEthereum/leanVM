/-
  LeanVM.Guest.B1.LeanPcs.OpenAt

  `lean_pcs_open`'s placed completeness: the statement.
-/

module

public import LeanVM.Guest.B1.LeanPcs.Placed
public import LeanVM.Guest.B1.LeanPcs.Roles

/-!
# `lean_pcs_open`, placed: the statement

`LeanPcsOpenPlaced` is what `lean_pcs_claim_opening_proof`'s placed completeness takes of `lean_pcs_open`, in the form
of `Placed.lean`. For a claim `claim`, of `2^n` words, whose opening proof `proof` the
verifier accepts (`Prover.leanPcsRead` of the claim's bytes gives what its run read, `read`), on a
memory whose layout holds the exponent table, the claim's record (`lean_pcs_claim`'s `out`), its point
and the commitment's out-of-domain point, the call

    lean_pcs_open(g^(n - LEAN_PCS_MIN_VARIABLES), crec, point, oodp, tabs)

returns nothing, by a tree of the shape `openShp n`, exact at every node, within that shape's words,
which pops the opening proof's scalars, zero padded to `LEAN_PCS_STREAM_CAP` (`lean_pcs_stream`), then every
level's Merkle hints (`Prover.leanPcsLevelHints`): the entries of `Prover.leanPcsOpeningProofHints` after the
claim's.

Definitions only: the module that proves it imports the levels' placed lemmas.
-/

namespace LeanVM.Guest.B1.LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value
open LeanVM.Core.Memory LeanVM.Guest.Memory LeanVM.Guest.B1 LeanVM.Guest.Budget
open LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier (gen)
open LeanVM.Protocol.Compile (Bytes Proof)
open LeanVM.Guest.B1.Main (Layout)
open _root_.LeanPcs

@[expose] public section

variable {cert : FnId → V → ℕ}

/-- The entries `lean_pcs_open` pops for an opening proof whose run read `read`: its scalars, zero padded
to `LEAN_PCS_STREAM_CAP`, then each level's Merkle hints. -/
def leanPcsOpenHints (read : LeanPcs.Read) : List Pop :=
  ("lean_pcs_stream",
      read.scalars ++ List.replicate (LeanVM.Guest.Prover.leanPcsStreamCap - read.scalars.length) 0) ::
    read.openings.flatMap LeanVM.Guest.Prover.leanPcsLevelHints

/-- The words of a call of `lean_pcs_open` on a claim of `2^n` words whose record is at `crecE`, its
point at `pointE`, the out-of-domain point at `oodpE`, on a memory whose exponent table is at
`sqE`. -/
noncomputable def leanPcsOpenArgs (n crecE pointE oodpE sqE : ℕ) : List E :=
  [gen ^ (n - leanPcsMinVars), VerifySub.ptr crecE, VerifySub.ptr pointE, VerifySub.ptr oodpE,
    VerifySub.ptr sqE * gen ^ winTabAt]

/-- **`lean_pcs_open` is complete, placed, on every accepted opening proof.** -/
def LeanPcsOpenPlaced (cert : FnId → V → ℕ) : Prop :=
  ∀ (n : ℕ) (claim : LeanPcs.Claim) (proof : Proof) (read : LeanPcs.Read),
    LeanVM.Guest.Prover.leanPcsRead claim.encode proof = some (n, read) →
    ∀ (sqE crecE pointE oodpE : ℕ) (Lin : Layout), (sqE, expTabAllWords) ∈ Lin →
      (crecE, (claimRecOf claim).cells) ∈ Lin →
      (pointE, claim.point) ∈ Lin →
      (oodpE, oodPointWith (M := Id) keccakF1600 n claim.commitment.root) ∈ Lin →
      PlacedAt cert fn_idx% «lean_pcs_open» Lin (leanPcsOpenArgs n crecE pointE oodpE sqE) (Returns [])
        (openShp n) (leanPcsOpenHints read)

end
end LeanVM.Guest.B1.LeanPcs
