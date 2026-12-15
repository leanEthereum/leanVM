module

public import Statement.Verifier.Transcript

/-!
# The prover's transcript steps, on the verifier's sponge

What each entry point of `rustc/transcript.rs` computes, as the verifier's duplex sponge
(`LeanVM.Protocol.Compile.Sponge`, `Statement/Verifier/Transcript.lean`) over Keccak-f[1600]:
`seeded` for `transcript_new`, `observed` for `transcript_observe`, `sampled` for
`transcript_sample` and `nonceBound` for `transcript_absorb_nonce`.

The prover's state does not hold a sponge. It holds the next permutation's input, the number of
scalars waiting and the challenge a grind drew: `Holds` says which sponges these stand for.
-/

@[expose] public section

namespace ProverAsm.Statement.Transcript

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile

/-- The sponge `transcript_new` leaves: the permutation of the IV and the public input, nothing
waiting. It is the sponge the verifier's run starts from (`runProof`, on `spongeSeedWith`'s
state). -/
def seeded (iv publicInput : Digest256) : Sponge :=
  ⟨keccakF1600 (seedInput iv publicInput), [], none⟩

/-- The sponge after `transcript_observe` absorbs `x`: the verifier's `absorb` with the tag of a
sent scalar. -/
def observed (sponge : Sponge) (x : E) : Sponge :=
  Id.run (absorb (m := Id) keccakF1600 sponge x dsObserve)

/-- The challenge `transcript_sample` draws and the sponge it leaves: the verifier's `squeeze`. -/
def sampled (sponge : Sponge) : E × Sponge :=
  Id.run (squeeze (m := Id) keccakF1600 sponge)

/-- The sponge after `transcript_absorb_nonce` binds `nonce`: the verifier's `absorbNonce` on the
scalar whose first limb is the nonce, without the proof of work it returns. -/
def nonceBound (sponge : Sponge) (nonce : UInt64) : Sponge :=
  (Id.run (absorbNonce (m := Id) keccakF1600 sponge (ofK (K.ofLane nonce)))).2

/-- **What the prover's state holds of a sponge.** `lanes` is the next permutation's input
(`duplexInput`: the waiting scalars in the rate, then zeros, and the capacity of the sponge's
state), `nPending` counts the waiting scalars, at most `rateScalars`, and `ground` is the
challenge a grind drew. The rate of the sponge's state is not held: a challenge is read from it
before the next scalar overwrites it. -/
structure Holds (lanes : KeccakState) (nPending : UInt64) (ground : Option E) (sponge : Sponge) :
    Prop where
  lanes : lanes = duplexInput sponge
  nPending : nPending.toNat = sponge.pending.length
  bound : sponge.pending.length ≤ rateScalars
  ground : ground = sponge.ground

end ProverAsm.Statement.Transcript

end
