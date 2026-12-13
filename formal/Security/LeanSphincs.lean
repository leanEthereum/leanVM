module

public import Spec.LeanSphincs
public import Security.HashSignatures

/-!
# leanSPHINCS's security

The SUF-CMA game of `Security/SufCma.lean` instantiated with leanSPHINCS (`Spec/LeanSphincs.lean`):
a uniform secret key, forgeries, and the end statement `Sphincs.LeanSphincsStronglyUnforgeable`,
proved by `Sphincs.leanSphincsStronglyUnforgeable` (`lean_sphincs`).
-/

@[expose] public section

namespace Sphincs

open HashSig (HashInput Message bigEndian address)
open HashSig.OverPermutation (shake256)
open LeanVM.Semantics (KeccakState)

/-- A uniform secret key. -/
def sampleSecretKey : Rpm.Coins SecretKey :=
  SecretKey.mk <$> HashSig.uniformBytes 32

/-! ## Forgeries -/

structure Forgery where
  message : Message
  signature : Signature
deriving DecidableEq

/-! ## Security in the random-permutation model -/

namespace RandomPermutationModel

open Rpm Rpm.SufCma

/-- leanSPHINCS in the generic SUF-CMA game, over `π` (`queryPermutation`): a uniform secret key,
its public key, the deterministic signer, the verifier, and the winning condition: a forgery the
signer did not return (`SignerReturnedForgery`). The signature limit is the end statement's bound on
the signing requests. -/
def sufCmaScheme :
    Scheme SecretKey PublicKey SecretKey Message (Option Signature) Forgery where
  sampleSeed := sampleSecretKey
  generateKeys secretKey := (fun keys ↦ (keys.1, secretKey)) <$> keygen queryPermutation secretKey
  sign secretKey message := sign queryPermutation secretKey message
  verify pk forgery := verify queryPermutation pk forgery.message forgery.signature
  winningCondition log forgery :=
    decide (¬SignerReturnedForgery id log forgery.message forgery.signature)

end RandomPermutationModel

/-! ### The end statement -/

section EndStatement

open Rpm.SufCma

/-- The additive constant of leanSPHINCS's bound, in units of `2^-143`: below the 829 calls of `π`
that a verification makes. -/
def securitySlack : Nat := 815

/-- **leanSPHINCS in the random-permutation model**: an adversary that itself makes at most `q`
calls of `π` and `π⁻¹` and at most `N = 340,000` signing requests forges with probability at most
`(q + 815) / 2^143` (`StronglyUnforgeable` at 143 bits). Key generation, the signer's hashing, its
searches included, and the forgery's verification are not charged to `q`. Keys, messages and
signatures are bytes, the secret key uniform: a forgery may be any `signatureByteCount = 5646` bytes
the signer did not return for its message. Proved by `Sphincs.leanSphincsStronglyUnforgeable`. A key
past its signature limit, which the signer does not count, is not covered: keeping within it is the
key holder's duty. -/
abbrev LeanSphincsStronglyUnforgeable : Prop :=
  StronglyUnforgeable RandomPermutationModel.sufCmaScheme signatureLimit securitySlack 143

end EndStatement

end Sphincs

end
