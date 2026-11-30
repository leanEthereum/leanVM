module

public import Statement.HashSignatures
public import EthLib.Cryptography.Sphincs

/-!
# leanSPHINCS

leanSPHINCS is EthLib's (`EthLib.Cryptography.Sphincs`, at the commit `Statement/lakefile.toml`
pins): its key generation (`keyGenWith`), signer (`signWith`) and verifier (`verifyWith`), each over
a hash `H` of bytes. Here `H` is EthLib's Keccak-256 sponge over a permutation `π` of leanVM's
Keccak state (`sphincsHash`): in the end statement `π` is the random permutation, in the
aggregation's claims leanVM's Keccak-f[1600] (`verifyWithKeccak`).

This file holds what leanVM's statement adds around EthLib's scheme: a claim's message as EthLib's
bytes, the forgery of the SUF-CMA game of `Statement/SufCma.lean`, and the end statement
`LeanSphincs.RandomPermutationModel.LeanSphincsStronglyUnforgeable`, which `lean_vm` proves from
EthLib's theorem.
-/

@[expose] public section

open OracleComp OracleSpec ENNReal

namespace LeanSphincs

open EthLib.Cryptography.Sphincs (PublicKey SecretKey Signature Message Seed keyGenWith signWith
  verifyWith)
open EthLib.Cryptography.Sphincs.Constants (SIGNATURE_LIMIT)
open LeanVM.Semantics (KeccakState keccakF1600 stateToEthLib stateOfEthLib)

/-! ## The hash -/

/-- **leanSPHINCS's hash `H` over `π`**: EthLib's Keccak-256, its sponge over `π`, each state
carried to leanVM's layout and back. -/
def sphincsHash {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState) :
    ByteArray → m (Vector UInt8 32) :=
  EthLib.Cryptography.Hash.Keccak.keccak256With fun s ↦ stateToEthLib <$> π (stateOfEthLib s)

/-- A bit vector's `n` low bytes, least significant first. -/
def bytesOfBits (n : Nat) {w : Nat} (value : BitVec w) : Vector UInt8 n :=
  Vector.ofFn fun i ↦ UInt8.ofBitVec (value.extractLsb' (8 * i.val) 8)

/-- **leanSPHINCS verification as deployed**: EthLib's, its hash Keccak-256 over Keccak-f[1600].
A claim's 256-bit message is its 32 bytes, least significant first. -/
def verifyWithKeccak (publicKey : PublicKey) (message : HashSig.Message)
    (signature : Signature) : Bool :=
  Id.run (verifyWith (sphincsHash (m := Id) keccakF1600) publicKey (bytesOfBits 32 message)
    signature)

/-! ## Forgeries -/

/-- A claimed forgery: a message and a signature. -/
structure Forgery where
  /-- The message. -/
  message : Message
  /-- Its claimed signature. -/
  signature : Signature
deriving DecidableEq

/-! ## Security in the random-permutation model -/

namespace RandomPermutationModel

open Common Common.SufCma

/-- **The key's seed `SK.seed`**: 32 uniform bytes. -/
noncomputable def sampleSeed : ProbComp Seed :=
  bytesOfBits 32 <$> HashSig.sampleMasterSeed

/-- leanSPHINCS in the generic SUF-CMA game, its hash over `π` (`queryPermutation`): the seed, key
generation, the deterministic signer, which keeps its key, the verifier, and the winning
condition: at most `2^30` requests (the scheme's rule of use, which the end statement's request
bound already implies) and a forgery the signer did not return (`SignerReturnedForgery`). -/
noncomputable def sufCmaScheme :
    Scheme Seed PublicKey SecretKey Message (Option Signature) Forgery where
  sampleSeed := sampleSeed
  generateKeys seed := Prod.swap <$> keyGenWith (sphincsHash queryPermutation) seed
  sign secretKey message :=
    Except.toOption <$> signWith (sphincsHash queryPermutation) secretKey message
  verify publicKey forgery :=
    verifyWith (sphincsHash queryPermutation) publicKey forgery.message forgery.signature
  winningCondition log forgery :=
    decide (log.length ≤ SIGNATURE_LIMIT ∧
      ¬SignerReturnedForgery id log forgery.message forgery.signature)

/-- The additive constant of leanSPHINCS's bound, in units of `2^-127`. -/
def securitySlack : Nat := 2 ^ 19

/-- **leanSPHINCS in the random-permutation model**: an adversary that itself makes at most `q`
calls of `π` and `π⁻¹` and at most `2^30` signing requests forges with probability at most
`(q + 2^19) · 2^-127` (`StronglyUnforgeable` at 127 bits). The signer's hashing, its WOTS+C counter
search included, key generation and the forgery's verification are not charged to `q`. A key past
its signature limit, which the signer does not count, is not covered: keeping within it is the key
holder's duty. -/
abbrev LeanSphincsStronglyUnforgeable : Prop :=
  StronglyUnforgeable sufCmaScheme SIGNATURE_LIMIT securitySlack 127

end RandomPermutationModel

end LeanSphincs

end
