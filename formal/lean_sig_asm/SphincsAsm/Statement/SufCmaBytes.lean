module

public import Statement.LeanSphincs
public import SphincsAsm.Statement.Decode

/-!
# Byte-level SUF-CMA statement for leanSPHINCS

Conditionally lifts `Sphincs.RandomPermutationModel.sufCmaScheme` and
`Sphincs.LeanSphincsStronglyUnforgeable` (proved in the separate `formal/lean_sphincs` package)
from structured types (`PublicKey`, `Message`, `Signature`) to canonical fixed-length wire byte
arrays (`Vector UInt8 32`, `Vector UInt8 32`, `Vector UInt8 7740`).

Statement-only module importing no proofs and no `Kraken` modules.
-/

@[expose] public section

namespace SphincsAsm.Statement

open _root_.Sphincs HashSig Common Common.SufCma Native.SphincsVerifier

/-- Canonical 32-byte wire public key (`PK.seed || PK.root`). -/
abbrev PkBytes : Type := Vector UInt8 pkSize

/-- Canonical 32-byte wire message. -/
abbrev MsgBytes : Type := Vector UInt8 msgSize

/-- Canonical 7740-byte wire signature. -/
abbrev SigBytes : Type := Vector UInt8 sigSize

/-- A claimed byte-level forgery `(message, signature)` over raw canonical wire buffers. -/
structure ByteForgery where
  message : MsgBytes
  signature : SigBytes
  deriving DecidableEq

/-- leanSPHINCS in the SUF-CMA random-permutation game directly over raw canonical wire bytes
(`32 B` public key, `32 B` message, `7740 B` signature). The verifier decodes the raw bytes via
`decodePk`/`decodeMsg`/`decodeSig` and runs `Sphincs.Verification.verify queryPermutation` (which
instantiates definitionally to `Sphincs.verifyWithKeccak` under `LeanVM.Semantics.keccakF1600`).
Freshness is checked directly on raw byte vectors. -/
noncomputable def byteSufCmaScheme :
    Scheme MasterSeed PkBytes SecretKey MsgBytes (Option SigBytes) ByteForgery where
  sampleSeed := RandomPermutationModel.sufCmaScheme.sampleSeed
  generateKeys seed := do
    let (pk, sk) ← RandomPermutationModel.sufCmaScheme.generateKeys seed
    return (encodePk pk, sk)
  sign sk msgBytes := do
    let sigOpt ← RandomPermutationModel.sufCmaScheme.sign sk (decodeMsg msgBytes.toList)
    return sigOpt.map encodeSig
  verify pkBytes forgery :=
    Verification.verify queryPermutation
      (decodePk pkBytes.toList)
      (decodeMsg forgery.message.toList)
      (decodeSig forgery.signature.toList)
  winningCondition log forgery :=
    decide (¬ SignerReturnedForgery id log forgery.message forgery.signature)

/-- **Byte-level SUF-CMA security of leanSPHINCS in the random-permutation model** at 127 bits
(identical security parameters `signatureLimit`, `securitySlack`, `127` as
`Sphincs.LeanSphincsStronglyUnforgeable`). -/
abbrev ByteLeanSphincsStronglyUnforgeable : Prop :=
  StronglyUnforgeable byteSufCmaScheme signatureLimit securitySlack 127

/-- Lifting theorem statement: structured-type SUF-CMA (`Sphincs.LeanSphincsStronglyUnforgeable`)
implies byte-level SUF-CMA (`ByteLeanSphincsStronglyUnforgeable`). -/
def ByteSufCmaLift : Prop :=
  LeanSphincsStronglyUnforgeable → ByteLeanSphincsStronglyUnforgeable

end SphincsAsm.Statement

end
