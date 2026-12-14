module

public import LeanSphincs.Proof.Spec.Twin
public import LeanSphincs.Proof.Scheme.Layout
public import LeanSphincs.Proof.Rpm.Correctness

@[expose] public section

/-! The byte encoding between the proofs' scheme (`Proof/…`, typed keys and signatures over a
`Params`) and the scheme of `Scheme/Spec.lean` (byte strings): the parameters of a profile, the
encoders, and the two fixed hash functions of the proofs as the spec's hashes. -/

open OracleComp OracleSpec

namespace leanSphincs.Spec

/-- The proofs' parameters of a profile. -/
abbrev Profile.params : Profile → Params
  | .standard => standardUsersKey
  | .automated => automatedUsersKey

variable [Params]

/-- A hash value as its `N` bytes. -/
def encDigest (d : Digest) : Bytes := bytesLE hashBytes d

/-- A public key as `P ‖ root`. -/
def encPublicKey (pk : PublicKey) : Bytes := bytesLE hashBytes pk.parameter ++ bytesLE hashBytes pk.root

/-- A message as its 36 bytes. -/
def encMessage (m : Message) : Bytes := bytesLE 36 m

/-- A seed as its 32 bytes. -/
def encSeed (seed : MasterSeed) : Bytes := bytesLE 32 seed

/-- A signature as its bytes: the randomizer, the FORS openings, then the layers from the bottom up. -/
def encSignature (σ : Signature) : Bytes := serializeSignature σ

/-- A secret key of the proofs as a secret key of the spec, for the kept height `b`. -/
def encSecretKey (b : ℕ) (sk : Seeded.SecretKey) : SecretKey where
  S := bytesLE 32 sk.seed
  P := bytesLE hashBytes sk.parameter
  prf := bytesLE 32 sk.prf
  root := bytesLE hashBytes sk.root
  b := b
  kept := (List.range (b + 1)).map fun z ↦
    (List.range (2 ^ (b - z))).map fun i ↦ bytesLE hashBytes (sk.kept z i)
  surrogates := (List.range (keptHeightTop b)).map fun j ↦ bytesLE hashBytes (sk.surrogates (b + j))
where
  /-- The levels of the top tree above its kept part. -/
  keptHeightTop (b : ℕ) : ℕ := 18 - b

/-- The spec's hashes, as functions, agree with the proofs' two fixed hash functions: the 32 bytes of
the Keccak-256 answer, and the first bytes of the SHAKE256 answer for a read within its length. -/
def HashesAgree (H : Hashes Id) (f : QueryImpl HashSpec Id) (T : HashInput → ShakeOutput) : Prop :=
  (∀ x, H.keccak256 x = bytesLE 32 (f x)) ∧
    ∀ x length, length ≤ shakeBytes → H.shake256 x length = (bytesLE shakeBytes (T x)).take length

end leanSphincs.Spec
