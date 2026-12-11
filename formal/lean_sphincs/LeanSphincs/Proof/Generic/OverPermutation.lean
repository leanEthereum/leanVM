module

public import LeanSphincs.Model.SignatureScheme
public import LeanSphincs.Proof.Generic.SignedMessage
public import LeanSphincs.Proof.Generic.DigestBytes
@[expose] public section

/-!
# The scheme over the random permutation

`rpmScheme`: the algorithms of `Proof/Generic/Definitions.lean` run over the model's oracles, every
Keccak-256 call computed as Keccak-256 over `π` and every SHAKE256 call as SHAKE256 over `π` read to
the length of the call, the bytes read as little-endian numbers.
-/

open OracleComp OracleSpec ENNReal leanSphincs.Model leanSphincs.Transfer

namespace leanSphincs.Rpm

variable [Params]

/-- How a Keccak-256 digest is read: as a little-endian number, so that its first `n` bytes are the
low `8 n` bits. -/
def keccakReading : DigestBytes ≃ HashOutput := digestBytesEquivBitVec

/-- How the bytes read from SHAKE256 are read: as a little-endian number, byte `i` in bits
`8 i … 8 i + 7`. -/
def shakeReading (bytes : List UInt8) : ShakeOutput :=
  BitVec.ofNat shakeOutputBits (bytes.foldr (fun b acc ↦ b.toNat + 256 * acc) 0)

/-- A Keccak-256 call `x` of the algorithms, in the model: Keccak-256 over `π`
(`⌊|x| / 136⌋ + 1` calls of `π`). -/
instance keccakOverPermutation : HasQuery HashSpec (OracleComp RandomPermutationOracles) where
  query x := keccakReading <$> keccak256OverPermutation x

/-- A SHAKE256 call `(x, read)` of the algorithms, in the model: SHAKE256 over `π` read to
`read.bytes` bytes (`⌊(read.bytes - 1) / 136⌋` more calls). -/
instance shakeOverPermutation : HasQuery ShakeCallSpec (OracleComp RandomPermutationOracles) where
  query := fun (x, read) ↦
    (fun bytes ↦ shakeReading bytes.toList) <$> shake256OverPermutation x read.bytes

/-- leanSPHINCS over the random permutation: the uniform seed, key generation, the deterministic
signer and the verifier with their hash calls computed over `π`. -/
noncomputable def rpmScheme :
    SignatureScheme MasterSeed PublicKey Seeded.SecretKey Message Signature where
  sampleSeed := sampleMasterSeed
  generateKeys seed := Seeded.keygenFromSeed seed
  sign secretKey message := Seeded.sign secretKey message
  verify publicKey message signature := Concrete.verify publicKey message signature

end leanSphincs.Rpm
