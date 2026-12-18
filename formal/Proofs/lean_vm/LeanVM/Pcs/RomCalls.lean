module

public import Spec.Schemes.LeanPcsVerifier
public import LeanVM.Protocol.WithHash

/-!
# The calls of leanPCS in the random-oracle model

leanPCS's verifier and honest prover hash with SHAKE256-320 (the Merkle trees and the seed) and
with Keccak-256 (the out-of-domain point), and permute the sponge. Both hashes are the sponge over
one permutation, with the suffix bytes `0x1F` and `0x01` of their paddings. In the random-oracle
steps of the proofs they are one lazily sampled function from byte strings to 320-bit digests, the
suffix byte kept as the last byte of the input (`callShake`, `callKeccak`), beside the permutation
(`callPermutation`): the calls `PcsCalls`. Keccak-256 is the first 256 bits of its answer.

It is leanVM's `KeccakCalls` (`LeanVM.Protocol.WithHash`) with a digest of five words.
-/

@[expose] public section

namespace LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open OracleComp OracleSpec

/-- The suffix byte of SHAKE256's padding, the last byte of a SHAKE256-320 input of the hash
oracle. -/
def shakeTag : UInt8 := 0x1F

/-- The suffix byte of Keccak-256's padding, the last byte of a Keccak-256 input of the hash
oracle. -/
def keccakTag : UInt8 := 0x01

/-- leanPCS's calls: the hash, a function from byte strings (a message, then its suffix byte) to
320-bit digests (queries `.inl x`), and Keccak-f[1600] (queries `.inr s`). -/
abbrev PcsCalls : OracleSpec (Bytes ⊕ KeccakState) :=
  (Bytes →ₒ Digest320) + (KeccakState →ₒ KeccakState)

/-- A call to the hash oracle on an input with its suffix byte. -/
def callHash (x : Bytes) : OracleComp PcsCalls Digest320 := liftM (PcsCalls.query (.inl x))

/-- A call to SHAKE256-320. -/
def callShake (x : Bytes) : OracleComp PcsCalls Digest320 := callHash (x ++ [shakeTag])

/-- The first 256 bits of a 320-bit digest. -/
def truncate256 (digest : Digest320) : Digest256 :=
  #v[digest[0], digest[1], digest[2], digest[3]]

/-- A call to Keccak-256: the first 256 bits of the hash oracle's answer. -/
def callKeccak (x : Bytes) : OracleComp PcsCalls Digest256 :=
  truncate256 <$> callHash (x ++ [keccakTag])

/-- A call to the permutation. -/
def callPermutation (s : KeccakState) : OracleComp PcsCalls KeccakState :=
  liftM (PcsCalls.query (.inr s))

end LeanPcs

end
