module

public import Statement.SufCma
public import EthLib.Cryptography.Hash.Keccak
public import EthLib.Cryptography.Hash.Keccak.Lanes
public import EthLib.Cryptography.Hash.Keccak.Rounds
public import EthLib.Cryptography.Hash.Keccak.State
public import EthLib.Cryptography.Hash.Keccak.Steps

/-!
# Hash-based signatures

What leanXMSS and leanSPHINCS, both EthLib's (`LeanXmss.lean`, `LeanSphincs.lean`), share in the
statement: a claim's 256-bit message, a bit vector's little-endian bytes, and the uniform 256-bit
seed their key seeds are read from.
-/

@[expose] public section

open OracleComp OracleSpec ENNReal

namespace HashSig

/-- The key's secret seed `S_0`, `256` bits. -/
abbrev MasterSeed := BitVec 256
/-- A message to sign, `256` bits. -/
abbrev Message := BitVec 256

/-- Serialize a bit vector into a fixed number of bytes, least significant byte first. -/
def littleEndianBytes (byteCount : Nat) (value : BitVec (8 * byteCount)) : List UInt8 :=
  List.ofFn fun index : Fin byteCount =>
    UInt8.ofBitVec (value.extractLsb' (8 * index.val) 8)

/-- **The key's seed `S_0`**, sampled uniformly. -/
noncomputable def sampleMasterSeed : ProbComp MasterSeed :=
  letI := SampleableType.ofFintype MasterSeed
  $ᵗ MasterSeed

end HashSig
