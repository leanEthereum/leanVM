module

public import Common.KeccakSingleBlock
public import Common.PermutationCompletion
public import Statement.LeanXmss
import Common.Codec

/-!
# Permutation outputs at the scheme-seed derivations

Of a derivation input, 48 bytes encode its public prefix, then 32 encode the hidden seed.
Its remaining bytes describe public data. The public parameter derived from the first address
selects the addresses that supply the chain starts and randomizer bases.
-/

public section
namespace LeanXmss.DerivationTable

open HashSig HashSig.OverPermutation LeanVM.Semantics Rpm.PermutationCompletion

private theorem prefix_length (p : LeanXmss.PublicParameter) (f : TweakFields) :
    (paddedDigest p ++ addressBytes f).length = 48 := by
  simp [paddedDigest, littleEndianBytes, addressBytes]

/-- The 144-bit values returned by the parameter, one-time chain and randomizer derivations.
A repeated request looks up the same randomizer. -/
structure Values where
  parameter : LeanXmss.PublicParameter
  chain : LeafIndex → ChainIndex → LeanXmss.Digest
  randomizer : LeafIndex → Message → LeanXmss.Randomizer

private def read (π : Equiv.Perm KeccakState) (p : LeanXmss.PublicParameter) (f : TweakFields)
    (s : HashOutput) (u : HashInput) : LeanXmss.Digest :=
  (stateOutput (π (blockState (thInput p f (littleEndianBytes 32 s ++ u))))).extractLsb' 0 144

private def rangeBytes : HashInput :=
  littleEndianBytes 4 (BitVec.ofNat 32 0) ++ littleEndianBytes 4 (BitVec.ofNat 32 (lifetime-1))

/-- Evaluate all three honest derivations against one permutation, with addresses taken from
the byte specification and prefixed by the resulting public parameter. -/
def values (π : Equiv.Perm KeccakState) (s : HashOutput) : Values :=
  let p := read π 0 (keygenDomainFields .parameter) s rangeBytes
  ⟨p, fun k i ↦ read π p (keygenDomainFields (.oneTimeChain k i)) s [],
    fun k m ↦ read π p (tweakFields 7 0 0 k) s m.bytes.toList⟩

section
attribute [local irreducible] blockState stateOutput thInput littleEndianBytes keygenDomainFields tweakFields
/-- Byte-level formula for the parameter and both request-indexed derivations. -/
theorem values_blocks (π : Equiv.Perm KeccakState) (s : HashOutput) :
    values π s =
      let get := fun (p : LeanXmss.PublicParameter) (f : TweakFields) (u : HashInput) ↦ (stateOutput (π (blockState
        (thInput p f (littleEndianBytes 32 s ++ u))))).extractLsb' 0 144
      let p := get 0 (keygenDomainFields .parameter)
        (littleEndianBytes 4 (BitVec.ofNat 32 0) ++ littleEndianBytes 4 (BitVec.ofNat 32 (lifetime-1)))
      ⟨p, fun k i ↦ get p (keygenDomainFields (.oneTimeChain k i)) [],
        fun k m ↦ get p (tweakFields 7 0 0 k) m.bytes.toList⟩ := by
  simp only [values, read, rangeBytes]
end

private theorem read_spec (π : Equiv.Perm KeccakState) (p : LeanXmss.PublicParameter)
    (f : TweakFields) (s : HashOutput) (u : HashInput) (hu : u.length < 56) :
    th (m := Id) π p f (littleEndianBytes 32 s ++ u) = read π p f s u := by
  have hlen : (thInput p f (littleEndianBytes 32 s ++ u)).length < 136 := by
    simp only [thInput, List.length_append, length_littleEndianBytes,
      show (paddedDigest p).length + (addressBytes f).length = 48 from
        (List.length_append ..).symm.trans (prefix_length p f)]
    omega
  rw [th, keccakHash_of_lt _ _ hlen]
  rfl

theorem parameter_spec (π : Equiv.Perm KeccakState) (s : HashOutput) :
    KeyGenerationAndSigning.publicParameterOf (m := Id) π s = (values π s).parameter := by
  simpa only [KeyGenerationAndSigning.publicParameterOf, List.append_assoc, values, rangeBytes]
    using read_spec π 0 (keygenDomainFields .parameter) s rangeBytes (by simp [rangeBytes, littleEndianBytes])

theorem chain_spec (π : Equiv.Perm KeccakState) (s : HashOutput) (k : LeafIndex) (i : ChainIndex) :
    th (m := Id) π (values π s).parameter (keygenDomainFields (.oneTimeChain k i))
        (littleEndianBytes 32 s) = (values π s).chain k i := by
  simpa only [List.append_nil, values] using read_spec π (values π s).parameter
    (keygenDomainFields (.oneTimeChain k i)) s [] (by decide)

theorem randomizer_spec (π : Equiv.Perm KeccakState) (s : HashOutput) (k : LeafIndex) (m : Message) :
    th (m := Id) π (values π s).parameter (tweakFields 7 0 0 k)
        (littleEndianBytes 32 s ++ m.bytes.toList) = (values π s).randomizer k m :=
  read_spec π _ _ s m.bytes.toList (by simp)

end LeanXmss.DerivationTable
