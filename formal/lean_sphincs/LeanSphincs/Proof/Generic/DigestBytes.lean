module

public import LeanSphincs.Scheme.Shake

@[expose] public section

/-!
# Keccak-256 and SHAKE256 over `π`, and a digest as bytes

`Keccak.Digest256` is four 64-bit words; `Digest256.toBytes` gives its 32 bytes, and
`digestBytesEquivBitVec` reads them as a little-endian number. `keccak256OverPermutation` and
`shake256OverPermutation` are the two sponges with the model's `π` as their permutation.
-/

open OracleComp OracleSpec

namespace leanSphincs.Transfer

/-- A 32-byte Keccak-256 digest. -/
abbrev DigestBytes := Vector UInt8 32

end leanSphincs.Transfer

namespace leanSphincs.Keccak

/-- The 32 bytes of a digest. -/
def Digest256.toBytes (digest : Digest256) : Vector UInt8 32 :=
  ⟨(digestBytes digest).toArray, by
    obtain ⟨⟨l⟩, hl⟩ := digest
    match l, hl with
    | [_, _, _, _], _ => rfl⟩

end leanSphincs.Keccak

namespace leanSphincs.Transfer

open Model Keccak

/-- Keccak-256 over `π`: `⌊n / 136⌋ + 1` calls of `π` for `n` bytes. -/
def keccak256OverPermutation (m : List UInt8) : OracleComp RandomPermutationOracles DigestBytes :=
  Digest256.toBytes <$> keccak256With queryPermutation m

/-- SHAKE256 over `π`, read to `outputBytes` bytes: `⌊n / 136⌋ + 1` calls of `π` for `n` bytes and
`⌊(outputBytes - 1) / 136⌋` more. -/
def shake256OverPermutation (m : List UInt8) (outputBytes : ℕ) :
    OracleComp RandomPermutationOracles (Vector UInt8 outputBytes) :=
  shake256With queryPermutation m outputBytes

/-- A byte as its residue modulo `256`. -/
def uInt8EquivFin : UInt8 ≃ Fin 256 where
  toFun b := b.toFin
  invFun f := UInt8.ofFin f
  left_inv _ := rfl
  right_inv _ := rfl

/-- The digest bytes as a bit vector, little-endian: byte `i` is bits `8 i … 8 i + 7`. -/
def digestBytesEquivBitVec : DigestBytes ≃ BitVec 256 :=
  (arrayVectorEquivFin UInt8 32).trans <|
    (Equiv.arrowCongr (Equiv.refl _) uInt8EquivFin).trans <|
      finFunctionFinEquiv.trans <| (finCongr (show 256 ^ 32 = 2 ^ 256 by norm_num)).trans
        ⟨BitVec.ofFin, BitVec.toFin, fun _ ↦ rfl, fun _ ↦ rfl⟩

end leanSphincs.Transfer

end
