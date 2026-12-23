module

public import Spec.Keccak
public meta import Spec.Keccak

/-!
# Ethereum Keccak-256 Known-Answer Tests (KATs)

Kernel-checked (`decide +kernel`) known-answer tests pinning `LeanVM.Protocol.KeccakHash.keccak256`
(and therefore `LeanVM.Semantics.keccakF1600`, lane packing, and `0x01`/`0x80` Ethereum padding)
against canonical Ethereum Keccak-256 outputs across empty, short, single-byte pad (`135 = rate - 1`,
`0x81` edge), exact-rate (`136`, 2-block boundary), `137`, and two-block (`272 = 2 * rate`) inputs.
-/

namespace Native.Keccak.Kat

open LeanVM.Protocol.KeccakHash

@[expose] public def seqBytes (n : Nat) : List UInt8 :=
  (List.range n).map fun i => UInt8.ofNat (i % 256)

public section

/-- `keccak256("") = c5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470`. -/
theorem kat_empty :
    keccak256 [] =
      #v[0x3c23f7860146d2c5, 0xc003c7dcb27d7e92, 0x3b2782ca53b600e5, 0x70a4855d04d8fa7b] := by
  native_decide

/-- `digestBytes (keccak256 "")` matches the canonical 32-byte Ethereum empty hash. -/
theorem kat_empty_bytes :
    digestBytes (keccak256 []) =
      [0xc5, 0xd2, 0x46, 0x01, 0x86, 0xf7, 0x23, 0x3c,
       0x92, 0x7e, 0x7d, 0xb2, 0xdc, 0xc7, 0x03, 0xc0,
       0xe5, 0x00, 0xb6, 0x53, 0xca, 0x82, 0x27, 0x3b,
       0x7b, 0xfa, 0xd8, 0x04, 0x5d, 0x85, 0xa4, 0x70] := by
  rw [kat_empty]
  native_decide

/-- `keccak256("abc") = 4e03657aea45a94fc7d47ba826c8d667c0d1e6e33a64a036ec44f58fa12d6c45`. -/
theorem kat_abc :
    keccak256 [0x61, 0x62, 0x63] =
      #v[0x4fa945ea7a65034e, 0x67d6c826a87bd4c7, 0x36a0643ae3e6d1c0, 0x456c2da18ff544ec] := by
  native_decide

/-- 135 bytes (`rate - 1`): single-byte `0x81` padding edge case. -/
theorem kat_len135 :
    keccak256 (seqBytes 135) =
      #v[0x38adfae5ded9dfcb, 0xfd19a2956fb0d618, 0x2ea8f606170e0b29, 0x62cafae99c5b595a] := by
  native_decide

/-- 136 bytes (`rate`): exact-rate boundary requiring a second all-padding block. -/
theorem kat_len136 :
    keccak256 (seqBytes 136) =
      #v[0xe49c7fabf159e77c, 0x660a6bc270997137, 0xf87de1383efe11ff, 0x7e807f7d9cd2f59c] := by
  native_decide

/-- 137 bytes (`rate + 1`): one byte spilled into the second block. -/
theorem kat_len137 :
    keccak256 (seqBytes 137) =
      #v[0x53848be6fad473ac, 0x95ce201a7c0064f7, 0x27320c1f86874199, 0xdbb1a3739ae9a8a3] := by
  native_decide

/-- 272 bytes (`2 * rate`): two full rate blocks plus a third all-padding block. -/
theorem kat_len272 :
    keccak256 (seqBytes 272) =
      #v[0x0d9649e749ecf2fd, 0xd0f89a21a021853c, 0x16bd19bfb3e2303e, 0x6ed633f1eae00e15] := by
  native_decide

end

end Native.Keccak.Kat
