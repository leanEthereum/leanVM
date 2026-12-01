module

public import LeanVM.Ram.Extractor.CompiledShared
public import LeanVM.Ram.Tables.SpongeStore
public import LeanVM.Protocol.Extraction.AS.Fast.Extract
import all Statement.LeanVmVerifier
public import LeanVM.Guest.WithHash

/-!
# The fast extractor's library for the store and Keccak, for `ram_compile`

What only the extractor's own chain compiles (`CompiledGraph` onwards) needs, over the shared
chain's library (`Ram/Extractor/Lib.lean`): the fast extractor on the store
(`AS/Fast/Extract.lean`), the store's encodings (`Ram/Tables/SpongeStore.lean`),
Keccak-f's round constants as a literal, the relation of `KECCAK`'s cells, and the bytes of
digests, words and the bytecode's version tag. The decoder's chain does not import this module.
-/

namespace LeanVM.Ram.Extractor

open LeanVM.Ram.Lang LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Whir.Sound
open LeanVM.Extraction.Fast LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/- The relation of `KECCAK`'s cells, through EthLib's Keccak-f (`Ram/Extractor/Rewrites.lean`). -/
ram_rewrite LeanVM.Ram.Extractor.decideKeccakCells

/- Keccak-f's round constants (EthLib's `RC`), a literal of the program. -/
ram_literal EthLib.Cryptography.Hash.Keccak.RC

/- The store of the sponge graph (`Ram/Tables/SpongeStore.lean`): its keys and records by their
constructors, a message as its array of bytes. -/
ram_enc EthLib.Cryptography.Sponge.MapGraph.Hits
ram_enc EthLib.Cryptography.Sponge.MapGraph.NodeData
ram_enc EthLib.Cryptography.Sponge.MapGraph.Key
ram_enc ByteArray

/-- A digest's bytes: its number (the machine encodes `Vector UInt8 32` as its little-endian
number). -/
theorem digestEquiv_eq_bytesOfFin (b : BitVec 256) :
    EthLib.Cryptography.Hash.Keccak.digestEquiv b =
      LeanVM.Ram.Lang.bytesOfFin (n := 32) ⟨b.toNat, b.isLt⟩ := by
  open EthLib.Cryptography.Hash.Keccak in
  apply Vector.ext
  intro k hk
  have hk' : k < 32 := hk
  open EthLib.Cryptography.Hash.Keccak in
  change (Lanes4.bytes ⟨laneOfBits b 0, laneOfBits b 1, laneOfBits b 2, laneOfBits b 3⟩)[k] =
    (LeanVM.Ram.Lang.bytesOfFin (n := 32) ⟨b.toNat, b.isLt⟩)[k]'hk'
  rw [LeanVM.Ram.Lang.bytesOfFin, Vector.getElem_ofFn]
  apply UInt8.toBitVec_inj.mp
  simp only [EthLib.Cryptography.Hash.Keccak.Lanes4.bytes]
  interval_cases k <;>
    (apply BitVec.eq_of_getLsbD_eq; intro j hj
     simp [EthLib.Cryptography.Hash.Keccak.laneOfBits, hj]
     first | omega | (rw [decide_eq_true (by omega), Bool.true_and]; congr 1; omega))

ram_rewrite digestEquiv_eq_bytesOfFin

/-- A word's bytes, least significant first: EthLib's list of them. -/
theorem kToBytes_eq (a : K) :
    K.toBytes a = EthLib.Cryptography.Hash.Keccak.Internal.bytesOfLane a.lane :=
  EthLib.Cryptography.Hash.Keccak.toList_toLEBytes a.lane

ram_rewrite kToBytes_eq

ram_rewrite LeanVM.Protocol.Compile.seedInput_eq

/-- Four lanes' bytes: the digest of their 256 bits. -/
theorem lanes4Bytes_eq (w : EthLib.Cryptography.Hash.Keccak.Lanes4) :
    EthLib.Cryptography.Hash.Keccak.Lanes4.bytes w =
      EthLib.Cryptography.Hash.Keccak.digestEquiv
        (EthLib.Cryptography.Hash.Keccak.lanesBits4 w.w0 w.w1 w.w2 w.w3) := by
  open EthLib.Cryptography.Hash.Keccak in
  show _ = lanes4BytesEquiv (lanes4Equiv.symm
    (lanesBits4Equiv.symm (lanesBits4Equiv (w.w0, w.w1, w.w2, w.w3))))
  rw [Equiv.symm_apply_apply]
  rfl

ram_rewrite lanes4Bytes_eq

/-- The version tag's bytes, `"leanvm-v1"`. -/
theorem versionTag_eq : versionTag = [108, 101, 97, 110, 118, 109, 45, 118, 49] := by
  unfold versionTag
  rw [String.toUTF8_eq_toByteArray, ← String.utf8Encode_toList]
  have hc : "leanvm-v1".toList = [Char.ofNat 108, Char.ofNat 101, Char.ofNat 97, Char.ofNat 110,
      Char.ofNat 118, Char.ofNat 109, Char.ofNat 45, Char.ofNat 118, Char.ofNat 49] := by
    simp
  rw [hc]
  simp [List.utf8Encode, String.utf8EncodeChar]
  have hb : ([108, 101, 97, 110, 118, 109, 45, 118, 49] : List UInt8).toByteArray =
      ⟨#[108, 101, 97, 110, 118, 109, 45, 118, 49]⟩ := by
    cases h : ([108, 101, 97, 110, 118, 109, 45, 118, 49] : List UInt8).toByteArray with
    | mk d => rw [← List.data_toByteArray, h]
  rw [hb]
  decide +kernel

ram_rewrite versionTag_eq

end

end LeanVM.Ram.Extractor
