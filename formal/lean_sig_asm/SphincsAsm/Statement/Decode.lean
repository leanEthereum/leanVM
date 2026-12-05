module

public import Statement.LeanSphincs
public import Native.Sphincs.Layout

/-!
# Canonical wire-byte decoder statements for leanSPHINCS

Pure statement-level declarations for canonical byte decoding and injectivity on fixed-length
leanSPHINCS public keys (32 B), messages (32 B), and signatures (7740 B). Imports no proofs
and no `Kraken` modules.
-/

@[expose] public section

namespace SphincsAsm.Statement

/-- Canonical byte length of a leanSPHINCS public key (`PK.seed || PK.root`). -/
abbrev pkSize : Nat := 32

/-- Canonical byte length of a leanSPHINCS message. -/
abbrev msgSize : Nat := 32

/-- Canonical byte length of a leanSPHINCS signature. -/
abbrev sigSize : Nat := 7740

/-- Canonical 32-byte public-key decoding is injective. -/
def DecodePkInj : Prop :=
  ∀ a b : List UInt8, a.length = pkSize → b.length = pkSize →
    Native.SphincsVerifier.decodePk a = Native.SphincsVerifier.decodePk b → a = b

/-- Canonical 32-byte message decoding is injective. -/
def DecodeMsgInj : Prop :=
  ∀ a b : List UInt8, a.length = msgSize → b.length = msgSize →
    Native.SphincsVerifier.decodeMsg a = Native.SphincsVerifier.decodeMsg b → a = b

/-- Canonical 7740-byte signature decoding is injective. -/
def DecodeSigInj : Prop :=
  ∀ a b : List UInt8, a.length = sigSize → b.length = sigSize →
    Native.SphincsVerifier.decodeSig a = Native.SphincsVerifier.decodeSig b → a = b

/-- Canonical 32-byte public-key encoding round-trips through `decodePk`. -/
def DecodePkEncodePk : Prop :=
  ∀ pk : _root_.Sphincs.PublicKey,
    Native.SphincsVerifier.decodePk (Native.SphincsVerifier.encodePk pk).toList = pk

/-- Canonical 32-byte message encoding round-trips through `decodeMsg`. -/
def DecodeMsgEncodeMsg : Prop :=
  ∀ msg : HashSig.Message,
    Native.SphincsVerifier.decodeMsg (Native.SphincsVerifier.encodeMsg msg).toList = msg

/-- Canonical 7740-byte signature encoding round-trips through `decodeSig`. -/
def DecodeSigEncodeSig : Prop :=
  ∀ sig : _root_.Sphincs.Signature,
    Native.SphincsVerifier.decodeSig (Native.SphincsVerifier.encodeSig sig).toList = sig

/-- **Canonical wire-byte decoder injectivity and round-trip theorems** for leanSPHINCS. -/
structure DecodeTheorems : Prop where
  decodePkInj : DecodePkInj
  decodeMsgInj : DecodeMsgInj
  decodeSigInj : DecodeSigInj
  decodePkEncodePk : DecodePkEncodePk
  decodeMsgEncodeMsg : DecodeMsgEncodeMsg
  decodeSigEncodeSig : DecodeSigEncodeSig

end SphincsAsm.Statement

end
