/-
  LeanVM.Facts.ClaimBytes

  A claim's `64` bytes as its key's two `16`-byte fields and its message's value, for both schemes.
-/

module

public import Statement.LeanVmGuest
public import Common.MessageValue
import LeanXmss.Codec
import Sphincs.Codec

/-!
# A claim's bytes in halves

The statement hashes a claim as its key's 32 bytes, then its message's 32 (`claimBytes`). The
guest holds a claim as four cells, the key's two fields then the message's value's two halves
(`claim_cells`, `crates/aggregation/src/statement.rs`): `claimBytes_xmss`, `claimBytes_sphincs`
restate the statement's bytes so (`claimBytesOf`).
-/

namespace LeanVM.Node

open HashSig

@[expose] public section

/-- A claim's `64` bytes: two `16`-byte fields of its key, then its message's value's `32`. -/
def claimBytesOf (a b : BitVec 128) (value : BitVec 256) : List UInt8 :=
  littleEndianBytes 16 a ++ littleEndianBytes 16 b ++ littleEndianBytes 32 value

end

public section

/-- A leanXMSS claim's bytes: its key's root and parameter, its message's value. -/
theorem claimBytes_xmss (c : LeanXmssClaim) :
    claimBytes LeanXmss.PublicKey.bytes c =
      claimBytesOf c.1.fields.root c.1.fields.parameter c.2.value := by
  rw [claimBytes, ← Message.littleEndianBytes_value, ← LeanXmss.PublicKey.fields_toBytes]
  rfl

/-- A leanSPHINCS claim's bytes: `PK.seed`, `PK.root`, its message's value. -/
theorem claimBytes_sphincs (c : LeanSphincsClaim) :
    claimBytes Sphincs.PublicKey.bytes c =
      claimBytesOf c.1.fields.publicSeed c.1.fields.root c.2.value := by
  rw [claimBytes, ← Message.littleEndianBytes_value, ← Sphincs.PublicKey.fields_toBytes]
  rfl

end
end LeanVM.Node
