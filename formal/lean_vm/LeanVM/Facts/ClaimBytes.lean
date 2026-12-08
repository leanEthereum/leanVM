/-
  LeanVM.Facts.ClaimBytes

  A claim's `96` bytes as its key's two `18`-byte values and its message's value, for both schemes.
-/

module

public import Statement.LeanVmGuest
public import Common.MessageValue
import Common.Codec

/-!
# A claim's bytes by value

The statement hashes a claim as its key's two values, each as the `32` bytes of its two cells, then
its message's `32` bytes (`claimBytes`). The guest holds a claim as six cells, the key's two values'
then the message's value's two halves (`claim_cells`, `crates/aggregation/src/statement.rs`):
`claimBytes_xmss`, `claimBytes_sphincs` restate the statement's bytes so (`claimBytesOf`).
-/

namespace LeanVM.Node

open HashSig

@[expose] public section

/-- A claim's `96` bytes: two `18`-byte values of its key, each with its cells' `14` zero bytes,
then its message's value's `32`. -/
def claimBytesOf (a b : BitVec 144) (value : BitVec 256) : List UInt8 :=
  valueCellBytes a ++ valueCellBytes b ++ littleEndianBytes 32 value

end

public section

/-- A leanXMSS claim's bytes: its key's parameter and root, its message's value. -/
theorem claimBytes_xmss (c : LeanXmssClaim) :
    claimBytes xmssClaimValues c =
      claimBytesOf c.1.fields.parameter c.1.fields.root c.2.value := by
  rw [claimBytes, ← Message.littleEndianBytes_value]
  rfl

/-- A leanSPHINCS claim's bytes: `PK.seed`, `PK.root`, its message's value. -/
theorem claimBytes_sphincs (c : LeanSphincsClaim) :
    claimBytes sphincsClaimValues c =
      claimBytesOf c.1.fields.publicSeed c.1.fields.root c.2.value := by
  rw [claimBytes, ← Message.littleEndianBytes_value]
  rfl

end
end LeanVM.Node
