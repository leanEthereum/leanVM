module

public import Statement.LeanXmss
public import Common.KeccakSponge

open EthLib.Cryptography.Hash.Keccak (State keccakF)

/-!
# leanXMSS's hash is leanVM's Keccak-256

leanXMSS's hash, EthLib's sponge on lanes over `π` (`LeanXmss.xmssHash`), is leanVM's Keccak-256 of
the lanes' bytes (`xmssHash_eq_keccak256With`), and over Keccak-f[1600] the guest's
(`xmssHash_keccakF1600`).
-/

@[expose] public section

namespace LeanVM.Guest.KeccakEthLib

open LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanXmss (xmssHash)

/-- leanXMSS's hash over `π` is leanVM's Keccak-256 over `π` of the lanes' bytes. -/
theorem xmssHash_eq_keccak256With {m : Type → Type} [Monad m] [LawfulMonad m]
    (π : State → m State) (lanes : Array UInt64) :
    EthLib.Cryptography.Hash.Keccak.Lanes4.bytes <$> xmssHash π lanes =
      Digest256.toBytes <$> keccak256With π (EthLib.Cryptography.Hash.Keccak.lanesBytes lanes) := by
  exact (EthLib.Cryptography.Hash.Keccak.keccak256LanesWith_lanesBytes _ lanes).trans
    (keccak256With_eq_ethLib π _).symm

/-- **leanXMSS's hash over Keccak-f[1600] is the guest's Keccak-256** of the lanes' bytes. -/
theorem xmssHash_keccakF1600 (lanes : Array UInt64) :
    (Id.run (xmssHash (m := Id) keccakF lanes)).bytes =
      (keccak256 (EthLib.Cryptography.Hash.Keccak.lanesBytes lanes)).toBytes := by
  exact xmssHash_eq_keccak256With (m := Id) keccakF lanes

end LeanVM.Guest.KeccakEthLib

end
