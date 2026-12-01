module

public import Common.EthLibSufCma
public import Statement.LeanXmss
public import EthLib.Cryptography.Proofs.Xmss.Unforgeability.Stateless
import EthLib.Cryptography.Proofs.Xmss.Correctness

open EthLib.Cryptography.Hash.Keccak (State keccakF)

/-!
# leanXMSS in the random-permutation model

The statement's leanXMSS is EthLib's, and so is its model. With the stateless signer, an adversary
making at most `q` own calls of a random permutation of EthLib's Keccak state and at most `2^32`
requests forges with probability at most `(q + 319) · 2^-127`
(`EthLib.Cryptography.Xmss.Unforgeability.stronglyUnforgeable_randomPermutationModel_stateless`).
The statement's scheme runs EthLib's algorithms, a request read as EthLib's (`runsEthLib`), so the
bound is the statement's, and `319 ≤ 2^10`.
-/

@[expose] public section

open OracleComp OracleSpec ENNReal Common Common.SufCma
open EthLib.Cryptography

namespace XmssSecurity

/-- **The statement's leanXMSS runs EthLib's with the stateless signer**: one key generation, one
signer and one verifier, a request read as EthLib's of the same leaf index and message. -/
theorem runsEthLib :
    EthLibGame.RunsEthLib Xmss.Unforgeability.schemeRpmStateless
      LeanXmss.RandomPermutationModel.sufCmaScheme
      (fun request => ⟨request.leafIndex, request.message⟩)
      (fun forgery => ⟨forgery.message, forgery.signature⟩) where
  keyGen := rfl
  sign secretKey := ⟨fun request => (fun result => result.1.toOption) <$>
      Xmss.signWith (Hash.Keccak.keccak256LanesWith (LazyPermutation.forward (A := State)))
        secretKey request.leafIndex request.message,
    fun _ => by simp only [Xmss.Unforgeability.schemeRpmStateless, Functor.map_map],
    fun _ => rfl⟩
  verify _ _ := rfl
  winningCondition log forgery := by
    refine decide_eq_decide.mpr ?_
    simp [EthLibGame.relabelLog, Xmss.Unforgeability.schemeRpmStateless,
      Xmss.Unforgeability.schemeRpm, Xmss.Unforgeability.scheme, Xmss.Unforgeability.Valid,
      SufCma.Returned, SignerReturnedForgery, LeanXmss.SigningTranscript.NoLeafIndexReused,
      Function.comp_def]

/-- **leanXMSS is strongly unforgeable in the random-permutation model**
(`LeanXmss.RandomPermutationModel.LeanXmssStronglyUnforgeable`). -/
theorem leanXmss_rpm_security : LeanXmss.RandomPermutationModel.LeanXmssStronglyUnforgeable :=
  EthLibGame.stronglyUnforgeable_of_ethLib runsEthLib
    Xmss.Unforgeability.stronglyUnforgeable_randomPermutationModel_stateless
    (by norm_num [LeanXmss.RandomPermutationModel.securitySlack])

/-- The hash `verifyWithKeccak` runs: EthLib's leanXMSS hash over Keccak-f[1600], in `Id`. -/
abbrev deployedXmssHash : Array UInt64 → EthLib.Cryptography.Hash.Keccak.Lanes4 :=
  fun lanes ↦ Id.run (LeanXmss.xmssHash (m := Id) keccakF lanes)

/-- **The statement's verifier accepts honest signatures**: a signature that the signer makes with
the key of key generation, both over Keccak-f[1600], verifies under the public key. So the bound
above is about a scheme whose verifier accepts every signature its signer returns (correctness). -/
theorem verifyWithKeccak_of_signWith {seed : EthLib.Cryptography.Xmss.Seed}
    {idx : EthLib.Cryptography.Xmss.LeafIndex} {message : EthLib.Cryptography.Xmss.Message}
    {signature : EthLib.Cryptography.Xmss.Signature}
    (hsign : (EthLib.Cryptography.Xmss.signWith
      (EthLib.Cryptography.HashSig.pureHash deployedXmssHash)
      (EthLib.Cryptography.Xmss.keyGenWith (EthLib.Cryptography.HashSig.pureHash deployedXmssHash)
        seed).run.2 idx message).run.1 = .ok signature) :
    LeanXmss.verifyWithKeccak
      (EthLib.Cryptography.Xmss.keyGenWith (EthLib.Cryptography.HashSig.pureHash deployedXmssHash)
        seed).run.1 message signature = true :=
  EthLib.Cryptography.Xmss.verifyWith_keyGenWith_signWith .keyGen hsign

end XmssSecurity

end
