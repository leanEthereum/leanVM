module

public import Statement.LeanXmss
public import Common.WithHash

/-!
# The hash inputs by name

`Statement/LeanXmss.lean` states leanXMSS's tweakable hash (`thInput`, `th`). The proofs name the
input `P || A || payload` of a tweakable hash at a hash domain's address.
-/

@[expose] public section

namespace LeanXmss

open HashSig

/-- The exact 22 address bytes of a hash domain. -/
def tweakBytes (domain : HashDomain) : HashInput :=
  addressBytes (hashDomainFields domain)

/-- The hash input `P || A || payload` of every tweakable hash call. -/
def tweakableHashInput (parameter : PublicParameter) (domain : HashDomain)
    (payload : HashInput) : HashInput :=
  littleEndianBytes 18 parameter ++ tweakBytes domain ++ payload

theorem thInput_hashDomainFields (parameter : PublicParameter) (domain : HashDomain)
    (payload : HashInput) :
    thInput parameter (hashDomainFields domain) payload =
      tweakableHashInput parameter domain payload := rfl

/-- The signer returned the forgery (`Common.SufCma.SignerReturnedForgery` at the requests'
messages). -/
abbrev SigningTranscript.Contains (log : OracleSpec.QueryLog SigningOracleSpecFields)
    (forgery : ForgeryFields) : Prop :=
  Common.SufCma.SignerReturnedForgery SigningRequest.message log forgery.message forgery.signature

end LeanXmss
