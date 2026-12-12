module

public import LeanSphincs.Proof.Generic.Definitions

@[expose] public section

/-!
# Signed messages and signing transcripts

A signed message, the signing oracle, and the two conditions on its transcript that make a verifying forgery
a win: at most `signatureLimit` requests, and no answer that is the forgery.
-/

open OracleComp OracleSpec

namespace leanSphincs

variable [Params]

/-- A message with a signature. -/
structure SignedMessage where
  message : Message
  signature : Signature
deriving DecidableEq

/-- The signing oracle: a message, answered by a signature or `none` (the signer failed). -/
abbrev SigningSpec := Message →ₒ Option Signature

namespace SigningTranscript

/-- The adversary asked for at most `signatureLimit` signatures. -/
def Valid (log : QueryLog SigningSpec) : Prop := log.length ≤ signatureLimit

instance (log : QueryLog SigningSpec) : Decidable (Valid log) :=
  inferInstanceAs (Decidable (log.length ≤ signatureLimit))

/-- The transcript holds the forgery: its message, answered with its signature. -/
def Contains (log : QueryLog SigningSpec) (forgery : SignedMessage) : Prop :=
  ∃ entry ∈ log, entry.1 = forgery.message ∧ entry.2 = some forgery.signature

instance (log : QueryLog SigningSpec) (forgery : SignedMessage) : Decidable (Contains log forgery) :=
  inferInstanceAs
    (Decidable (∃ entry ∈ log, entry.1 = forgery.message ∧ entry.2 = some forgery.signature))

end SigningTranscript

end leanSphincs
