module

public import LeanCircuitFormal.Spec.Circuit
public import LeanCircuitFormal.Spec.Statement
public import LeanCircuit.Circuits.Xmss

/-!
# The end statements of leanCircuit's leaves

Each is a field of `Theorems`, proved in `LeanCircuitFormal.lean`.
-/

@[expose] public section

namespace LeanCircuitFormal

/-- **The leanXMSS leaf is sound**: a witness that satisfies the circuit the generator emits for
sixteen signatures, on a public input, holds sixteen leanXMSS claims and a signature verifying each
under Keccak-256, and the public input is their statement's digest. -/
def XmssLeafSound : Prop :=
  ∀ c, LeanCircuit.Circuits.Xmss.buildXmssCircuit 16 = .ok c →
    ∀ (publicInput : LeanVM.Protocol.Digest256) (w : Witness), Satisfied c publicInput w →
      ∃ claims : Fin 16 → HashSig.PublicKey × HashSig.Message × LeanXmss.Signature,
        (∀ i, LeanXmss.verifyWithKeccak (claims i).1 (claims i).2.1 (claims i).2.2 = true) ∧
        publicInput = xmssStatementDigest (List.ofFn fun i ↦ ((claims i).1, (claims i).2.1))

/-- **A leanXMSS leaf's statement digest binds its claims**: two claim lists with one digest are
one list, or the outer or the claim lists' preimages are a Keccak-256 collision. -/
def XmssStatementBinds : Prop :=
  ∀ claims claims' : List (HashSig.PublicKey × HashSig.Message),
    xmssStatementDigest claims = xmssStatementDigest claims' →
      claims = claims' ∨ Collides (xmssStatementPreimage claims) (xmssStatementPreimage claims') ∨
        Collides (xmssClaimListPreimage claims) (xmssClaimListPreimage claims')

/-- **The end theorems** of leanCircuit's leaves. -/
structure Theorems : Prop where
  xmssLeafSound : XmssLeafSound
  xmssStatementBinds : XmssStatementBinds

end LeanCircuitFormal

end
