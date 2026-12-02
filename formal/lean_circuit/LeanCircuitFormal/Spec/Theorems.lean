module

public import LeanCircuitFormal.Spec.Circuit
public import LeanCircuitFormal.Spec.Statement
public import LeanCircuitFormal.Spec.Protocol
public import LeanCircuit.Circuits.Xmss
public import LeanCircuit.Circuits.Sphincs
public import LeanCircuit.Circuits.FixedDa

/-!
# The end statements of leanCircuit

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

/-- **The fixed-key LeanDA leaf is sound**: a witness that satisfies `buildFixedDaCircuit`, on a
public input, holds `1 ≤ r ≤ 32` blob rows and a membership challenge `z` passing
`LeanDa.membershipCheck z cells`, and the public input is the statement digest of
`(LeanDa.commitCells keccakF1600 cells, z)`. -/
def FixedDaLeafSound : Prop :=
  ∀ c, LeanCircuit.Circuits.FixedDa.buildFixedDaCircuit = .ok c →
    ∀ (publicInput : LeanVM.Protocol.Digest256) (w : Witness), Satisfied c publicInput w →
      ∃ (r : ℕ) (_ : 1 ≤ r) (_ : r ≤ LeanDa.maxRows)
        (cells : Fin (r * LeanDa.cellsPerRow) → LeanDa.Cell) (z : LeanVM.Parameters.E),
        LeanDa.membershipCheck z cells = true ∧
        publicInput = daStatementDigest (LeanDa.commitCells LeanVM.Semantics.keccakF1600 cells) z

/-- **A LeanDA leaf's statement digest binds its commitment and challenge**: two pairs with one
digest are equal, or the outer or the DA claim's preimages are a Keccak-256 collision. -/
def FixedDaStatementBinds : Prop :=
  ∀ (c c' : LeanVM.Protocol.Digest256) (z z' : LeanVM.Parameters.E),
    daStatementDigest c z = daStatementDigest c' z' →
      (c = c' ∧ z = z') ∨
        Collides (daStatementPreimage c z) (daStatementPreimage c' z') ∨
        Collides (daClaimPreimage c z) (daClaimPreimage c' z')

/-- **The leanSPHINCS leaf is sound**: a witness that satisfies the circuit the generator emits for
four signatures, on a public input, holds four leanSPHINCS claims and a signature verifying each
under Keccak-256, and the public input is their statement's digest. -/
def SphincsLeafSound : Prop :=
  ∀ c, LeanCircuit.Circuits.Sphincs.buildSphincsCircuit 4 = .ok c →
    ∀ (publicInput : LeanVM.Protocol.Digest256) (w : Witness), Satisfied c publicInput w →
      ∃ claims : Fin 4 → Sphincs.PublicKey × HashSig.Message × Sphincs.Signature,
        (∀ i, Sphincs.verifyWithKeccak (claims i).1 (claims i).2.1 (claims i).2.2 = true) ∧
        publicInput = sphincsStatementDigest (List.ofFn fun i ↦ ((claims i).1, (claims i).2.1))

/-- **A leanSPHINCS leaf's statement digest binds its claims**: two claim lists with one digest are
one list, or the outer or the claim lists' preimages are a Keccak-256 collision. -/
def SphincsStatementBinds : Prop :=
  ∀ claims claims' : List (Sphincs.PublicKey × HashSig.Message),
    sphincsStatementDigest claims = sphincsStatementDigest claims' →
      claims = claims' ∨ Collides (sphincsStatementPreimage claims) (sphincsStatementPreimage claims') ∨
        Collides (sphincsClaimListPreimage claims) (sphincsClaimListPreimage claims')

/-- **The end theorems** of leanCircuit: its leaves and the circuit SNARK protocol. -/
structure Theorems : Prop where
  xmssLeafSound : XmssLeafSound
  xmssStatementBinds : XmssStatementBinds
  fixedDaLeafSound : FixedDaLeafSound
  fixedDaStatementBinds : FixedDaStatementBinds
  sphincsLeafSound : SphincsLeafSound
  sphincsStatementBinds : SphincsStatementBinds
  circuitIvKnowledgeSoundness : CircuitIvKnowledgeSoundness
  circuitKnowledgeSoundness : CircuitKnowledgeSoundness
  circuitIvCompleteness : CircuitIvCompleteness
  circuitCompleteness : CircuitCompleteness
  circuitMsgErrBound : CircuitMsgErrBound

end LeanCircuitFormal

end
