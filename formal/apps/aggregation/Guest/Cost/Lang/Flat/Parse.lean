module

public import Zkvm.Cost.Lang.Flat.Parse
public import Guest.Cost.Lang
import Zkvm.Facts.Encode
import Guest.Facts.Encode

/-!
# Parsers of a decoding's flat encoding

`Parse` instances (`Zkvm/Cost/Lang/Flat/Parse.lean`) for every type a decoding encodes;
`CostMachine.encode_decoding_injective` follows from their round trip.
-/

namespace LeanVM.Ram.Lang

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol Common.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Node Parse

/-! ## The decoding's types -/

@[expose] public section

/-- A message: its bytes. -/
def parseMessage : Array ℕ → ℕ → Option (HashSig.Message × ℕ) :=
  via HashSig.Message.bytes HashSig.Message.mk

instance : Parse HashSig.Message where
  parse := parseMessage
  parse_encode := via_encode _ _ (fun _ ↦ rfl) fun _ ↦ rfl

/-- A leanXMSS public key: its bytes. -/
def parseXmssPublicKey : Array ℕ → ℕ → Option (LeanXmss.PublicKey × ℕ) :=
  via LeanXmss.PublicKey.bytes LeanXmss.PublicKey.mk

instance : Parse LeanXmss.PublicKey where
  parse := parseXmssPublicKey
  parse_encode := via_encode _ _ (fun _ ↦ rfl) fun _ ↦ rfl

/-- A leanSPHINCS public key: its bytes. -/
def parseSphincsPublicKey : Array ℕ → ℕ → Option (Sphincs.PublicKey × ℕ) :=
  via Sphincs.PublicKey.bytes Sphincs.PublicKey.mk

instance : Parse Sphincs.PublicKey where
  parse := parseSphincsPublicKey
  parse_encode := via_encode _ _ (fun _ ↦ rfl) fun _ ↦ rfl

/-- A leanXMSS signature: its bytes. -/
def parseXmssSignature : Array ℕ → ℕ → Option (LeanXmss.Signature × ℕ) :=
  via LeanXmss.Signature.bytes LeanXmss.Signature.mk

instance : Parse LeanXmss.Signature where
  parse := parseXmssSignature
  parse_encode := via_encode _ _ (fun _ ↦ rfl) fun _ ↦ rfl

/-- A leanSPHINCS signature: its bytes. -/
def parseSphincsSignature : Array ℕ → ℕ → Option (Sphincs.Signature × ℕ) :=
  via Sphincs.Signature.bytes Sphincs.Signature.mk

instance : Parse Sphincs.Signature where
  parse := parseSphincsSignature
  parse_encode := via_encode _ _ (fun _ ↦ rfl) fun _ ↦ rfl

/-- A bytecode claim: the point, the value. -/
def parseBytecodeClaim : Array ℕ → ℕ → Option (BytecodeClaim × ℕ) :=
  via (fun c : BytecodeClaim ↦ (c.bytecodePoint, c.bytecodeValue)) fun y ↦ ⟨y.1, y.2⟩

instance : Parse BytecodeClaim where
  parse := parseBytecodeClaim
  parse_encode := via_encode _ _ (fun _ ↦ rfl) fun _ ↦ rfl

/-- A DA claim: the root, the challenge. -/
def parseDaClaim : Array ℕ → ℕ → Option (DaClaim × ℕ) :=
  via (fun c : DaClaim ↦ (c.daRoot, c.membershipChallenge)) fun y ↦ ⟨y.1, y.2⟩

instance : Parse DaClaim where
  parse := parseDaClaim
  parse_encode := via_encode _ _ (fun _ ↦ rfl) fun _ ↦ rfl

/-- A DA matrix: its rows. -/
def parseMatrixWitness : Array ℕ → ℕ → Option (Da.MatrixWitness × ℕ) :=
  via Da.MatrixWitness.rows Da.MatrixWitness.mk

instance : Parse Da.MatrixWitness where
  parse := parseMatrixWitness
  parse_encode := via_encode _ _ (fun _ ↦ rfl) fun _ ↦ rfl

/-- A node's claims: leanXMSS's, leanSPHINCS's, the DA digest. -/
def parseNodeClaims : Array ℕ → ℕ → Option (NodeClaims × ℕ) :=
  via (fun c : NodeClaims ↦ ((c.xmss, c.sphincs), c.daDigest)) fun y ↦ ⟨y.1.1, y.1.2, y.2⟩

instance : Parse NodeClaims where
  parse := parseNodeClaims
  parse_encode := via_encode _ _ (fun _ ↦ rfl) fun _ ↦ by
    simp only [CostMachine.encode_nodeClaims, CostMachine.encode_prod, List.append_assoc]

/-- A node statement: the claims, the deferred claim. -/
def parseNodeStatement : Array ℕ → ℕ → Option (NodeStatement × ℕ) :=
  via (fun s : NodeStatement ↦ (s.claims, s.deferredClaim)) fun y ↦ ⟨y.1, y.2⟩

instance : Parse NodeStatement where
  parse := parseNodeStatement
  parse_encode := via_encode _ _ (fun _ ↦ rfl) fun _ ↦ rfl

/-- A child: its statement, its fresh claim, its proof. -/
def parseChild : Array ℕ → ℕ → Option (Child × ℕ) :=
  via (fun c : Child ↦ ((c.statement, c.freshClaim), c.proof)) fun y ↦ ⟨y.1.1, y.1.2, y.2⟩

instance : Parse Child where
  parse := parseChild
  parse_encode := via_encode _ _ (fun _ ↦ rfl) fun _ ↦ by
    simp only [CostMachine.encode_child, CostMachine.encode_prod, List.append_assoc]

/-- A batching's hints: the nonce, the messages, the final value. -/
def parseBatchingHints : Array ℕ → ℕ → Option (BatchingHints × ℕ) :=
  via (fun h : BatchingHints ↦ ((h.lambdaGrindNonce, h.sumcheckMessages), h.finalBytecodeValue))
    fun y ↦ ⟨y.1.1, y.1.2, y.2⟩

instance : Parse BatchingHints where
  parse := parseBatchingHints
  parse_encode := via_encode _ _ (fun _ ↦ rfl) fun _ ↦ by
    simp only [CostMachine.encode_batchingHints, CostMachine.encode_prod, List.append_assoc]

/-- A node's witness: the children, the signatures, the DA matrix, the batching's hints. -/
def parseNodeWitness : Array ℕ → ℕ → Option (NodeWitness × ℕ) :=
  via (fun w : NodeWitness ↦ ((((w.children, w.xmssSignatures), w.sphincsSignatures),
      w.daMatrix), w.batchingHints)) fun y ↦ ⟨y.1.1.1.1, y.1.1.1.2, y.1.1.2, y.1.2, y.2⟩

instance : Parse NodeWitness where
  parse := parseNodeWitness
  parse_encode := via_encode _ _ (fun _ ↦ rfl) fun _ ↦ by
    simp only [CostMachine.encode_nodeWitness, CostMachine.encode_prod, List.append_assoc]

/-- A decoding: the IV, the statement, the witness. -/
def parseDecoding : Array ℕ → ℕ → Option (Decoding × ℕ) :=
  via (fun d : Decoding ↦ ((d.iv, d.statement), d.witness)) fun y ↦ ⟨y.1.1, y.1.2, y.2⟩

instance : Parse Decoding where
  parse := parseDecoding
  parse_encode := via_encode _ _ (fun _ ↦ rfl) fun _ ↦ by
    simp only [CostMachine.encode_decoding, CostMachine.encode_prod, List.append_assoc]

end

end LeanVM.Ram.Lang

namespace LeanVM.CostMachine

open LeanVM.Node

/-- **The guest decoder's output determines the decoding**: its encoding parses back
(`Ram.Lang.Parse`). -/
public theorem encode_decoding_injective :
    Function.Injective (Cost.Machine.encode : Decoding → List ℕ) := by
  intro x y h
  have hx := Ram.Lang.Parse.parse_at (Ram.Lang.Parse.at_whole (Cost.Machine.encode x))
  have hy := Ram.Lang.Parse.parse_at (Ram.Lang.Parse.at_whole (Cost.Machine.encode y))
  rw [h, hy] at hx
  exact (Prod.mk.inj (Option.some.inj hx)).1.symm

end LeanVM.CostMachine
