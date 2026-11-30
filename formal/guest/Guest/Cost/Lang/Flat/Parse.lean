module

public import Snark.Cost.Lang.Flat.Parse
public import Guest.Cost.Lang
import Snark.Facts.Encode
import Guest.Facts.Encode

/-!
# Parsers of a decoding's flat encoding

`Parse` instances (`Snark/Cost/Lang/Flat/Parse.lean`) for every type a decoding encodes;
`CostMachine.encode_decoding_injective` follows from their round trip.
-/

namespace LeanVM.Ram.Lang

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Node Parse

/-! ## The decoding's types -/

@[expose] public section

/-- A leanXMSS public key: the root, the parameter. -/
def parseXmssPublicKey : Array ℕ → ℕ → Option (HashSig.PublicKey × ℕ) :=
  via (fun k : HashSig.PublicKey ↦ (k.root, k.parameter)) fun y ↦ ⟨y.1, y.2⟩

instance : Parse HashSig.PublicKey where
  parse := parseXmssPublicKey
  parse_encode := via_encode _ _ (fun _ ↦ rfl) fun _ ↦ rfl

/-- A leanSPHINCS public key: the public seed, the root. -/
def parseSphincsPublicKey : Array ℕ → ℕ → Option (Sphincs.PublicKey × ℕ) :=
  via (fun k : Sphincs.PublicKey ↦ (k.publicSeed, k.root)) fun y ↦ ⟨y.1, y.2⟩

instance : Parse Sphincs.PublicKey where
  parse := parseSphincsPublicKey
  parse_encode := via_encode _ _ (fun _ ↦ rfl) fun _ ↦ rfl

/-- A leanXMSS layer's signature: the randomizer, the chain values, the path. -/
def parseXmssLayerSignature : Array ℕ → ℕ → Option (LeanXmss.LayerSignature × ℕ) :=
  via (fun σ : LeanXmss.LayerSignature ↦ ((σ.randomizer, σ.chainValues), σ.authenticationPath))
    fun y ↦ ⟨y.1.1, y.1.2, y.2⟩

instance : Parse LeanXmss.LayerSignature where
  parse := parseXmssLayerSignature
  parse_encode := via_encode _ _ (fun _ ↦ rfl) fun _ ↦ by
    simp only [CostMachine.encode_xmssLayerSignature, CostMachine.encode_prod, List.append_assoc]

/-- A leanXMSS signature: the leaf's index, the layers. -/
def parseXmssSignature : Array ℕ → ℕ → Option (LeanXmss.Signature × ℕ) :=
  via (fun σ : LeanXmss.Signature ↦ (σ.leafIndex, σ.layers)) fun y ↦ ⟨y.1, y.2⟩

instance : Parse LeanXmss.Signature where
  parse := parseXmssSignature
  parse_encode := via_encode _ _ (fun _ ↦ rfl) fun _ ↦ rfl

/-- A FORS tree's opening: the secret, the path. -/
def parseForsTreeOpening : Array ℕ → ℕ → Option (Sphincs.ForsTreeOpening × ℕ) :=
  via (fun o : Sphincs.ForsTreeOpening ↦ (o.secret, o.path)) fun y ↦ ⟨y.1, y.2⟩

instance : Parse Sphincs.ForsTreeOpening where
  parse := parseForsTreeOpening
  parse_encode := via_encode _ _ (fun _ ↦ rfl) fun _ ↦ rfl

/-- A leanSPHINCS layer's signature: the counter, the chain values, the path. -/
def parseSphincsLayerSignature (layer : Sphincs.Layer) :
    Array ℕ → ℕ → Option (Sphincs.LayerSignature layer × ℕ) :=
  via (fun σ : Sphincs.LayerSignature layer ↦
      ((σ.counter, σ.chainValues), σ.authenticationPath)) fun y ↦ ⟨y.1.1, y.1.2, y.2⟩

instance (layer : Sphincs.Layer) : Parse (Sphincs.LayerSignature layer) where
  parse := parseSphincsLayerSignature layer
  parse_encode := via_encode _ _ (fun _ ↦ rfl) fun _ ↦ by
    simp only [CostMachine.encode_sphincsLayerSignature, CostMachine.encode_prod, List.append_assoc]

/-- A leanSPHINCS signature: the randomizer, the FORS openings, the three layers bottom first. -/
def parseSphincsSignature : Array ℕ → ℕ → Option (Sphincs.Signature × ℕ) :=
  via (fun σ : Sphincs.Signature ↦
      ((((σ.randomizer, σ.forsOpening), σ.layers 0), σ.layers 1), σ.layers 2))
    fun y ↦ ⟨y.1.1.1.1, y.1.1.1.2, Ram.Lang.depFin3 (β := Sphincs.LayerSignature) y.1.1.2 y.1.2 y.2⟩

instance : Parse Sphincs.Signature where
  parse := parseSphincsSignature
  parse_encode := via_encode _ _
    (fun σ ↦ by
      obtain ⟨r, f, l⟩ := σ
      congr 1
      funext i
      match i with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => rfl
      | ⟨2, _⟩ => rfl)
    fun σ ↦ by
      show _ ++ _ ++ (List.ofFn fun layer ↦ CostMachine.encode (σ.layers layer)).flatten =
        CostMachine.encode σ.randomizer ++ CostMachine.encode σ.forsOpening ++
          CostMachine.encode (σ.layers 0) ++ CostMachine.encode (σ.layers 1) ++ CostMachine.encode (σ.layers 2)
      rw [List.ofFn_eq_map, show List.finRange Sphincs.layerCount = [0, 1, 2] by decide]
      simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
        List.append_nil, List.append_assoc]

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

/-- A decoding: the seed, the statement, the witness. -/
def parseDecoding : Array ℕ → ℕ → Option (Decoding × ℕ) :=
  via (fun d : Decoding ↦ ((d.seed, d.statement), d.witness)) fun y ↦ ⟨y.1.1, y.1.2, y.2⟩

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
    Function.Injective (CostMachine.encode : Decoding → List ℕ) := by
  intro x y h
  have hx := Ram.Lang.Parse.parse_at (Ram.Lang.Parse.at_whole (CostMachine.encode x))
  have hy := Ram.Lang.Parse.parse_at (Ram.Lang.Parse.at_whole (CostMachine.encode y))
  rw [h, hy] at hx
  exact (Prod.mk.inj (Option.some.inj hx)).1.symm

end LeanVM.CostMachine
