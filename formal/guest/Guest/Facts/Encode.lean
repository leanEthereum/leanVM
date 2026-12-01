/-
  LeanVM.Facts.EncodeGuest

  The encodings of a decoding's types (`CostMachine.Encode`), each type's stated directly.
-/

module

public import LeanVM.Facts.Encode
public import Statement.LeanVmGuest

/-!
# The encodings of a decoding's types, unfolded

Each type of the guest decoder's output as its fields' encodings appended, as `Encode.lean` states
the primitives' and the ISA's.
-/

namespace LeanVM.CostMachine

open LeanVM.Parameters LeanVM.Semantics Common LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Node

public section

/-! ## A decoding's types -/

theorem encode_xmssLayerSignature (σ : LeanXmss.LayerSignature) :
    encode σ = encode σ.randomizer ++ (encode σ.chainValues ++ encode σ.authenticationPath) := rfl

theorem encode_sphincsLayerSignature {layer : Sphincs.Layer} (σ : Sphincs.LayerSignature layer) :
    encode σ = encode σ.counter ++ (encode σ.chainValues ++ encode σ.authenticationPath) := rfl

theorem encode_daClaim (c : DaClaim) :
    encode c = encode c.daRoot ++ encode c.membershipChallenge := rfl

theorem encode_matrixWitness (m : Da.MatrixWitness) : encode m = encode m.rows := rfl

theorem encode_nodeClaims (c : NodeClaims) :
    encode c = encode c.xmss ++ (encode c.sphincs ++ encode c.daDigest) := rfl

theorem encode_nodeStatement (s : NodeStatement) :
    encode s = encode s.claims ++ encode s.deferredClaim := rfl

theorem encode_child (c : Child) :
    encode c = encode c.statement ++ (encode c.freshClaim ++ encode c.proof) := rfl

theorem encode_batchingHints (h : BatchingHints) :
    encode h = encode h.lambdaGrindNonce ++
      (encode h.sumcheckMessages ++ encode h.finalBytecodeValue) := rfl

theorem encode_nodeWitness (w : NodeWitness) :
    encode w = encode w.children ++ (encode w.xmssSignatures ++ (encode w.sphincsSignatures ++
      (encode w.daMatrix ++ encode w.batchingHints))) := rfl

theorem encode_decoding (d : Decoding) :
    encode d = encode d.iv ++ (encode d.statement ++ encode d.witness) := rfl

end

end LeanVM.CostMachine
