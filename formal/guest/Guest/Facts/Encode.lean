module

public import Zkvm.Facts.Encode
public import Guest.Statement.LeanVmGuest

/-!
# The guest's encodings, unfolded

A decoding's types' encodings (`Guest/Statement/LeanVmGuest.lean`) as their fields' encodings
appended, as `Zkvm/Facts/Encode.lean` states the proof system's.
-/

namespace LeanVM.CostMachine

open Cost.Machine

open LeanVM.Node LeanVM.Parameters LeanVM.Semantics Common LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

public section

variable {α β : Type} [Encode α] [Encode β]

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
