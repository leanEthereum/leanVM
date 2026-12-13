module

public import Zkvm.Cost.Lang
public import Guest.Statement.LeanVmGuest

/-!
# The machine encodings of a decoding

The language's encodings (`Cost/Lang.lean`) of the guest's types: a decoding (the seed, the
statement, the witness) and the decoder's input as a machine value.
-/

namespace LeanVM.Ram.Lang

open Cost.Ram.Lang

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Node Common

@[expose] public section

/-! ### How the decoder's values are encoded: each structure as a constructor with tag `0` and its
fields in order -/

instance : MachineEncoding HashSig.Message := ⟨fun m ↦ .constructor 0 [encodeValue m.bytes]⟩

instance : MachineEncoding LeanXmss.PublicKey := ⟨fun k ↦ .constructor 0 [encodeValue k.bytes]⟩

instance : MachineEncoding Sphincs.PublicKey := ⟨fun k ↦ .constructor 0 [encodeValue k.bytes]⟩

instance : MachineEncoding LeanXmss.SignatureFields :=
  ⟨fun σ ↦ .constructor 0 [encodeValue σ.leafIndex, encodeValue σ.randomizer,
    encodeValue σ.chainValues, encodeValue σ.authenticationPath]⟩

instance : MachineEncoding LeanXmss.Signature := ⟨fun σ ↦ .constructor 0 [encodeValue σ.bytes]⟩

instance : MachineEncoding Sphincs.Signature := ⟨fun σ ↦ .constructor 0 [encodeValue σ.bytes]⟩

instance : MachineEncoding BytecodeClaim :=
  ⟨fun c ↦ .constructor 0 [encodeValue c.bytecodePoint, encodeValue c.bytecodeValue]⟩

instance : MachineEncoding DaClaim :=
  ⟨fun c ↦ .constructor 0 [encodeValue c.daRoot, encodeValue c.membershipChallenge]⟩

instance : MachineEncoding Da.MatrixWitness :=
  ⟨fun m ↦ .constructor 0 [encodeValue m.rows]⟩

instance : MachineEncoding NodeClaims :=
  ⟨fun c ↦ .constructor 0 [encodeValue c.xmss, encodeValue c.sphincs, encodeValue c.daDigest]⟩

instance : MachineEncoding NodeStatement :=
  ⟨fun s ↦ .constructor 0 [encodeValue s.claims, encodeValue s.deferredClaim]⟩

instance : MachineEncoding Child :=
  ⟨fun c ↦ .constructor 0 [encodeValue c.statement, encodeValue c.freshClaim, encodeValue c.proof]⟩

instance : MachineEncoding BatchingHints :=
  ⟨fun h ↦ .constructor 0 [encodeValue h.lambdaGrindNonce, encodeValue h.sumcheckMessages,
    encodeValue h.finalBytecodeValue]⟩

instance : MachineEncoding NodeWitness :=
  ⟨fun w ↦ .constructor 0 [encodeValue w.children, encodeValue w.xmssSignatures,
    encodeValue w.sphincsSignatures, encodeValue w.daMatrix, encodeValue w.batchingHints]⟩

instance : MachineEncoding Decoding :=
  ⟨fun decoding ↦ .constructor 0 [encodeValue decoding.iv, encodeValue decoding.statement,
    encodeValue decoding.witness]⟩

/-- **The decoder's input**: the program and its execution (the memory's log-size `κ`, its `2^κ`
words, the steps). -/
def encodeGuestWitnessDecoderInput (program : Semantics.LeanIsaProgram)
    (execution : Execution program) : MachineValue :=
  .constructor 0 [encodeValue program, encodeValue execution]

end

end LeanVM.Ram.Lang
