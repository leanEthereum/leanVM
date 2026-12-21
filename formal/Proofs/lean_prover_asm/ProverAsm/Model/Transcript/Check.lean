import ProverAsm.Model.Transcript.Prover
import Fast.FieldCopy

/-!
# The transcript model on concrete inputs

The model's steps run beside the specification's on fixed inputs, over Keccak-f[1600]: a state's
lanes are the next permutation's input of the sponge the verifier's steps leave, and a whole proof
from `new` is `runScript`'s.
-/

namespace ProverAsm.Model.Transcript.Check

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Prover

def iv : Digest256 := #v[1, 2, 3, 0xffffffffffffffff]
def publicInput : Digest256 := #v[5, 0, 0x123456789abcdef0, 7]

def scalar (k : Nat) : E := E.ofLimbs (K.ofBits k) (K.ofBits (k * 31 + 1)) (K.ofBits (k ^ 5))

/-- Six scalars observed then a challenge, on the model and on the specification. -/
def steps : (FsState × E) × (Sponge × E) :=
  let fs := (List.range 6).foldl (fun fs k ↦ fs.observe keccakF1600 (scalar k))
    (FsState.new keccakF1600 iv publicInput)
  let sp := (List.range 6).foldl
    (fun sp k ↦ Id.run (absorb (m := Id) keccakF1600 sp (scalar k) dsObserve))
    (⟨keccakF1600 (seedInput iv publicInput), [], none⟩ : Sponge)
  let (c, fs) := fs.sample keccakF1600
  let (d, sp) := Id.run (squeeze (m := Id) keccakF1600 sp)
  ((fs, c), (sp, d))

#guard steps.1.2 == steps.2.2
#guard steps.1.1.state.toList == (duplexInput steps.2.1).toList
#guard steps.1.1.nPending == steps.2.1.pending.length

/-- Before the challenge: two scalars waiting, the queue permuted once. -/
def waiting : FsState × Sponge :=
  ((List.range 6).foldl (fun fs k ↦ fs.observe keccakF1600 (scalar k))
      (FsState.new keccakF1600 iv publicInput),
    (List.range 6).foldl
      (fun sp k ↦ Id.run (absorb (m := Id) keccakF1600 sp (scalar k) dsObserve))
      (⟨keccakF1600 (seedInput iv publicInput), [], none⟩ : Sponge))

#guard waiting.1.nPending == 2 && waiting.2.pending.length == 2
#guard waiting.1.state.toList == (duplexInput waiting.2).toList

-- A grind of `6` bits finds the specification's nonce.
#guard (grindNonce keccakF1600 waiting.1 6).map nonceOf ==
  Id.run (findNonceM (m := Id) keccakF1600 6 waiting.2)
#guard (grindNonce keccakF1600 waiting.1 6).isSome

/-- A program with every step: two reads, a challenge, a grind, a challenge, a commitment of four
rows of two words and a query of three positions. -/
def program : VerifierProgram Unit :=
  .read fun _ ↦ .read fun _ ↦ .sample fun _ ↦ .grind 5 <| .sample fun _ ↦ .commit 2 2 2 <|
    .query 0 [3, 0, 3, 1] fun _ ↦ .ret ()

def word : Word := fun i ↦ [K.ofBits (i + 11), K.ofBits (i * i + 3)]

def script : Script Unit :=
  .send (scalar 1) <| .send (scalar 2) <| .sample fun _ ↦ .grind <| .sample fun _ ↦ .commit word <|
    .query fun _ ↦ .ret ()

def proofs : Option (List UInt8) × Option (List UInt8) :=
  ((proveFrom keccakF1600 program (some script) (ProverState.new keccakF1600 iv publicInput)
      []).map ProverState.intoProof,
    Id.run (runScript (m := Id) keccakF1600 program script (keccakF1600 (seedInput iv publicInput))))

#guard proofs.1 == proofs.2
#guard proofs.1.isSome

end ProverAsm.Model.Transcript.Check
