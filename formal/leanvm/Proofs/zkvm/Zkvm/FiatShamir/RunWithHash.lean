module

public import Snark.Sponge.RunWithHash
public import Zkvm.Statement.Verifier.Lib

/-!
# leanVM's verifier with the hash

leanVM's seeding (`fiatShamirIvWithHash`, `seedWithHash`) and verifiers (`verifyWithHash`,
`verifyDeferredWithHash`) over the generic interpreter of `Snark/Sponge/RunWithHash.lean`.
Its Merkle checks are the Rust verifier's: `Snark.climbWithHash` is `MerklePath::root`
(`crates/verifier/src/merkle.rs`), and `Snark.openOneWithHash` and `Snark.openPhaseWithHash` are
`Transcript::merkle` (`crates/verifier/src/transcript.rs`).
-/

@[expose] public section

namespace LeanVM.Protocol.Compile

open LeanVM.Parameters LeanVM.Semantics Common.KeccakHash

end LeanVM.Protocol.Compile

namespace LeanVM.Protocol.Verifier

open Common

open LeanVM.Parameters Common.Parameters

open LeanVM.Semantics Common.KeccakHash LeanVM.Protocol.Compile Iop Snark Common Common.Transcript

section Hash

variable {m : Type → Type} [Monad m] (H : Bytes → m Digest256) (F : KeccakState → m KeccakState)

/-- The IV with the hash `H`: the hash of the tag, then the bytecode as its little-endian words
(`Bytecode::new`, `crates/verifier/src/bytecode.rs`). -/
def fiatShamirIvWithHash (bytecode : List K) : m Digest256 :=
  H (versionTag ++ bytecode.flatMap K.toBytes)

/-- The sponge's initial state with the hash `H` and the permutation `F`: `F` of the IV's and the
public input's words, the other lanes zero (`Sponge::new`, `transcript.rs`). -/
def seedWithHash (bytecode : List K) (publicInput : Digest256) : m KeccakState := do
  let fiatShamirIv ← fiatShamirIvWithHash H bytecode
  F (seedInput fiatShamirIv publicInput)

/-- The compiled verifier with the hash `H` and the permutation `F`: the program run on the proof
from the seed. -/
def verifyWithHash (bytecode : List K) (publicInput : Digest256) (π : Proof) : m Bool := do
  let seed ← seedWithHash H F bytecode publicInput
  runProofWithHash H F (leanVmVerifierProgram bytecode publicInput) seed π

/-- **The deferring verifier** with the hash `H` and the permutation `F`, as an aggregate runs it
on a child's proof (`verify_sub`): the IV is given rather than hashed from the bytecode, and the
fixed polynomial's point and value are held to `c`. Only the bytecode's length is read. -/
def verifyDeferredWithHash (bytecode : List K) (iv publicInput : Digest256) (c : BytecodeClaim)
    (π : Proof) : m Bool := do
  let seed ← F (seedInput iv publicInput)
  runProofWithHash H F (deferringVerifierProgram c bytecode publicInput) seed π

end Hash

end LeanVM.Protocol.Verifier

end
