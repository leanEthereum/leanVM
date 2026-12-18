module

public import LeanVM.Pcs.WithHash
public import LeanVM.Pcs.RpmCalls
public import LeanVM.Pcs.Sound.Rpm.Det

/-!
# leanPCS's verifier over the calls

The statement's verifier (`LeanPcs.verifyWith`) hashes with SHAKE256-320 and Keccak-256 over the
permutation it is given. The proofs' form takes the two hashes beside the permutation
(`verifyWithHash S Kc F`: `S` for the Merkle trees and the seed, `Kc` for the out-of-domain point,
`F` for the sponge), its run the compiled reading at leanPCS's hash kit (`runWithHashC kit`,
`LeanVM.Pcs.WithHash`). Over the calls of the random-oracle model (`PcsCalls`) it is `pcsV`.

What the transfer to the random-oracle model asks of it (`PcsVerifier`,
`LeanVM.Pcs.Sound.Rpm.Det`) is proved in `VerifierReal.lean` (it is the statement's verifier),
`VerifierDuplex.lean` (the duplex discipline) and `VerifierCost.lean` (at most
`verifierCallBound = 2^15 - 2` permutation calls), and packed in `VerifierPack.lean`.
-/

@[expose] public section

namespace LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier LeanVM.RpmVcv
open OracleComp OracleSpec
open Common (lazyRandomPermutationOracles)

section Run

variable {m : Type → Type} [Monad m] (S : Bytes → m Digest320) (Kc : Bytes → m Digest256)
  (F : KeccakState → m KeccakState)

/-- **The out-of-domain point** of a root, with the Keccak-256 `Kc` (the statement's
`oodPointWith`). -/
def oodPointWithHash (shape : Shape) (root : Digest320) : m (List E) :=
  (List.range shape.n).mapM fun b ↦ do
    let digest ← Kc ("leanPCS-ood".toUTF8.toList ++
      [version.toUInt8, shape.n.toUInt8] ++ digestBytes root ++ [b.toUInt8])
    pure (elementOfBytes ((KeccakHash.digestBytes digest).drop (32 - 24)))

/-- **The sponge's seed of an opening**, with the SHAKE256-320 `S` (the statement's
`claimSeedWith`). -/
def claimSeedWithHash (shape : Shape) (commitment : Commitment) (claim : PcsClaim shape.n) :
    m KeccakState := do
  let digest ← S (claimBytes shape commitment claim)
  F (seedInput #v[digest[0], digest[1], digest[2], digest[3]] #v[digest[4], 0, 0, 0])

/-- **The fold challenges of an accepted opening**, with the hashes `S` and `Kc` and the
permutation `F` (the statement's `verifyFoldsWith`). -/
def verifyFoldsWithHash (shape : Shape) (commitment : Commitment) (claim : PcsClaim shape.n)
    (proof : Proof) : m (Option (List E)) :=
  match ladder shape.n shape.logInvRate with
  | some levels@(first :: _) => do
    let oodPoint ← oodPointWithHash Kc shape commitment.root
    let seed ← claimSeedWithHash S F shape commitment claim
    let program :=
      verifyWhir levels shape.n claim.point.toList claim.value oodPoint commitment.oodValue
    let roots := [(commitment.root, levelHeight shape.n first.whir, shape.lanes, shape.lanes)]
    match ← runWithHashC kit Completion.stock S F program ⟨⟨seed, [], none⟩, proof, roots⟩ [] with
    | some (folds, s) => pure (if s.proof.isEmpty then some folds else none)
    | none => pure none
  | _ => pure none

/-- **The verifier of an opening**, with the hashes `S` and `Kc` and the permutation `F` (the
statement's `verifyWith`). -/
def verifyWithHash (shape : Shape) (commitment : Commitment) (claim : PcsClaim shape.n)
    (proof : Proof) : m Bool := do
  pure (← verifyFoldsWithHash S Kc F shape commitment claim proof).isSome

end Run

/-- The permutation calls of leanPCS's verifier, at most, on every proof at every shape. -/
def verifierCallBound : ℕ := 2 ^ 15 - 2

/-- **leanPCS's verifier over the calls** (`PcsCalls`), on what the adversary output. -/
def pcsV (z : ExtractionInput) : OracleComp PcsCalls Bool :=
  verifyWithHash callShake callKeccak callPermutation z.shape z.commitment z.claim z.proof

end LeanPcs

end
