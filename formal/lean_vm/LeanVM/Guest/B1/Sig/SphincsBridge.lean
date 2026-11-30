/-
  LeanVM.Guest.B1.Sig.SphincsBridge

  The statement's leanSPHINCS verification (`LeanSphincs.verifyWithKeccak`, EthLib's `verifyWith`)
  stage by stage: its message digest, its FORS key, and its walk up the layers.
-/

module

public import LeanVM.Guest.B1.Sig.SphincsHash
public import EthLib.Cryptography.Proofs.Sphincs.Verify

/-!
# leanSPHINCS's verification by stages

The guest computes `LeanSphincs.verifyWithKeccak`, EthLib's `verifyWith` over `sH` (the hash over
Keccak-f[1600], in `Id`), in stages:

* `sDigestOf`, `sForsKeyOf`: the message digest `hMsg` a signature's randomizer gives, and the FORS
  public key `forsRecover` its openings recover at the digest's index and leaves;
* `LayerReaches`: EthLib's `layerRoot` of a layer reaches a root from the value its one-time key
  signs;
* `verifyWithKeccak_iff_stages`: verification holds exactly when, from the FORS key, each layer
  reaches a root, the next layer signing that root, the top one reaching the key's root
  (`verify_iff_layerRoot`).
-/

namespace LeanVM.Guest.B1.Sig

open EthLib.Cryptography.Sphincs (PublicKey Signature LayerSignature Layer MessageDigest PkSeed
  hMsg forsRecover layerRoot digestIndex digestLeaves)

@[expose] public section

theorem verifyWithKeccak_eq (pk : PublicKey) (m : HashSig.Message) (sig : Signature) :
    LeanSphincs.verifyWithKeccak pk m sig =
      (EthLib.Cryptography.Sphincs.verifyWith sH pk (LeanSphincs.bytesOfBits 32 m) sig).run :=
  rfl

/-! ## Verification by stages -/

/-- The message digest a signature's randomizer gives. -/
def sDigestOf (pk : PublicKey) (m : HashSig.Message) (sig : Signature) : MessageDigest :=
  (hMsg sH sig.randomizer pk.pkSeed pk.root (LeanSphincs.bytesOfBits 32 m)).run

/-- The FORS key a signature's openings recover at its digest. -/
def sForsKeyOf (pk : PublicKey) (m : HashSig.Message) (sig : Signature) :
    EthLib.Cryptography.Sphincs.Digest :=
  (forsRecover sH pk.pkSeed (digestIndex (sDigestOf pk m sig)) (digestLeaves (sDigestOf pk m sig))
    sig.fors).run

/-- **Layer `layer` of a signature reaches `root` from `msg`**: EthLib's `layerRoot`. -/
def LayerReaches (pkSeed : PkSeed) (idx : Nat) (layer : Layer) (sig : LayerSignature layer)
    (msg root : EthLib.Cryptography.Sphincs.Digest) : Prop :=
  (layerRoot sH pkSeed layer idx msg sig).run = some root

/-- **leanSPHINCS verification by stages**: a signature verifies exactly when, from the FORS key
its openings recover at its digest, the bottom layer reaches a root `r0`, the middle one from `r0`
a root `r1`, and the top one from `r1` the key's root. -/
theorem verifyWithKeccak_iff_stages (pk : PublicKey) (m : HashSig.Message) (sig : Signature) :
    LeanSphincs.verifyWithKeccak pk m sig = true ↔
      ∃ r0 r1, LayerReaches pk.pkSeed (digestIndex (sDigestOf pk m sig)) .bottom sig.bottom
          (sForsKeyOf pk m sig) r0 ∧
        LayerReaches pk.pkSeed (digestIndex (sDigestOf pk m sig)) .middle sig.middle r0 r1 ∧
        LayerReaches pk.pkSeed (digestIndex (sDigestOf pk m sig)) .top sig.top r1 pk.root := by
  rw [verifyWithKeccak_eq]
  exact EthLib.Cryptography.Sphincs.verify_iff_layerRoot rfl

end
end LeanVM.Guest.B1.Sig
