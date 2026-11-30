/-
  LeanVM.Guest.B1.Sig.SphincsCompleteSpec

  The completeness statements of leanSPHINCS's guest functions: `sp_wots`
  (`Fn.«sp_wots».core`), a leaf, and `verify_sig_lean_sphincs` (`Fn.«verify_sig_lean_sphincs».core`), which
  calls it three times, in the forms `main`'s completeness consumes.
-/

module

public import LeanVM.Guest.B1.Sig.InterfaceP
public import LeanVM.Guest.Pack.sp_wots.Core
public import LeanVM.Guest.B1.Sig.SphincsAdrs
public import EthLib.Cryptography.Proofs.Sphincs.Verify
public import LeanVM.Guest.Memory.Regions
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«sp_wots»
import LeanVM.Guest.Data.ValNames.«verify_sig_lean_sphincs»
public import LeanVM.Guest.Data.NameStrings

/-!
# leanSPHINCS's completeness statements

`sp_wots(pp, a0, a1, encoding)` (`lean_ethereum.py`) recovers the leaf of the one-time
key whose address is `(a0, a1)` and whose encoding digest is `encoding`;
`verify_sig_lean_sphincs(signer, byte_bits)` (`lean_ethereum.py`) calls it once per
layer. So `verify_sig_lean_sphincs`'s body holds only under a call relation that holds of its three
calls, and its completeness is stated under any call relation holding of every honest call of
`sp_wots` (`SpWotsCalls`).

* `wotsLeafOf pkSeed key digest values`: the leaf the chain values `values` recover at the digits
  of `digest` (EthLib's `otsLeaf` past its encoding: `otsLeafHash` of the `chainEnd`s);
* `sp_wots_complete_Spec`: for a digest of digit sum `T` (`CodewordDigest`), on a memory of at
  least `64` words, the body holds of some valuation whose arguments are `PK.seed`'s cell, the
  key's address cells (`keyAdrsCells`) and the digest's cell, under any call relation, returning
  the leaf's cell, for any chain values (they are hinted);
* `verify_sig_lean_sphincs_complete_loads_Spec`: for a claim held at `p` in its cells, a
  signature that verifies it, the byte table at `bb` and a memory of at least `256` words, under
  any call relation holding of every honest `sp_wots` call, the body holds of some valuation whose
  arguments are `p` and `bb`, and its path loads only the claim's four words and the byte table;
* `SphincsCompleteSpecs`: both, as `main`'s completeness takes them.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory
open EthLib.Cryptography.Sphincs (PkSeed OtsKey Digest otsLeafHash chainEnd digits)
open EthLib.Cryptography.Sphincs.Constants (V TARGET_SUM)

@[expose] public section

/-! ## The one-time key's leaf -/

/-- **The leaf `values` recover at the digits of `digest`**: every chain walked from its digit
(`base_2b`) to its end, the ends hashed (EthLib's `otsLeaf` past its encoding, over
Keccak-f[1600]). -/
def wotsLeafOf (pkSeed : PkSeed) (key : OtsKey) (digest : Digest) (values : Vector Digest V) :
    Digest :=
  (otsLeafHash sH pkSeed key (Vector.ofFn (chainEnd sF pkSeed key (digits digest) values))).run

/-- **A digest is a codeword**: its digits reach the target sum `T`. -/
def CodewordDigest (digest : Digest) : Prop :=
  EthLib.Cryptography.Sphincs.Internal.digitSum (digits digest) = TARGET_SUM

/-! ## The functions, found -/

theorem sp_wots_params : (Fn.«sp_wots».core).params = [.n (val% «sp_wots» "pp"), .n (val% «sp_wots» "a0"), .n (val% «sp_wots» "a1"), .n (val% «sp_wots» "encoding")] := rfl

/-! ## The statements -/

/-- **`sp_wots` is complete**: for a digest whose digits reach the target sum and any chain values,
on a memory of at least `64` words (its digit groups' range checks), its body holds, under any call
relation (it calls nothing), of some valuation whose arguments are `PK.seed`'s cell, the key's
address cells and the digest's cell, returning the cell of the leaf the values recover. -/
def sp_wots_complete_Spec : Prop :=
  ∀ (C : CallRel) (rd : Reader) (pkSeed : PkSeed) (key : OtsKey) (digest : Digest)
    (values : Vector Digest V), MemOK rd 64 → CodewordDigest digest →
      ∃ σ : Val, σ (.n (val% «sp_wots» "pp")) = dc pkSeed ∧
        (σ (.n (val% «sp_wots» "a0")), σ (.n (val% «sp_wots» "a1"))) =
          keyAdrsCells key.layer.toNat key.tree key.leaf ∧
        σ (.n (val% «sp_wots» "encoding")) = dc digest ∧
        Stmt.HoldsList C rd σ (Fn.«sp_wots».core).body False
          (fun rs => rs = [dc (wotsLeafOf pkSeed key digest values)])

/-- **The call relation holds of every honest call of `sp_wots`**: on `PK.seed`'s cell, a key's
address cells and the cell of a digest of digit sum `T`, returning the leaf of any chain values. -/
def SpWotsCalls (C : CallRel) : Prop :=
  ∀ (pkSeed : PkSeed) (key : OtsKey) (digest : Digest) (values : Vector Digest V),
    CodewordDigest digest →
      C fn_idx% «sp_wots» [dc pkSeed, (keyAdrsCells key.layer.toNat key.tree key.leaf).1,
          (keyAdrsCells key.layer.toNat key.tree key.leaf).2, dc digest]
        [dc (wotsLeafOf pkSeed key digest values)]

/-- **`verify_sig_lean_sphincs` is complete, loading the claim and the byte table**: for a claim held
at `p` in its cells and a signature that verifies it, on a memory of at least `256` words
with the byte table at `bb`, under any call relation holding of every honest `sp_wots` call, its
body holds of some valuation whose arguments are `p` and `bb`, and whose path loads only from
`p·g^k`, `k < 4` (the claim), or `bb·g^v`, `v < 256` (the byte table). -/
def verify_sig_lean_sphincs_complete_loads_Spec : Prop :=
  ∀ (C : CallRel) (rd : Reader) (p bb : E) (pk : EthLib.Cryptography.Sphincs.PublicKey)
    (m : HashSig.Message) (sig : EthLib.Cryptography.Sphincs.Signature),
    SpWotsCalls C → MemOK rd 256 → ByteBits rd bb →
    ClaimAt rd p (dc pk.pkSeed) (dc pk.root) (cellOf128 (m.extractLsb' 0 128))
      (cellOf128 (m.extractLsb' 128 128)) →
    LeanSphincs.verifyWithKeccak pk m sig = true →
      ∃ σ : Val, σ (.n (val% «verify_sig_lean_sphincs» "signer")) = p ∧ σ (.n (val% «verify_sig_lean_sphincs» "byte_bits")) = bb ∧
        Stmt.HoldsList C rd σ (Fn.«verify_sig_lean_sphincs».core).body False (fun rs => rs = []) ∧
        ∀ es vs, walk σ (Fn.«verify_sig_lean_sphincs».core).body = .ret es vs → ∀ A ∈ loadAddrs σ es,
          (∃ k < 4, A = p.limb 0 * addressOfIndex k) ∨ ∃ v < 256, A = bb.limb 0 * addressOfIndex v

/-- **leanSPHINCS's guest functions are complete**: `sp_wots` and `verify_sig_lean_sphincs`, as
`main`'s completeness takes them. -/
structure SphincsCompleteSpecs : Prop where
  sp_wots : sp_wots_complete_Spec
  verify : verify_sig_lean_sphincs_complete_loads_Spec

end
end LeanVM.Guest.B1.Sig
