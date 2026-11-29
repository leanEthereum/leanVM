/-
  Aggregation.Guest.B1.Sig.SphincsCompleteSpec

  The completeness statements of leanSPHINCS's guest functions: `sp_wots`
  (`Fn.«sp_wots».core`), a leaf, and `verify_sig_lean_sphincs` (`Fn.«verify_sig_lean_sphincs».core`), which
  calls it three times, in the forms `main`'s completeness consumes.
-/

module

public import Aggregation.Guest.B1.Sig.InterfaceP
public import Aggregation.Guest.Pack.sp_wots.Core
public import Aggregation.Guest.B1.Sig.SphincsAdrs
public import Aggregation.Guest.Memory.Regions
import Aggregation.Guest.ValRef
import Aggregation.Guest.Data.ValNames.«sp_wots»
import Aggregation.Guest.Data.ValNames.«verify_sig_lean_sphincs»
public import Aggregation.Guest.Data.NameStrings

/-!
# leanSPHINCS's completeness statements

`sp_wots(pp, a0, a1, encoding)` (`lean_ethereum.py`) recovers the leaf of the one-time
key whose address is `(a0, a1)` and whose encoding digest is `encoding`;
`verify_sig_lean_sphincs(signer, byte_bits)` (`lean_ethereum.py`) calls it once per
layer. So `verify_sig_lean_sphincs`'s body holds only under a call relation that holds of its three
calls, and its completeness is stated under any call relation holding of every honest call of
`sp_wots` (`SpWotsCalls`).

* `wotsLeafOf publicSeed layer tree leaf digest values`: the leaf the chain values `values` recover
  at the digits of `digest` (`Sphincs.Verification.otsLeaf` past its encoding);
* `sp_wots_complete_Spec`: for a digest of digit sum `T` (`TargetSum.Valid`), on a memory of at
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
open HashSig HashSig.OverPermutation

@[expose] public section

/-! ## The one-time key's leaf -/

/-- **The leaf `values` recover at the digits of `digest`**: every chain walked from its digit
(`base_2b`) to its end, the ends hashed (`otsLeaf` past its encoding, over Keccak-f[1600]). -/
def wotsLeafOf (publicSeed : PublicParameter) (layer : Sphincs.Layer) (tree : Sphincs.TreeIndex)
    (leaf : Sphincs.TreeLeafIndex) (digest : Digest) (values : Sphincs.ChainIndex → Digest) :
    Digest :=
  Id.run do
    let ends ← sequenceFin fun chainIndex =>
      Sphincs.Verification.recoverChain (m := Id) keccakF1600 publicSeed layer tree leaf chainIndex
        (Sphincs.TargetSum.base2bDigits digest chainIndex) (values chainIndex)
    Sphincs.Verification.leafHash (m := Id) keccakF1600 publicSeed layer tree leaf ends

/-! ## The functions, found -/

theorem sp_wots_params : (Fn.«sp_wots».core).params = [.n (val% «sp_wots» "pp"), .n (val% «sp_wots» "a0"), .n (val% «sp_wots» "a1"), .n (val% «sp_wots» "encoding")] := rfl

/-! ## The statements -/

/-- **`sp_wots` is complete**: for a digest whose digits reach the target sum and any chain values,
on a memory of at least `64` words (its digit groups' range checks), its body holds, under any call
relation (it calls nothing), of some valuation whose arguments are `PK.seed`'s cell, the key's
address cells and the digest's cell, returning the cell of the leaf the values recover. -/
def sp_wots_complete_Spec : Prop :=
  ∀ (C : CallRel) (rd : Reader) (publicSeed : PublicParameter) (layer : Sphincs.Layer)
    (tree : Sphincs.TreeIndex) (leaf : Sphincs.TreeLeafIndex) (digest : Digest)
    (values : Sphincs.ChainIndex → Digest), MemOK rd 64 →
    Sphincs.TargetSum.Valid (Sphincs.TargetSum.base2bDigits digest) →
      ∃ σ : Val, σ (.n (val% «sp_wots» "pp")) = cellOf128 publicSeed ∧
        (σ (.n (val% «sp_wots» "a0")), σ (.n (val% «sp_wots» "a1"))) = keyAdrsCells layer.val tree.val leaf.val ∧
        σ (.n (val% «sp_wots» "encoding")) = cellOf128 digest ∧
        Stmt.HoldsList C rd σ (Fn.«sp_wots».core).body False
          (fun rs => rs = [cellOf128 (wotsLeafOf publicSeed layer tree leaf digest values)])

/-- **The call relation holds of every honest call of `sp_wots`**: on `PK.seed`'s cell, a key's
address cells and the cell of a digest of digit sum `T`, returning the leaf of any chain values. -/
def SpWotsCalls (C : CallRel) : Prop :=
  ∀ (publicSeed : PublicParameter) (layer : Sphincs.Layer) (tree : Sphincs.TreeIndex)
    (leaf : Sphincs.TreeLeafIndex) (digest : Digest) (values : Sphincs.ChainIndex → Digest),
    Sphincs.TargetSum.Valid (Sphincs.TargetSum.base2bDigits digest) →
      C fn_idx% «sp_wots» [cellOf128 publicSeed, (keyAdrsCells layer.val tree.val leaf.val).1,
          (keyAdrsCells layer.val tree.val leaf.val).2, cellOf128 digest]
        [cellOf128 (wotsLeafOf publicSeed layer tree leaf digest values)]

/-- **`verify_sig_lean_sphincs` is complete, loading the claim and the byte table**: for a claim held
at `p` in its cells and a signature that verifies it, on a memory of at least `256` words
with the byte table at `bb`, under any call relation holding of every honest `sp_wots` call, its
body holds of some valuation whose arguments are `p` and `bb`, and whose path loads only from
`p·g^k`, `k < 4` (the claim), or `bb·g^v`, `v < 256` (the byte table). -/
def verify_sig_lean_sphincs_complete_loads_Spec : Prop :=
  ∀ (C : CallRel) (rd : Reader) (p bb : E) (pk : Sphincs.PublicKey)
    (m : HashSig.Message) (sig : Sphincs.Signature),
    SpWotsCalls C → MemOK rd 256 → ByteBits rd bb →
    ClaimAt rd p (cellOf128 pk.publicSeed) (cellOf128 pk.root) (cellOf128 (m.extractLsb' 0 128))
      (cellOf128 (m.extractLsb' 128 128)) →
    Sphincs.verifyWithKeccak pk m sig = true →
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
