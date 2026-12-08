/-
  LeanVM.Guest.B1.Sig.SphincsCompleteSpec

  The completeness statements of leanSPHINCS's guest functions: `sp_wots`
  (`Fn.«sp_wots».core`) and `verify_sig_lean_sphincs` (`Fn.«verify_sig_lean_sphincs».core`), which
  calls it three times, in the forms `main`'s completeness consumes.
-/

module

public import LeanVM.Guest.B1.Sig.InterfaceP
public import LeanVM.Guest.B1.Sig.SpWotsSound
public import LeanVM.Guest.Exact.Defs
public import LeanVM.Guest.Memory.Regions
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«verify_sig_lean_sphincs»
public import LeanVM.Guest.Data.NameStrings

/-!
# leanSPHINCS's completeness statements

`sp_wots(seed_lo, c1, c2, enc_lo, enc_hi, side)` (`lean_ethereum.py`) recovers the leaf of a
one-time key and returns its window and the side's bit; `verify_sig_lean_sphincs(signer, byte_bits)`
calls it once per layer. Its completeness is stated under any call relation holding of every call of
`sp_wots` its body establishes (`SpWotsCalls`).

* `sp_wots_complete_Spec`: whenever `SpWotsOk` holds of arms, chain starts below `2^144`, arguments
  and returns, the body holds of some valuation taking its parameters to the arguments, returning
  the returns, under any call relation;
* `verify_sig_lean_sphincs_complete_Spec`: for a claim held at `p` in its canonical cells, a
  signature that verifies it, the byte table at `bb` and a memory of at least `256` words, under any
  call relation holding of every call `SpWotsCalls` names, the body holds of some valuation whose
  arguments are `p` and `bb`; its path loads only the claim's six words and the byte table, and its
  events are exact (`Ev.Exact`);
* `SphincsCompleteSpecs`: both, as `main`'s completeness takes them.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory

@[expose] public section

/-- **`sp_wots` is complete**: whenever `SpWotsOk` holds of arms `a`, chain starts below `2^144`,
the arguments and the returns, its body holds of some valuation taking its parameters to the
arguments and returning the returns, under any call relation (it calls nothing). -/
def sp_wots_complete_Spec : Prop :=
  ∀ (C : CallRel) (rd : Reader) (a starts : ℕ → ℕ) (args rets : List E),
    (∀ i < 72, starts i < 2 ^ 144) → SpWotsOk rd a starts args rets →
      ∃ σ : Val, Fn.«sp_wots».core.params.map σ = args ∧
        Stmt.HoldsList C rd σ Fn.«sp_wots».core.body False (· = rets)

/-- **The call relation holds of every call of `sp_wots` its body establishes**: `SpWotsOk` at some
arms and chain starts below `2^144`. -/
def SpWotsCalls (rd : Reader) (C : CallRel) : Prop :=
  ∀ (a starts : ℕ → ℕ) (args rets : List E), (∀ i < 72, starts i < 2 ^ 144) →
    SpWotsOk rd a starts args rets → C fn_idx% «sp_wots» args rets

/-- **`verify_sig_lean_sphincs` is complete, loading the claim and the byte table, exactly**: for a
claim held at `p` in its canonical cells and a signature that verifies it, on a memory of at least
`256` words with the byte table at `bb`, under any call relation holding of every call of `sp_wots`
its body establishes, its body holds of some valuation whose arguments are `p` and `bb`; its path
loads only from `p·g^k`, `k < 6` (the claim), or `bb·g^v`, `v < 256` (the byte table), and its
events are exact. -/
def verify_sig_lean_sphincs_complete_Spec : Prop :=
  ∀ (C : CallRel) (rd : Reader) (p bb : E) (pk : Sphincs.PublicKeyFields)
    (m : HashSig.Message) (sig : Sphincs.SignatureFields),
    SpWotsCalls rd C → MemOK rd 256 → ByteBits rd bb →
    ClaimAt rd p (valueCellsOf pk.publicSeed).1 (valueCellsOf pk.publicSeed).2
      (valueCellsOf pk.root).1 (valueCellsOf pk.root).2 (msgLo m) (msgHi m) →
    Sphincs.verifyWithKeccak pk.toPublicKey m sig.toSignature = true →
      ∃ σ : Val, σ (.n (val% «verify_sig_lean_sphincs» "signer")) = p ∧
        σ (.n (val% «verify_sig_lean_sphincs» "byte_bits")) = bb ∧
        Stmt.HoldsList C rd σ Fn.«verify_sig_lean_sphincs».core.body False (· = []) ∧
        ∀ es vs, walk σ Fn.«verify_sig_lean_sphincs».core.body = .ret es vs →
          (∀ A ∈ loadAddrs σ es, (∃ k < 6, A = p.limb 0 * addressOfIndex k) ∨
            ∃ v < 256, A = bb.limb 0 * addressOfIndex v) ∧
          ((∀ e ∈ es, e.Holds rd σ) → ∀ e ∈ es, e.Exact rd σ)

/-- **leanSPHINCS's guest functions are complete**: `sp_wots` and `verify_sig_lean_sphincs`, as
`main`'s completeness takes them. -/
structure SphincsCompleteSpecs : Prop where
  sp_wots : sp_wots_complete_Spec
  verify : verify_sig_lean_sphincs_complete_Spec

end
end LeanVM.Guest.B1.Sig
