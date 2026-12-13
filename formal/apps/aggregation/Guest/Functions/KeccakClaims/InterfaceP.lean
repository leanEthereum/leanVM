/-
  Guest.Functions.KeccakClaims.InterfaceP

  The function level of `keccak_claims`: the `KECCAK` table's claims on its output and input words, batched into
  the claims the Keccak reduction takes, and the statement of its soundness.
-/

module

public import Guest.Functions.Common.Sponge
public import Guest.Data.NameStrings

/-!
# `keccak_claims`: the interface

`keccak_claims(fs0, words, weights)` (`guests/lean_ethereum.py`) is the specification's
`keccakClaims`: it squeezes `keccakWordBits` challenges (no grind), whose equality table `e`
weighs the output words from `0` and the input words from `keccakInputBase`; it writes the output
words' weights `e_w` at `weights`, the input words' after them, and returns a pointer to its
sponge and the two weighted sums of the table's word evaluations at `words` (output words, then
input words): `Σ e_(base + v) in_v`, then `Σ e_w out_w`. The specification's output claim weighs
the output's bits (`keccakOutputWeights` of the word weights), which `verify_keccak` takes from the
word weights.
-/

namespace LeanVM.Guest.Functions.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Functions
open LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Iop
open Common Common.Parameters

@[expose] public section

/-- **`keccak_claims`' outcome** on its arguments `[fs0, words, weights]`: from any sponge `S` the
pointer `fs0` names, for the output words `outs` and input words `ins` at `words`, `keccakClaims
outs ins` reads nothing and returns the output words' weights `cs` and the input words' `es`, both
at `weights`, with the sums `dot cs outs` and `dot es ins`, ending at a sponge `S'` with nothing
waiting; the function returns a pointer naming `S'`, then the input sum, then the output sum. -/
def KeccakClaimsOut (rd : Reader) : List E → List E → Prop
  | [fs0, words, weights], rets =>
      ∀ S : KeccakState, PtrOf rd fs0 S → ∀ outs ins : List E, outs.length = keccakOutputWords →
        ins.length = keccakInputWords → ReadsAt rd words (outs ++ ins) →
        ∃ (cs es : List E) (S' : KeccakState) (t' : E), cs.length = keccakOutputWords ∧
          es.length = keccakInputWords ∧ ReadsAt rd weights (cs ++ es) ∧
          RunsTo (keccakClaims outs ins) ⟨S, []⟩ []
            ((keccakOutputWeights cs, dot cs outs), (es, dot es ins)) ⟨S', []⟩ ∧
          PtrOf rd t' S' ∧ rets = [t', dot es ins, dot cs outs]
  | _, _ => False

/-- **`keccak_claims` is sound**: its relation implies `KeccakClaimsOut`. -/
def keccak_claims_SpecP (P : Program) (rd : Reader) : Prop :=
  ∀ args rets, P.Rel rd fn_idx% «keccak_claims» args rets → KeccakClaimsOut rd args rets

end
end LeanVM.Guest.Functions.VerifySub
