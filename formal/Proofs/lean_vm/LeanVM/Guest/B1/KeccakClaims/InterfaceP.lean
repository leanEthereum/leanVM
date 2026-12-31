/-
  LeanVM.Guest.B1.KeccakClaims.InterfaceP

  B1 of `keccak_claims`: the `KECCAK` table's claims on its output and input words, batched into
  the claims the Keccak reduction takes, and the statement of its soundness.
-/

module

public import LeanVM.Guest.B1.Common.Sponge
public import LeanVM.Guest.Data.NameStrings

/-!
# `keccak_claims`: the interface

`keccak_claims(r_word, words, weights)` (`LeanVM/Guest/Program/`) is the specification's
`keccakClaims` under the challenge `rWord`, which `verify_tables` draws: its powers weigh the output
words from `rWord^0` and the input words from `rWord^keccakOutputWords`; it writes the output words'
weights at `weights`, the input words' after them, and returns the two weighted sums of the table's
word evaluations at `words` (output words, then input words): `Σ rWord^(keccakOutputWords + v) in_v`,
then `Σ rWord^w out_w`. The specification's output claim weighs the output's bits
(`keccakOutputWeights` of the word weights), which `verify_keccak` takes from the word weights
(`runsTo_keccakClaims`: from a sponge whose challenge is `rWord`).
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-- **`keccak_claims`' outcome** on its arguments `[rWord, words, weights]`: for the output words
`outs` and input words `ins` at `words`, the output words' weights `cs` and the input words' `es`
are the powers of `rWord`, both at `weights`; the function returns the input sum `dot es ins`,
then the output sum `dot cs outs`. -/
def KeccakClaimsOut (rd : Reader) : List E → List E → Prop
  | [rWord, words, weights], rets =>
      ∀ outs ins : List E, outs.length = keccakOutputWords →
        ins.length = keccakInputWords → ReadsAt rd words (outs ++ ins) →
        ∃ (cs es : List E),
          cs = (powers rWord (keccakOutputWords + keccakInputWords)).take keccakOutputWords ∧
          es = (powers rWord (keccakOutputWords + keccakInputWords)).drop keccakOutputWords ∧
          ReadsAt rd weights (cs ++ es) ∧ rets = [dot es ins, dot cs outs]
  | _, _ => False

/-- **`keccak_claims` is sound**: its relation implies `KeccakClaimsOut`. -/
def keccak_claims_SpecP (P : Program) (rd : Reader) : Prop :=
  ∀ args rets, P.Rel rd fn_idx% «keccak_claims» args rets → KeccakClaimsOut rd args rets

end
end LeanVM.Guest.B1.VerifySub
