module

public import Spec.Schemes.LeanPcsProver
public import Mathlib.Data.Nat.Notation

/-!
# The view of an opening that a mask cancels

What an opening of leanPCS shows of the committed words besides what it computes from the folded
table: the claim's value and the commitment's out-of-domain value, the round polynomials of level
`0`, the folded table, and the rows of level `0` at the queried positions. `ViewVanishes` says
that all of them are zero, in the terms of the honest prover (`LeanPcs.Prover.proveWhir`,
`groundFoldRounds`, `commit`).
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanVM.Parameters LeanVM.Protocol.Verifier
open LeanVM.Prover (prodRound foldPairsA basisTableA stackTableA stackWordFast ClaimDesc)

/-- A table after fold rounds at the challenges `αs`, each folding the low coordinate, as
`LeanVM.Prover.prodFold` folds the weight and the folded polynomial. -/
def foldedTable (αs : List E) (table : Array E) : Array E :=
  αs.foldl (fun table α ↦ foldPairsA α table) table

/-- **The view of level `0` vanishes** for `2^N` words, at the claim's point `P`, the
out-of-domain point `z`, the fold challenges `αs` of level `0` and the query positions `Q`, at the
rate exponent `R`:

* the words' multilinear extension is zero at `P` and at `z`;
* each round polynomial of level `0` is zero, for the weight `eq(P, ·) + ε eq(z, ·)` of every
  batching challenge `ε`;
* the folded table, which the rest of the opening is computed from, is zero;
* the row of level `0` at each position of `Q` is zero. -/
structure ViewVanishes (N R : ℕ) (P z αs : List E) (Q : List ℕ) (words : Vector K (2 ^ N)) :
    Prop where
  /-- The claim's value. -/
  value : multilinearEval (words.toList.map ofK) P = 0
  /-- The commitment's out-of-domain value. -/
  oodValue : multilinearEval (words.toList.map ofK) z = 0
  /-- The round polynomials of level `0`. -/
  rounds : ∀ (ε : E) (i : ℕ), i < αs.length →
    prodRound (foldedTable (αs.take i) (basisTableA N [1, ε] [.ood P 0, .ood z 0]),
      foldedTable (αs.take i) (stackTableA N words.toArray)) = [0, 0, 0]
  /-- The folded table. -/
  folded : foldedTable αs (stackTableA N words.toArray) = Array.replicate (2 ^ (N - αs.length)) 0
  /-- The opened rows. -/
  rows : ∀ q ∈ Q, stackWordFast N R words.toArray q = List.replicate 64 0

end LeanPcs.Zk

end
