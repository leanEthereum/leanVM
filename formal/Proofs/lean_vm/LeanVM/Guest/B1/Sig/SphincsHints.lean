/-
  LeanVM.Guest.B1.Sig.SphincsHints

  A leanSPHINCS signature's hints, as `verify_lean_sphincs` and its layers' calls pop them.
-/

module

public import LeanVM.Guest.B1.Sig.SphincsPops
public import Spec.Guest.Prover
import Mathlib.Data.List.GetD
import Mathlib.Tactic.IntervalCases

/-!
# A leanSPHINCS signature's hints, in the guest's order

`Prover.sphincsHints` pushes a signature's hints stream by stream in the order `verify_lean_sphincs`
pops them: the claim's hint, the randomizer, the digest's unused bits, the streams' edges, the index's
pieces and windows, the FORS windows, the FORS key's grid, each FORS tree's secret, siblings and `Q`
cells, then per layer its path's siblings, then its call's entries (the counter's bytes, the key's grid,
the digits, every chain's start), then the top layer's `Q` cells. The check's expected pops (`sphEx`),
each call's entries (`spLayerPops`) spliced in, are in that order. The names' runs then spell the hints
(`HonestPops`) exactly when the words the check pops are the signature's: what the honest words prove.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.Ref

@[expose] public section

/-! ## The hints' layout -/

/-- Where the layers' entries begin among the hints: the eight single entries, three per FORS tree. -/
def spHintBase : ℕ := 8 + 3 * spTrees

/-- **The signature's hints in the guest's pop order**: the check's pops, each layer's call's four
entries included. -/
abbrev sphSegPops (pk : Sphincs.PublicKey) (m : HashSig.Message) (σ : Sphincs.Signature) : List Pop :=
  Prover.sphincsHints pk m σ

/-- **Layer `l`'s call's entries** among the hints, after its path's siblings. -/
def spLayerPops (pk : Sphincs.PublicKey) (m : HashSig.Message) (σ : Sphincs.Signature) (l : ℕ) : List Pop :=
  ((Prover.sphincsHints pk m σ).drop (spHintBase + 5 * l + 1)).take 4

/-- **The names' runs spell the signature's hints**: the check's expected pops, the layers' calls'
entries spliced in, are the hints. -/
def HonestPops (ρ : SphName → E) (pk : Sphincs.PublicKey) (m : HashSig.Message) (σ : Sphincs.Signature) :
    Prop :=
  expPops ρ sphEx [spLayerPops pk m σ 0, spLayerPops pk m σ 1, spLayerPops pk m σ 2] = sphSegPops pk m σ

end
end LeanVM.Guest.B1.Sig
