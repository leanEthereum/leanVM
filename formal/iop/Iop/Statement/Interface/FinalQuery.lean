/-
  Iop.Statement.Interface.FinalQuery

  A verifier program's final query: what lets a Fiat-Shamir extractor read the adversary's
  transcript alone.
-/

module

public import Iop.Statement.Verifier.Program

/-!
# The final query

**A final query of error `δ`** (`FinalQuery`): a proof of work of `bits` bits, a challenge `c`, and then a first opening at positions beginning with `pos c` (`OpensFirstAt`). A proof fixes its openings' positions, so a uniform answer to the proof of work's permutation that the adversary never queried passes it with probability at most `δ` (`2^-min(bits, 64)` times the chance that `pos c` is a prefix of given positions). An IOP whose verifier ends in a final query after a cut (`Iop.FinalCut`, `Snark/Statement/Compiler/Bcs.lean`) has an extractor reading the adversary's transcript alone: if the transcript misses a permutation the cut runs through, then the final proof of work's permutation is the verifier's, fresh.
-/

@[expose] public section

namespace Iop

open LeanVM.Parameters

/-- **The first opening of a program is at positions beginning with `T`**, on every path: before
it the program reads, draws challenges and checks proofs of work, but neither returns nor
commits. -/
inductive OpensFirstAt (T : List ℕ) {α : Type} : VerifierProgram α → Prop where
  | fail : OpensFirstAt T .fail
  | read {k : E → VerifierProgram α} : (∀ x, OpensFirstAt T (k x)) → OpensFirstAt T (.read k)
  | sample {k : E → VerifierProgram α} : (∀ c, OpensFirstAt T (k c)) → OpensFirstAt T (.sample k)
  | grind {b : ℕ} {k : VerifierProgram α} : OpensFirstAt T k → OpensFirstAt T (.grind b k)
  | query {i : ℕ} {ps : List ℕ} {k : List (List K) → VerifierProgram α} :
      T <+: ps → OpensFirstAt T (.query i ps k)

open Classical in
/-- **A final query of error `δ`**: the program is a proof of work of `bits` bits, then a challenge
`c`, after which its first opening is at positions beginning with `pos c`; and for any positions
`L`, `2^-min(bits, 64)` times the probability that a uniform challenge's `pos c` is a prefix of `L`
is at most `δ`. -/
def FinalQuery (δ : ENNReal) (t : VerifierProgram Unit) : Prop :=
  ∃ (bits : ℕ) (pos : E → List ℕ) (k : E → VerifierProgram Unit),
    t = .grind bits (.sample k) ∧ (∀ c, OpensFirstAt (pos c) (k c)) ∧
    ∀ L : List ℕ, (2 : ENNReal)⁻¹ ^ min bits 64 *
      (((Finset.univ.filter fun c : E ↦ pos c <+: L).card : ENNReal) / Fintype.card E) ≤ δ

end Iop

end
