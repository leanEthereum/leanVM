/-
  Iop.Statement.Interface.OpeningCut

  A polynomial commitment scheme's opening cut before its final query: the contract that lets a
  Fiat-Shamir extractor read the adversary's transcript alone.
-/

module

public import Iop.Statement.Interface.PolyCommitment

/-!
# The opening's final query

**The opening's final query** (`OpeningCut`, `FinalQuery`): the opening is a cut, returning the extractor's data and the program left, followed by that program, which is a proof of work of `bits` bits, a challenge `c`, and then a first opening at positions beginning with `pos c`. A proof fixes its openings' positions, so a uniform answer to the proof of work's permutation that the adversary never queried passes it with probability at most `δ` (`2^-min(bits, 64)` times the chance that `pos c` is a prefix of given positions). This is what lets the extractor read the adversary's transcript alone: if the transcript misses a permutation the cut runs through, then the final proof of work's permutation is the verifier's, fresh.
-/

@[expose] public section

namespace LeanVM.Protocol.Compiler

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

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

/-- **The opening cut before its final query**, of the scheme `C`: the cut of the opening of
claims at sizes `(μ, R)`, returning the extractor's data and the program left, and the extractor
from the data and the words committed up to the cut. -/
structure OpeningCut (C : PolyCommitment) where
  /-- What the extractor keeps of the cut's run. -/
  Data : Type
  /-- The opening up to its final query. -/
  cut : ℕ → ℕ → List StackClaim → VerifierProgram (Data × VerifierProgram Unit)
  /-- The extractor on the cut's data and the words committed up to it. -/
  extract : (μ R : ℕ) → Data → List (ℕ × ℕ × Word) → Option (Column μ)

/-- **The cut is the opening's**, with a final query of error `δ` left, and the scheme's extractor
reads only what the cut returns: the opening is the cut then the program it returns; at admissible
sizes that program is a final query of error `δ`; and on a run of the cut returning `d` then of
`d`'s program, the scheme's extractor (`PolyCommitment.ext`) is `extract` on `d` and the words
committed up to the cut. -/
structure OpeningCut.Sound {C : PolyCommitment} (K : OpeningCut C) (δ : ENNReal) : Prop where
  /-- The opening is the cut, then the program left. -/
  opening_eq : ∀ μ R claims, C.opening μ R claims = (K.cut μ R claims).bind fun d ↦ d.2
  /-- The program left is a final query. -/
  finalQuery : ∀ {μ R : ℕ} {claims : List StackClaim} {l : List Ev}
    {d : K.Data × VerifierProgram Unit}, C.Admissible μ R →
    (K.cut μ R claims).after l = some (.ret d) → FinalQuery δ d.2
  /-- The scheme's extractor reads the cut's data and the words up to the cut. -/
  extract_eq : ∀ {μ R : ℕ} {claims : List StackClaim} {h₀ l₁ l₂ : List Ev}
    {d : K.Data × VerifierProgram Unit}, C.Admissible μ R →
    (K.cut μ R claims).after l₁ = some (.ret d) → d.2.after l₂ = some (.ret ()) →
    C.ext μ R claims h₀ (l₁ ++ l₂) = K.extract μ R d.1 (commits (h₀ ++ l₁))

end LeanVM.Protocol.Compiler

end
