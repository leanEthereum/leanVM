/-
  Theory.Snark.Compiler.Cost

  The query cost of a verifier program: a budget calculus on the verifier language that bounds the
  number of hash and permutation calls of every compiled run.
-/

module

public import Spec.Iop.Verifier.Program

/-!
# The query cost of a verifier program

The compiled run (`Iop.run`) makes, per node of the program,

* `read`: one absorption, which permutes the sponge (one call) when four scalars wait;
* `sample`: one permutation, none when a proof of work drew its challenge;
* `grind`: one absorption, then one permutation (`absorbNonce`);
* `commit`: two absorptions;
* `query i ps`: per position, one hash for the leaf and one per level of its path;
* `ret`, `fail`: none.

A permutation forced by an absorption empties the four waiting scalars, so at most one absorption
in four forces one. The cost is counted in quarters of a call: a read costs `1`, a sample `4`, a
proof of work `5`, a commitment `2`, and an opening of `k` positions `4 · k · (1 + height)`.
`VerifierProgram.Costs height p n Q`: every commitment `p` reads has height at most `height`, every
run of `p` costs at most `n` quarters, and every value `p` returns satisfies `Q`;
`VerifierProgram.CostLE height p n` is the cost without a postcondition. A program of cost `n`,
seeded by one hash and one permutation, makes at most `2 + n / 4` calls
(`Snark/Rom/Cost.lean`).
-/

@[expose] public section

namespace Iop.VerifierProgram

variable {α : Type}

/-- The cost of opening `k` positions of a commitment of height at most `height`, in quarters:
`k · (1 + height)` hash queries. -/
def openCost (height k : Nat) : Nat := 4 * (k * (1 + height))

/-- **The cost of a program**, in quarters of a query. `Costs height p n Q`: every commitment of
`p` has height at most `height` and rows of at most `64` words, every run of `p` costs at most `n`
(a read `1`, a sample `4`, a proof of work `5`, a commitment `2`, an opening of `k` positions
`openCost height k`), and every value `p` returns satisfies `Q`. -/
def Costs (height : Nat) : VerifierProgram α → Nat → (α → Prop) → Prop
  | ret a, _, Q => Q a
  | fail, _, _ => True
  | read k, n, Q => 1 ≤ n ∧ ∀ x, Costs height (k x) (n - 1) Q
  | sample k, n, Q => 4 ≤ n ∧ ∀ c, Costs height (k c) (n - 4) Q
  | grind _ k, n, Q => 5 ≤ n ∧ Costs height k (n - 5) Q
  | commit h _ r k, n, Q => h ≤ height ∧ r ≤ 64 ∧ 2 ≤ n ∧ Costs height k (n - 2) Q
  | query _ ps k, n, Q => openCost height ps.length ≤ n ∧
      ∀ rows, Costs height (k rows) (n - openCost height ps.length) Q

/-- **The cost of a program, without a postcondition**: every run of `p` costs at most `n`, every
commitment having height at most `height`. -/
def CostLE (height : Nat) (p : VerifierProgram α) (n : Nat) : Prop := Costs height p n fun _ ↦ True

end Iop.VerifierProgram

end
