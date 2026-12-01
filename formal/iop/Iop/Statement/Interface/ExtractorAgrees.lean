/-
  Iop.Statement.Interface.ExtractorAgrees

  A polynomial commitment scheme's extractor agreeing with a list decoder of its words on the
  opening's good runs: the form in which the knowledge-soundness transfer from WHIR's extractor to
  the scheme's consumes a scheme.
-/

module

public import Iop.Statement.Interface.PaperSound

/-!
# The scheme's extractor agrees with the list decoder

WHIR's extractor (Theorem 7.5) list decodes the root's word and keeps the one candidate consistent with the out-of-domain claim; a scheme's own extractor (`PolyCommitment.ext`) reads the opening's transcript instead. **They agree on good runs** (`PolyCommitment.ExtractorAgrees C dec`): for every claim `c` among the opening's claims, at admissible sizes, at most `maxClaims` of them with multiaffine weights, after any history whose only commitment is the root, where `q` is the only stack `dec` lists for the root's word that satisfies `c`, the opening has a specification, every group within `err` after its grind and lead `lead μ R J` for `J` claims, whose returns in doom are runs on which the scheme's extractor returns `q`. The good runs are those that return in that doom; the knowledge-soundness transfer (`snark`'s `ExtractorTransfer`) charges the rest round by round, within the same per-round error. A sound scheme whose words `dec` lists has it (`PolyCommitment.extractorAgrees_of_sound`, `Iop/Interface/ExtractorAgrees.lean`).
-/

@[expose] public section

namespace Iop

open LeanVM.Parameters Iop.EndToEnd
open Iop.EndToEnd.Front (firstWordC)

/-- **The scheme's extractor agrees with the list decoder `dec` on good runs**: see the module
docstring. -/
def PolyCommitment.ExtractorAgrees (C : PolyCommitment) (dec : ListDecoder) : Prop :=
  ∀ {μ R : ℕ}, C.Admissible μ R → ∀ (claims : List StackClaim) (c : StackClaim), c ∈ claims →
    claims.length ≤ C.maxClaims → (∀ c' ∈ claims, IsMultiaffine μ c'.1) →
    ∀ (h₀ : List Ev) (W : Word) (q : Column μ),
      OnlyRoot (C.rootShape μ R).1 (C.rootShape μ R).2 (commits h₀) →
      firstWordC (commits h₀) = some W → q ∈ dec μ R W → StackClaim.Holds μ c q →
      (∀ q' ∈ dec μ R W, StackClaim.Holds μ c q' → q' = q) →
      Nonempty (Spec (C.opening μ R claims) (fun h ↦ h = h₀)
        (fun _ h ↦ ∃ l, h = h₀ ++ l ∧ C.ext μ R claims h₀ l = some q) C.err
        (C.lead μ R claims.length) 0)

end Iop

end
