/-
  Iop.Statement.Interface.ExtractorAgrees

  A polynomial commitment scheme's extractor agreeing with a list decoder of its words on the
  opening's good runs: the form in which the knowledge-soundness transfer from WHIR's extractor to
  the scheme's consumes a scheme.
-/

module

public import Iop.Statement.Interface.WhirSound

/-!
# The scheme's extractor agrees with the list decoder

WHIR's extractor (Theorem 7.5) list decodes the root's word and keeps the one candidate consistent with the out-of-domain claim; a scheme's own extractor (`PolyCommitment.ext`) reads the opening's transcript instead. **They agree on good runs** (`PolyCommitment.ExtractorAgrees C dec`): for every claim `c` among the opening's claims, at admissible sizes, at most `maxClaims` of them with multiaffine weights, after any history whose only commitment is the root, where `q` is the only stack `dec` lists for the root's word that satisfies `c`, the opening has a specification, every group within `err` after its grind and entry error `entryError μ R J` for `J` claims, whose returns in an invalid state are runs on which the scheme's extractor returns `q`. The good runs are those that return in that invalid state; the knowledge-soundness transfer (`snark`'s `ExtractorTransfer`) charges the rest round by round, within the same per-round error. A sound scheme whose words `dec` lists has it (`PolyCommitment.extractorAgrees_of_sound`, `Iop/Interface/ExtractorAgrees.lean`).

**A scheme ready for WHIR's compiler with its extractor** (`PolyCommitment.WhirReady C dec`): in WHIR's sense with `dec` (`WhirSound`), its extractor agreeing with `dec`, and the out-of-domain sample's error of the list below `1` and, after its grind, within `err`. A sound scheme whose words `dec` lists, whose opening samples before it accepts and grinds at most `64` bits, is one (`PolyCommitment.whirReady_of_sound`).
-/

@[expose] public section

namespace Iop

open Common.Parameters
open Iop.PolyCommitment (oodError)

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
        (C.entryError μ R claims.length) 0)

/-- **A scheme ready for WHIR's compiler with its extractor**: in WHIR's sense with the list
decoder `dec`, its extractor agreeing with `dec` on good runs, and the out-of-domain sample of the
list's candidates below `1` and, after its grind, within `err`. -/
structure PolyCommitment.WhirReady (C : PolyCommitment) (dec : ListDecoder) : Prop where
  /-- A scheme in WHIR's sense. -/
  whirSound : C.WhirSound dec
  /-- Its extractor agrees with the list decoder on good runs. -/
  agrees : C.ExtractorAgrees dec
  /-- The OOD error of the list is below `1`. -/
  ood_lt_one : ∀ {μ R : ℕ}, C.Admissible μ R → oodError (C.listMax μ R) μ < 1
  /-- The OOD error of the list, after the root's out-of-domain grind, is within `err`. -/
  ood_row : ∀ {μ R : ℕ}, C.Admissible μ R →
    (2 : ENNReal)⁻¹ ^ C.oodGrind * oodError (C.listMax μ R) μ ≤ C.err

end Iop

end
