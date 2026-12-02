/-
  Pcs.Statement.StackedWhirAgrees

  Stacked WHIR's opening extractor agreeing with its list decoder on the opening's good runs, in
  the form the knowledge-soundness transfer from WHIR's extractor consumes.
-/

module

public import Pcs.Statement.StackedWhir
public import Iop.Statement.Interface.ExtractorAgrees

/-!
# Stacked WHIR's extractor agrees with its list decoder

`StackedWhirAgrees`: at every level-0 threshold, list bound and opening extractor meeting pcs's contract (`StackedOpeningSoundWith`, which the descent extractor over every near-tuple decoder meets), stacked WHIR's extractor agrees with its list decoder `stackedDecoder thr` on the opening's good runs (`PolyCommitment.ExtractorAgrees`, `Iop.Statement.Interface.ExtractorAgrees`): where exactly one listed candidate of the root's word satisfies a claim, the opening has a specification within `εmsg` per group whose returns in an invalid state are runs on which the extractor returns that candidate.
-/

@[expose] public section

namespace Pcs

/-- **Stacked WHIR's extractor agrees with its list decoder** on the opening's good runs, at
every threshold, list bound and extractor meeting pcs's contract. -/
def StackedWhirAgrees : Prop :=
  ∀ (thr listMax : ℕ → ℕ → ℕ) (ext : OpeningExtractor), StackedOpeningSoundWith thr listMax ext →
    (stackedWhir thr listMax ext).ExtractorAgrees (stackedDecoder thr)

/-- **Stacked WHIR is ready for WHIR's compiler with its extractor** (`PolyCommitment.WhirReady`)
and its list decoder, at every threshold, list bound and extractor meeting pcs's contract. -/
def StackedWhirReady : Prop :=
  ∀ (thr listMax : ℕ → ℕ → ℕ) (ext : OpeningExtractor), StackedOpeningSoundWith thr listMax ext →
    (stackedWhir thr listMax ext).WhirReady (stackedDecoder thr)

end Pcs

end
