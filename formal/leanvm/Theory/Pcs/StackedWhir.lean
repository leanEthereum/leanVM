/-
  Theory.Pcs.StackedWhir

  The stacked WHIR opening as a polynomial commitment scheme of the interface `iop` states
  (`Iop.PolyCommitment`), its list decoder, and what it is to meet the interface.
-/

module

public import Theory.Pcs.Scheme
public import Theory.Iop.Interface.WhirSound

/-!
# Stacked WHIR as a polynomial commitment scheme

`stackedWhir thr listMax ext` is the interface (`Iop.PolyCommitment`) filled with the stacked opening at the level-0 threshold `thr`, the list bound `listMax` and the opening extractor `ext`: the commitment `commitStack`, one level-0 word of `2^(μ − 6 + R)` leaves of `2^6` words, of which a proof carries the last `lanes`, for a stack that fits `lanes` (`StackFits`: at most `2^6` lanes, its cells from `lanes · 2^(μ − 6)` on zero); the opening `verifyStackedOpening` of at most `maxStackedClaims` claims; the honest word `stackWordFast` and opening `openingByWeights`; the candidates `Candidates μ R (thr μ R)`; the lead `(J − 1)·L/|E|` of the batching challenge (`eBatchOf`), the error `εmsg = 2^-125`, and the OOD grind `oodGrindingBits = 15`. Its list decoder `stackedDecoder thr` lists the candidates at the threshold.

* `StackedWhirSound`: for some threshold, list bound and extractor that meet pcs's own contract `StackedOpeningSoundWith` (so the list bound is the contract's: `C(L, 2)·μ ≤ 2^18` and `(maxStackedClaims + 1)·L ≤ 2^16` at every admissible shape, and the opening is round-by-round knowledge sound at that threshold), stacked WHIR is sound (`PolyCommitment.Sound`) and a scheme in WHIR's sense with its list decoder (`PolyCommitment.WhirSound`).
* `StackedWhirComplete`: at every threshold, list bound and extractor, stacked WHIR is complete (`PolyCommitment.Complete`).
-/

@[expose] public section

namespace Pcs

open Common.Parameters Pcs.Parameters Pcs.Verifier
open Pcs.Prover (stackWordFast openingByWeights)

/-- **Stacked WHIR as a polynomial commitment scheme**, at the level-0 threshold `thr`, with the
list bound `listMax` and the opening extractor `ext`. -/
noncomputable def stackedWhir (thr listMax : ℕ → ℕ → ℕ) (ext : OpeningExtractor) :
    Iop.PolyCommitment where
  Admissible := Whir.Admissible
  commit := commitStack
  rootShape μ R := (μ - laneBits + R, 2 ^ laneBits)
  rootRow _ _ lanes := lanes
  FitsLanes := StackFits
  opening := verifyStackedOpening
  maxClaims := maxStackedClaims
  word μ R q := stackWordFast μ R q.values.toArray
  honestOpening μ R q := openingByWeights μ R q.values.toArray
  cands μ R W := Candidates μ R (thr μ R) W
  listMax := listMax
  ext := ext
  entryError μ R J := eBatchOf J (listMax μ R)
  err := εmsg
  oodGrind := Whir.oodGrindingBits

open Classical in
/-- **Stacked WHIR's list decoder** at the threshold `thr`: the candidates of the word, listed. -/
noncomputable def stackedDecoder (thr : ℕ → ℕ → ℕ) : Iop.ListDecoder := fun μ R W ↦
  if h : (Candidates μ R (thr μ R) W).Finite then h.toFinset.toList else []

/-- **Stacked WHIR meets the interface's soundness contracts**: for some level-0 threshold, list bound and opening extractor meeting pcs's contract (`StackedOpeningSoundWith`, which bounds the list), it is sound by list decoding and a scheme in WHIR's sense with its list decoder. -/
def StackedWhirSound : Prop :=
  ∃ (thr listMax : ℕ → ℕ → ℕ) (ext : OpeningExtractor),
    StackedOpeningSoundWith thr listMax ext ∧
    (stackedWhir thr listMax ext).Sound ∧
    (stackedWhir thr listMax ext).WhirSound (stackedDecoder thr)

/-- **Stacked WHIR is complete** at every level-0 threshold, list bound and opening extractor. -/
def StackedWhirComplete : Prop :=
  ∀ (thr listMax : ℕ → ℕ → ℕ) (ext : OpeningExtractor), (stackedWhir thr listMax ext).Complete

end Pcs

end
