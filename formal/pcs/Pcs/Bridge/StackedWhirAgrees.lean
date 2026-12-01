/-
  Pcs.Bridge.StackedWhirAgrees

  Stacked WHIR's opening extractor agrees with its list decoder on the opening's good runs
  (`Pcs.Statement.StackedWhirAgrees`).
-/

module

public import Pcs.Statement.StackedWhirAgrees
public import Pcs.Bridge.StackedWhirPaper
public import Iop.Interface.ExtractorAgrees

/-!
# Stacked WHIR's extractor agrees with its list decoder

`stackedWhirAgrees_holds`: where pcs's contract holds, stacked WHIR is sound
(`stackedWhir_sound`) and `stackedDecoder thr` lists its candidates
(`stackedDecoder_decodes`), so its extractor agrees with the decoder
(`PolyCommitment.extractorAgrees_of_sound`).

`stackedWhirPaperReady_holds`: with its opening drawing the batching challenge first and grinding at most `64` bits (`verifyStackedOpening_samples`, `verifyStackedOpening_grind_le`), it is ready for WHIR's compiler with that extractor (`PolyCommitment.paperReady_of_sound`).
-/

namespace Pcs

@[expose] public section

/-- **Stacked WHIR's extractor agrees with its list decoder**: `StackedWhirAgrees`. -/
theorem stackedWhirAgrees_holds : StackedWhirAgrees := fun _ _ _ hs ↦
  Iop.PolyCommitment.extractorAgrees_of_sound (stackedWhir_sound hs) (stackedDecoder_decodes hs)

/-- **Stacked WHIR is ready for WHIR's compiler with its extractor**: `StackedWhirPaperReady`. -/
theorem stackedWhirPaperReady_holds : StackedWhirPaperReady := fun _ _ _ hs ↦
  Iop.PolyCommitment.paperReady_of_sound (stackedWhir_sound hs) (stackedDecoder_decodes hs)
    (fun _ _ _ h ↦ verifyStackedOpening_samples h) fun _ _ _ _ _ h ↦ verifyStackedOpening_grind_le h

end

end Pcs
