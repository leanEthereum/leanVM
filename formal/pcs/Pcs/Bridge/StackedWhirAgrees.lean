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
-/

namespace Pcs

@[expose] public section

/-- **Stacked WHIR's extractor agrees with its list decoder**: `StackedWhirAgrees`. -/
theorem stackedWhirAgrees_holds : StackedWhirAgrees := fun _ _ _ hs ↦
  Iop.PolyCommitment.extractorAgrees_of_sound (stackedWhir_sound hs) (stackedDecoder_decodes hs)

end

end Pcs
