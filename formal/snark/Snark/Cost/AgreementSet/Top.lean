module

public import Snark.Cost.AgreementSet.Replay
import all Snark.EndToEnd.Sound.SkelPairs
import all Snark.Extraction.AgreementSet.TopC
import all Snark.Verifier.Phases
import all Snark.Extraction.AgreementSet.Lite
public import Snark.Extraction.AgreementSet.Lite

/-!
# The agreement-set extractor, compiled

`extractL` (`Extraction/AgreementSet/Lite.lean`), compiled on top of the descent's and the replay's
functions (`Cost/AgreementSet/Descent.lean`, `Cost/AgreementSet/Replay.lean`): the decoders of the announced sizes and
of the opening's trace on the lite layout, the body's skeleton, every root's word (its leaves
inverted through the transcript's compiled index, `leavesOf`), the finish, and the top
(`extractLC`). The chain starts after the shared one (`Cost/Extractor/Top.lean`), whose compiled
functions it reuses.
-/

namespace LeanVM.Cost.AgreementSet

open LeanVM.Cost LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Extraction.AgreementSet LeanVM.Protocol.EndToEnd.Sound LeanVM.Extraction.Fast LeanVM.Protocol.Verifier
open Common LeanVM.Protocol.Whir.Sound

public section

cost_compile decSizesLC := decSizesL

cost_compile skBodyLC := skBodyL

cost_compile decBodyLC := decBodyL

cost_compile laneRowC := laneRow

cost_compile laneRowsC := laneRows

cost_compile leavesAtC := leavesAt

cost_compile wordArrOfC := wordArrOf

cost_compile finishLC := finishL

cost_compile extractLC := extractL

end

end LeanVM.Cost.AgreementSet
