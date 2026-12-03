/-
  Rv64mcFaithful.ProofF.Layout.FormEvalBridge

  **Track B's pending `FormAtH` is track L's.** `Layout/FormEval/Defs.lean` states `FormEval.FormAtH` and `TermAtH`
  as a pending copy of `Shared.FormAtH` (`Shared/Repr/Layout.lean`), word for word, so an L post's `FormAtH` is B's.

  Moved from `Shared/Lemmas/FormAlign.lean`, so that `Shared/` imports no track module; the name keeps its namespace,
  `Rv64mc.ProofF.Layout.FormAlign`.

  ## Main results

  * `formAtH_iff`
-/

import Rv64mcFaithful.ProofF.Layout.FormEval.Defs
import Rv64mcFaithful.ProofF.Shared.Repr.Layout

namespace Rv64mc.ProofF.Layout.FormAlign

open RiscvZkvm.Rv64 Rv64mc.Heap.Llff LeanVM.Protocol.Verifier

/-- **B's pending `FormAtH` is L's.** -/
theorem formAtH_iff {m : MachineState} {a : Word} {f : Form} {bs : List Hole} :
    FormEval.FormAtH m a f bs ↔ Shared.FormAtH m a f bs := Iff.rfl

end Rv64mc.ProofF.Layout.FormAlign
