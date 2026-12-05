/-
  Rv64mcFaithful.ProofF.Main.Fits

  **`main`'s budget facts, bundled.** Every allocation in `main` whose null result halts is a `HeapStop` at
  `decodeP` only when the allocation fits `main`'s peak; each part takes the one fact it needs. `MainFits` gathers
  them, one field per halt, so `total` takes one hypothesis. It is proved apart (`FitsBudget.mainFits`, on the
  `BoolVerdict` side) and discharged only in `TotalImage`.

  ## Main definitions

  * `MainFits`: the budget facts of `main`'s halts
-/

import Rv64mcFaithful.ProofF.Main.P3Defs

namespace Rv64mc.ProofF.Main

/-- **`main`'s budget facts**, one field per halt on a null allocation (or per call whose room it needs). -/
structure MainFits : Prop where
  /-- `Bytecode::new` on the fresh heap (P1). -/
  new : NewFits
  /-- the stream buffer (label 72, P2). -/
  stream : StreamFits
  /-- the openings' outer vector (P3's head). -/
  phases : PhasesFits
  /-- a phase's paths' vector (halt 189). -/
  paths : PathsFits
  /-- a leaf (halt 219). -/
  leaf : LeafFits
  /-- a path's siblings (halt 256). -/
  sibs : SibsFits
  /-- `walk`'s allowance (P4). -/
  walk : WalkFits

end Rv64mc.ProofF.Main
