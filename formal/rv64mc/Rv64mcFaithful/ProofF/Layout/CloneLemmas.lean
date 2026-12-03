/-
  Rv64mcFaithful.ProofF.Layout.CloneLemmas

  **What a `Vec`, a term and a `Form` read, and how they are built**: moved to `Shared/Lemmas/Layout.lean`, under the
  same names (`InBlocks`, `ArrH`, `VecAtH.move`, `formAtH_move`, `formAtH_congr`, `VecAtH.arr`, `VecAtH.of_arr`,
  `formSliceAtH_arr`, `ArrH.keepF`, ...). This module re-exports it beside `Layout/Defs.lean` for its importers.
-/

import Rv64mcFaithful.ProofF.Layout.Defs
import Rv64mcFaithful.ProofF.Shared.Lemmas.Layout
