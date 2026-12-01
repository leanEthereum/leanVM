module

public import X86.Pilot.PairValuesWitArith
public import X86.Pilot.Memset

/-!
# `keccak_gkr::table::pair_values` (`Table_pair_values`): `Witness`'s start (36 to 53, 245, 155 or 261)

`e36`: `n_blocks` nonzero (the trap refuted from `WitPre.nb0`); past the segments, the rows zeroed by `memset` (to
155) or none (to the tail); a written block (to 53) or a padding block (to 245).
-/

namespace X86.Pilot.PairValuesWit

open X86.Sym X86.Code.F.Table_pair_values_4db91217 X86.Pilot.PairValuesModel X86.Pilot.PairValuesDefs
open X86.Pilot.PairValuesWalks X86.Pilot.PairValuesKit X86.Pilot.PairValuesEntryDefs X86.Pilot.PairValuesWitArith
open X86.Pilot.PairValuesCongr (word_keepW rows_el Xo)

@[expose] public section

variable [XHostV]

end

end X86.Pilot.PairValuesWit
