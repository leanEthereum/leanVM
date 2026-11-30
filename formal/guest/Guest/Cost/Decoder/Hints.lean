module

public import Guest.Cost.Decoder.Readers
public import Guest.Functions.Main.Aggregate
import all Guest.Functions.Main.Aggregate

/-!
# The guest decoder's compiled chain: the batching's hints

`aggregate_claims`' hints off its valuation and the memory (`aggHints`: the sumcheck's rounds at
`bc_sumcheck_msgs`, the bytecode's value `bc_star_hint`).
-/

namespace LeanVM.Cost.Decoder

open LeanVM.Cost LeanVM.Parameters LeanVM.Guest.Core LeanVM.Guest.Functions LeanVM.Guest.Functions.Main
open LeanVM.Protocol.Verifier LeanVM.Node

@[expose] public section

cost_compile digestMemAtC := LeanVM.Guest.Functions.Digest.memAt
cost_compile aggRoundsC := aggRounds
cost_compile aggHintsC := aggHints

end

end LeanVM.Cost.Decoder
