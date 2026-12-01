module

public import X86.Auto.ViewContract
public import X86.Pilot.ReduceMap

/-!
# `[u128; 2]::try_map(gf2_64::reduce)`: its view contract (`view_contract`)
-/

namespace X86.Auto.ApM

open X86 X86.Pilot X86.Auto

@[expose] public section

view_contract RMap from ReduceMap.Pre ReduceMap.Post ro [iMap]

end

end X86.Auto.ApM
