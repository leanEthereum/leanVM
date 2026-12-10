module

public import LeanSphincs.Proof.Certificates.H28.B20.UData

@[expose] public section

namespace leanSphincs.Security.Unified

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

theorem intervals_h28_b20_16_ok : intervals_h28_b20_16.all (checkInterval 144 36 28 20 16 10 340000 envExc_h28_b20 envDelta_h28_b20 excTabs_h28_b20 nearTabs_h28_b20 p1Tabs_h28_b20 deltaCands_h28_b20) = true := by decide +kernel
theorem intervals_h28_b20_17_ok : intervals_h28_b20_17.all (checkInterval 144 36 28 20 16 10 340000 envExc_h28_b20 envDelta_h28_b20 excTabs_h28_b20 nearTabs_h28_b20 p1Tabs_h28_b20 deltaCands_h28_b20) = true := by decide +kernel

end leanSphincs.Security.Unified
