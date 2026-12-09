module

public import LeanSphincs.Proof.Certificates.H28.B28.UData

@[expose] public section

namespace leanSphincs.Security.Unified

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

theorem intervals_h28_b28_10_ok : intervals_h28_b28_10.all (checkInterval 144 36 28 28 16 10 32610000 envExc_h28_b28 envDelta_h28_b28 excTabs_h28_b28 nearTabs_h28_b28 p1Tabs_h28_b28 deltaCands_h28_b28) = true := by decide +kernel
theorem intervals_h28_b28_11_ok : intervals_h28_b28_11.all (checkInterval 144 36 28 28 16 10 32610000 envExc_h28_b28 envDelta_h28_b28 excTabs_h28_b28 nearTabs_h28_b28 p1Tabs_h28_b28 deltaCands_h28_b28) = true := by decide +kernel

end leanSphincs.Security.Unified
