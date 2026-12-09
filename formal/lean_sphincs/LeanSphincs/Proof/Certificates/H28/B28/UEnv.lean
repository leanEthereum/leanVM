module

public import LeanSphincs.Proof.Certificates.H28.B28.UData

@[expose] public section

namespace leanSphincs.Security.Unified

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

theorem envExc_h28_b28_ok : checkPoisEnv 144 28 28 16 10 32610000 envExc_h28_b28 = true := by decide +kernel
theorem envDelta_h28_b28_ok : checkPoisEnv 144 28 28 16 10 32610000 envDelta_h28_b28 = true := by decide +kernel
theorem cover_h28_b28_ok : checkIntervalsCover 11150372599265311570767859136324180752990207 1 intervals_h28_b28 = true := by decide +kernel

end leanSphincs.Security.Unified
