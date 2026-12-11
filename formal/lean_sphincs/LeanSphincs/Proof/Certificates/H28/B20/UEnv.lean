module

public import LeanSphincs.Proof.Certificates.H28.B20.UData

@[expose] public section

namespace leanSphincs.Security.Unified

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

theorem envExc_h28_b20_ok : checkPoisEnv 144 28 20 16 10 340000 envExc_h28_b20 = true := by decide +kernel
theorem envDelta_h28_b20_ok : checkPoisEnv 144 28 20 16 10 340000 envDelta_h28_b20 = true := by decide +kernel
theorem cover_h28_b20_ok : checkIntervalsCover 5553492967727470354312102768816222653927344 1 intervals_h28_b20 = true := by decide +kernel

end leanSphincs.Security.Unified
