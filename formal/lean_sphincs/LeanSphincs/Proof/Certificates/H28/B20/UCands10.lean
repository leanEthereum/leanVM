module

public import LeanSphincs.Proof.Certificates.H28.B20.UData

@[expose] public section

namespace leanSphincs.Security.Unified

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

theorem deltaCands_h28_b20_10_ok : deltaCands_h28_b20_10.all (checkDeltaCand 144 28 20 16 10 envDelta_h28_b20) = true := by decide +kernel

end leanSphincs.Security.Unified
