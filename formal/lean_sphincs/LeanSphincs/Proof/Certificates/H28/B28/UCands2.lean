module

public import LeanSphincs.Proof.Certificates.H28.B28.UData

@[expose] public section

namespace leanSphincs.Security.Unified

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

theorem deltaCands_h28_b28_2_ok : deltaCands_h28_b28_2.all (checkDeltaCand 144 28 28 16 10 envDelta_h28_b28) = true := by decide +kernel

end leanSphincs.Security.Unified
