module

public import XmssSecurity.Natural
import XmssSecurity.Proof.JointProbeBudget

/-!
# Security of the byte-level leanXMSS end statement

The direct-query bound for arbitrary signing histories implies the specified
lifetime-capped guarantee in the shared lazy-permutation game.
-/

namespace XmssSecurity

/-- The trusted end statement for the 144-bit byte scheme at its specified
lifetime, direct-query budget, and security slack. -/
public theorem leanXmss_rpm_security : LeanXmss.RandomPermutationModel.LeanXmssStronglyUnforgeable :=
  LeanXmss.DerivationTable.endStatement_of_shared
    (LeanXmss.DerivationTable.stronglyUnforgeable_of_meanHashWin
      (fun q _ ↦ LeanXmss.ProgrammedChains.romBound_143 q) LeanXmss.lifetime)

end XmssSecurity
