module

public import XmssSecurity.EndRpm

/-! # Strong unforgeability of leanXMSS in VCVio's permutation model -/

namespace XmssSecurity

/-- The shared VCVio form of the byte-level permutation end statement. -/
public theorem leanXmss_rpm_security_vcv :
    LeanXmss.RandomPermutationModel.LeanXmssStronglyUnforgeableVcv :=
  leanXmssStronglyUnforgeable_iff_vcv.mp leanXmss_rpm_security

end XmssSecurity
