module

public import XmssSecurity.Rpm
public import XmssSecurity.Natural

@[expose] public section

namespace XmssSecurity

/-- **leanXMSS in the random-permutation model** (`LeanXmssStronglyUnforgeable`): an adversary that
itself makes at most `q` calls of `π` and `π⁻¹` and at most `lifetime` signing requests forges with
probability at most `(q + 2^10) / 2^127`. `leanXmss_rpm_security_vcv` carried to the statement's
model by `Rpm.SufCma.stronglyUnforgeable_iff_vcv`: read in VCVio, the statement's algorithms are
VCVio's and its secret key VCVio's uniform one (`XmssSecurity/Natural.lean`). -/
theorem leanXmss_rpm_security : LeanXmss.RandomPermutationModel.LeanXmssStronglyUnforgeable :=
  leanXmssStronglyUnforgeable_iff_vcv.mpr leanXmss_rpm_security_vcv

end XmssSecurity

end
