module

public import XmssSecurity.Correctness
public import XmssSecurity.SigningFailure.Adaptive
public import XmssSecurity.TableSecurity
public import XmssSecurity.Rpm

/-!
# Strong unforgeability of the 144-bit byte-level leanXMSS scheme

With `q` direct calls to either direction of the random permutation and unrestricted
signing, the forgery probability is at most `(q+87)/2^143 + q/2^254`.
With a separately budgeted `s` calls for key generation it is at most `(q+s)/2^143`.
The trusted end statement follows at its published parameters.
-/

/-- info: 'LeanXmss.ProgrammedChains.romBound_143' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanXmss.ProgrammedChains.romBound_143

/-- info: 'LeanXmss.ProgrammedChains.forgery_probability_le_143' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanXmss.ProgrammedChains.forgery_probability_le_143

/-- info: 'LeanXmss.ProgrammedChains.forgery_probability_le_143_with_keygen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanXmss.ProgrammedChains.forgery_probability_le_143_with_keygen

/-- info: 'XmssSecurity.leanXmss_rpm_security' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms XmssSecurity.leanXmss_rpm_security

/-- info: 'XmssSecurity.leanXmssStronglyUnforgeable_iff_vcv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms XmssSecurity.leanXmssStronglyUnforgeable_iff_vcv
