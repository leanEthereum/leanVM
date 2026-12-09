module

public import LeanSphincs.Proof.Certificates.H28.B28.UData
public import LeanSphincs.Proof.Certificates.H28.B28.UEnv
public import LeanSphincs.Proof.Certificates.H28.B28.UNear0
public import LeanSphincs.Proof.Certificates.H28.B28.UNear1
public import LeanSphincs.Proof.Certificates.H28.B28.UNear2
public import LeanSphincs.Proof.Certificates.H28.B28.UNear3
public import LeanSphincs.Proof.Certificates.H28.B28.UNear4
public import LeanSphincs.Proof.Certificates.H28.B28.UP1_0
public import LeanSphincs.Proof.Certificates.H28.B28.UExc0
public import LeanSphincs.Proof.Certificates.H28.B28.UExc1
public import LeanSphincs.Proof.Certificates.H28.B28.UExc2
public import LeanSphincs.Proof.Certificates.H28.B28.UExc3
public import LeanSphincs.Proof.Certificates.H28.B28.UExc4
public import LeanSphincs.Proof.Certificates.H28.B28.UExc5
public import LeanSphincs.Proof.Certificates.H28.B28.UExc6
public import LeanSphincs.Proof.Certificates.H28.B28.UExc7
public import LeanSphincs.Proof.Certificates.H28.B28.UExc8
public import LeanSphincs.Proof.Certificates.H28.B28.UExc9
public import LeanSphincs.Proof.Certificates.H28.B28.UExc10
public import LeanSphincs.Proof.Certificates.H28.B28.UExc11
public import LeanSphincs.Proof.Certificates.H28.B28.UExc12
public import LeanSphincs.Proof.Certificates.H28.B28.UExc13
public import LeanSphincs.Proof.Certificates.H28.B28.UExc14
public import LeanSphincs.Proof.Certificates.H28.B28.UExc15
public import LeanSphincs.Proof.Certificates.H28.B28.UExc16
public import LeanSphincs.Proof.Certificates.H28.B28.UExc17
public import LeanSphincs.Proof.Certificates.H28.B28.UExc18
public import LeanSphincs.Proof.Certificates.H28.B28.UExc19
public import LeanSphincs.Proof.Certificates.H28.B28.UExc20
public import LeanSphincs.Proof.Certificates.H28.B28.UExc21
public import LeanSphincs.Proof.Certificates.H28.B28.UExc22
public import LeanSphincs.Proof.Certificates.H28.B28.UCands0
public import LeanSphincs.Proof.Certificates.H28.B28.UCands1
public import LeanSphincs.Proof.Certificates.H28.B28.UCands2
public import LeanSphincs.Proof.Certificates.H28.B28.UCands3
public import LeanSphincs.Proof.Certificates.H28.B28.UCands4
public import LeanSphincs.Proof.Certificates.H28.B28.UCands5
public import LeanSphincs.Proof.Certificates.H28.B28.UIvs0
public import LeanSphincs.Proof.Certificates.H28.B28.UIvs1
public import LeanSphincs.Proof.Certificates.H28.B28.UIvs2
public import LeanSphincs.Proof.Certificates.H28.B28.UIvs3
public import LeanSphincs.Proof.Certificates.H28.B28.UIvs4
public import LeanSphincs.Proof.Certificates.H28.B28.UIvs5
public import LeanSphincs.Proof.Certificates.H28.B28.UIvs6
public import LeanSphincs.Proof.Certificates.H28.B28.UIvs7
public import LeanSphincs.Proof.Certificates.H28.B28.UIvs8
public import LeanSphincs.Proof.Certificates.H28.B28.UIvs9
public import LeanSphincs.Proof.Certificates.H28.B28.UIvs10
public import LeanSphincs.Proof.Certificates.H28.B28.UIvs11

@[expose] public section

namespace leanSphincs.Security.Unified

set_option maxHeartbeats 0

theorem cert_h28_b28_ok : checkUnifiedCert 144 36 28 28 16 10 32610000 cert_h28_b28 = true :=
  checkUnifiedCert_of_parts (by decide) (by decide) (by decide)
    envExc_h28_b28_ok envDelta_h28_b28_ok
    (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append excTabs_h28_b28_0_ok excTabs_h28_b28_1_ok) excTabs_h28_b28_2_ok) excTabs_h28_b28_3_ok) excTabs_h28_b28_4_ok) excTabs_h28_b28_5_ok) excTabs_h28_b28_6_ok) excTabs_h28_b28_7_ok) excTabs_h28_b28_8_ok) excTabs_h28_b28_9_ok) excTabs_h28_b28_10_ok) excTabs_h28_b28_11_ok) excTabs_h28_b28_12_ok) excTabs_h28_b28_13_ok) excTabs_h28_b28_14_ok) excTabs_h28_b28_15_ok) excTabs_h28_b28_16_ok) excTabs_h28_b28_17_ok) excTabs_h28_b28_18_ok) excTabs_h28_b28_19_ok) excTabs_h28_b28_20_ok) excTabs_h28_b28_21_ok) excTabs_h28_b28_22_ok)
    (list_all_append (list_all_append (list_all_append (list_all_append nearTabs_h28_b28_0_ok nearTabs_h28_b28_1_ok) nearTabs_h28_b28_2_ok) nearTabs_h28_b28_3_ok) nearTabs_h28_b28_4_ok)
    p1Tabs_h28_b28_0_ok
    (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append deltaCands_h28_b28_0_ok deltaCands_h28_b28_1_ok) deltaCands_h28_b28_2_ok) deltaCands_h28_b28_3_ok) deltaCands_h28_b28_4_ok) deltaCands_h28_b28_5_ok)
    cover_h28_b28_ok
    (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append intervals_h28_b28_0_ok intervals_h28_b28_1_ok) intervals_h28_b28_2_ok) intervals_h28_b28_3_ok) intervals_h28_b28_4_ok) intervals_h28_b28_5_ok) intervals_h28_b28_6_ok) intervals_h28_b28_7_ok) intervals_h28_b28_8_ok) intervals_h28_b28_9_ok) intervals_h28_b28_10_ok) intervals_h28_b28_11_ok) intervals_h28_b28_12_ok) intervals_h28_b28_13_ok) intervals_h28_b28_14_ok) intervals_h28_b28_15_ok) intervals_h28_b28_16_ok) intervals_h28_b28_17_ok) intervals_h28_b28_18_ok) intervals_h28_b28_19_ok) intervals_h28_b28_20_ok) intervals_h28_b28_21_ok) intervals_h28_b28_22_ok)

end leanSphincs.Security.Unified
