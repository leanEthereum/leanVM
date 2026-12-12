module

public import LeanSphincs.Proof.Certificates.H28.B20.UData
public import LeanSphincs.Proof.Certificates.H28.B20.UEnv
public import LeanSphincs.Proof.Certificates.H28.B20.UNear0
public import LeanSphincs.Proof.Certificates.H28.B20.UNear1
public import LeanSphincs.Proof.Certificates.H28.B20.UP1_0
public import LeanSphincs.Proof.Certificates.H28.B20.UP1_1
public import LeanSphincs.Proof.Certificates.H28.B20.UP1_2
public import LeanSphincs.Proof.Certificates.H28.B20.UP1_3
public import LeanSphincs.Proof.Certificates.H28.B20.UP1_4
public import LeanSphincs.Proof.Certificates.H28.B20.UExc0
public import LeanSphincs.Proof.Certificates.H28.B20.UExc1
public import LeanSphincs.Proof.Certificates.H28.B20.UExc2
public import LeanSphincs.Proof.Certificates.H28.B20.UExc3
public import LeanSphincs.Proof.Certificates.H28.B20.UExc4
public import LeanSphincs.Proof.Certificates.H28.B20.UExc5
public import LeanSphincs.Proof.Certificates.H28.B20.UExc6
public import LeanSphincs.Proof.Certificates.H28.B20.UExc7
public import LeanSphincs.Proof.Certificates.H28.B20.UExc8
public import LeanSphincs.Proof.Certificates.H28.B20.UExc9
public import LeanSphincs.Proof.Certificates.H28.B20.UExc10
public import LeanSphincs.Proof.Certificates.H28.B20.UExc11
public import LeanSphincs.Proof.Certificates.H28.B20.UExc12
public import LeanSphincs.Proof.Certificates.H28.B20.UExc13
public import LeanSphincs.Proof.Certificates.H28.B20.UExc14
public import LeanSphincs.Proof.Certificates.H28.B20.UExc15
public import LeanSphincs.Proof.Certificates.H28.B20.UExc16
public import LeanSphincs.Proof.Certificates.H28.B20.UExc17
public import LeanSphincs.Proof.Certificates.H28.B20.UExc18
public import LeanSphincs.Proof.Certificates.H28.B20.UExc19
public import LeanSphincs.Proof.Certificates.H28.B20.UCands0
public import LeanSphincs.Proof.Certificates.H28.B20.UCands1
public import LeanSphincs.Proof.Certificates.H28.B20.UCands2
public import LeanSphincs.Proof.Certificates.H28.B20.UCands3
public import LeanSphincs.Proof.Certificates.H28.B20.UCands4
public import LeanSphincs.Proof.Certificates.H28.B20.UCands5
public import LeanSphincs.Proof.Certificates.H28.B20.UCands6
public import LeanSphincs.Proof.Certificates.H28.B20.UCands7
public import LeanSphincs.Proof.Certificates.H28.B20.UCands8
public import LeanSphincs.Proof.Certificates.H28.B20.UCands9
public import LeanSphincs.Proof.Certificates.H28.B20.UCands10
public import LeanSphincs.Proof.Certificates.H28.B20.UIvs0
public import LeanSphincs.Proof.Certificates.H28.B20.UIvs1
public import LeanSphincs.Proof.Certificates.H28.B20.UIvs2
public import LeanSphincs.Proof.Certificates.H28.B20.UIvs3
public import LeanSphincs.Proof.Certificates.H28.B20.UIvs4
public import LeanSphincs.Proof.Certificates.H28.B20.UIvs5
public import LeanSphincs.Proof.Certificates.H28.B20.UIvs6
public import LeanSphincs.Proof.Certificates.H28.B20.UIvs7
public import LeanSphincs.Proof.Certificates.H28.B20.UIvs8
public import LeanSphincs.Proof.Certificates.H28.B20.UIvs9
public import LeanSphincs.Proof.Certificates.H28.B20.UIvs10
public import LeanSphincs.Proof.Certificates.H28.B20.UIvs11

@[expose] public section

namespace leanSphincs.Security.Unified

set_option maxHeartbeats 0

theorem cert_h28_b20_ok : checkUnifiedCert 144 36 28 20 16 10 340000 cert_h28_b20 = true :=
  checkUnifiedCert_of_parts (by decide) (by decide) (by decide)
    envExc_h28_b20_ok envDelta_h28_b20_ok
    (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append excTabs_h28_b20_0_ok excTabs_h28_b20_1_ok) excTabs_h28_b20_2_ok) excTabs_h28_b20_3_ok) excTabs_h28_b20_4_ok) excTabs_h28_b20_5_ok) excTabs_h28_b20_6_ok) excTabs_h28_b20_7_ok) excTabs_h28_b20_8_ok) excTabs_h28_b20_9_ok) excTabs_h28_b20_10_ok) excTabs_h28_b20_11_ok) excTabs_h28_b20_12_ok) excTabs_h28_b20_13_ok) excTabs_h28_b20_14_ok) excTabs_h28_b20_15_ok) excTabs_h28_b20_16_ok) excTabs_h28_b20_17_ok) excTabs_h28_b20_18_ok) excTabs_h28_b20_19_ok)
    (list_all_append nearTabs_h28_b20_0_ok nearTabs_h28_b20_1_ok)
    (list_all_append (list_all_append (list_all_append (list_all_append p1Tabs_h28_b20_0_ok p1Tabs_h28_b20_1_ok) p1Tabs_h28_b20_2_ok) p1Tabs_h28_b20_3_ok) p1Tabs_h28_b20_4_ok)
    (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append deltaCands_h28_b20_0_ok deltaCands_h28_b20_1_ok) deltaCands_h28_b20_2_ok) deltaCands_h28_b20_3_ok) deltaCands_h28_b20_4_ok) deltaCands_h28_b20_5_ok) deltaCands_h28_b20_6_ok) deltaCands_h28_b20_7_ok) deltaCands_h28_b20_8_ok) deltaCands_h28_b20_9_ok) deltaCands_h28_b20_10_ok)
    cover_h28_b20_ok
    (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append intervals_h28_b20_0_ok intervals_h28_b20_1_ok) intervals_h28_b20_2_ok) intervals_h28_b20_3_ok) intervals_h28_b20_4_ok) intervals_h28_b20_5_ok) intervals_h28_b20_6_ok) intervals_h28_b20_7_ok) intervals_h28_b20_8_ok) intervals_h28_b20_9_ok) intervals_h28_b20_10_ok) intervals_h28_b20_11_ok) intervals_h28_b20_12_ok) intervals_h28_b20_13_ok) intervals_h28_b20_14_ok) intervals_h28_b20_15_ok) intervals_h28_b20_16_ok) intervals_h28_b20_17_ok) intervals_h28_b20_18_ok) intervals_h28_b20_19_ok) intervals_h28_b20_20_ok) intervals_h28_b20_21_ok) intervals_h28_b20_22_ok)

end leanSphincs.Security.Unified
