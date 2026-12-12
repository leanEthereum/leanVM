module

public import LeanSphincs.Proof.Certificates.H28.B20.UData

@[expose] public section

namespace leanSphincs.Security.Unified

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

theorem p1Tabs_h28_b20_2_c0 : checkHingeCells 144 28 20 16 10 0 envExc_h28_b20 (p1Tabs_h28_b20_2.getD 0 ⟨0, []⟩) 0 20 = true := by decide +kernel
theorem p1Tabs_h28_b20_2_c1 : checkHingeCells 144 28 20 16 10 0 envExc_h28_b20 (p1Tabs_h28_b20_2.getD 0 ⟨0, []⟩) 20 21 = true := by decide +kernel
theorem p1Tabs_h28_b20_2_c2 : checkHingeCells 144 28 20 16 10 0 envExc_h28_b20 (p1Tabs_h28_b20_2.getD 0 ⟨0, []⟩) 41 21 = true := by decide +kernel
theorem p1Tabs_h28_b20_2_c3 : checkHingeCells 144 28 20 16 10 0 envExc_h28_b20 (p1Tabs_h28_b20_2.getD 0 ⟨0, []⟩) 62 21 = true := by decide +kernel
theorem p1Tabs_h28_b20_2_ok : p1Tabs_h28_b20_2.all (checkHingeTable 144 28 20 16 10 0 envExc_h28_b20) = true :=
  hingeTables_one_of_cells 83 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (checkHingeCells_append (checkHingeCells_append (checkHingeCells_append p1Tabs_h28_b20_2_c0 p1Tabs_h28_b20_2_c1) p1Tabs_h28_b20_2_c2) p1Tabs_h28_b20_2_c3)

end leanSphincs.Security.Unified
