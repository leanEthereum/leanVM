module

public import LeanSphincs.Proof.Certificates.H28.B20.UData

@[expose] public section

namespace leanSphincs.Security.Unified

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

theorem excTabs_h28_b20_17_c0 : checkHingeCells 144 28 20 16 10 0 envExc_h28_b20 (excTabs_h28_b20_17.getD 0 ⟨0, []⟩) 0 20 = true := by decide +kernel
theorem excTabs_h28_b20_17_c1 : checkHingeCells 144 28 20 16 10 0 envExc_h28_b20 (excTabs_h28_b20_17.getD 0 ⟨0, []⟩) 20 21 = true := by decide +kernel
theorem excTabs_h28_b20_17_c2 : checkHingeCells 144 28 20 16 10 0 envExc_h28_b20 (excTabs_h28_b20_17.getD 0 ⟨0, []⟩) 41 21 = true := by decide +kernel
theorem excTabs_h28_b20_17_c3 : checkHingeCells 144 28 20 16 10 0 envExc_h28_b20 (excTabs_h28_b20_17.getD 0 ⟨0, []⟩) 62 21 = true := by decide +kernel
theorem excTabs_h28_b20_17_ok : excTabs_h28_b20_17.all (checkHingeTable 144 28 20 16 10 0 envExc_h28_b20) = true :=
  hingeTables_one_of_cells 83 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (checkHingeCells_append (checkHingeCells_append (checkHingeCells_append excTabs_h28_b20_17_c0 excTabs_h28_b20_17_c1) excTabs_h28_b20_17_c2) excTabs_h28_b20_17_c3)

end leanSphincs.Security.Unified
