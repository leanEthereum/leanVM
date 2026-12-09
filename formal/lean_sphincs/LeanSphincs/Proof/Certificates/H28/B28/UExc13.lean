module

public import LeanSphincs.Proof.Certificates.H28.B28.UData

@[expose] public section

namespace leanSphincs.Security.Unified

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

theorem excTabs_h28_b28_13_c0 : checkHingeCells 144 28 28 16 10 0 envExc_h28_b28 (excTabs_h28_b28_13.getD 0 ⟨0, []⟩) 0 16 = true := by decide +kernel
theorem excTabs_h28_b28_13_c1 : checkHingeCells 144 28 28 16 10 0 envExc_h28_b28 (excTabs_h28_b28_13.getD 0 ⟨0, []⟩) 16 16 = true := by decide +kernel
theorem excTabs_h28_b28_13_c2 : checkHingeCells 144 28 28 16 10 0 envExc_h28_b28 (excTabs_h28_b28_13.getD 0 ⟨0, []⟩) 32 16 = true := by decide +kernel
theorem excTabs_h28_b28_13_ok : excTabs_h28_b28_13.all (checkHingeTable 144 28 28 16 10 0 envExc_h28_b28) = true :=
  hingeTables_one_of_cells 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (checkHingeCells_append (checkHingeCells_append excTabs_h28_b28_13_c0 excTabs_h28_b28_13_c1) excTabs_h28_b28_13_c2)

end leanSphincs.Security.Unified
