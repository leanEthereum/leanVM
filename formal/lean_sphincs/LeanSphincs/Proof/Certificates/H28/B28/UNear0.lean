module

public import LeanSphincs.Proof.Certificates.H28.B28.UData

@[expose] public section

namespace leanSphincs.Security.Unified

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

theorem nearTabs_h28_b28_0_c0 : checkHingeCells 144 28 28 16 10 1 envExc_h28_b28 (nearTabs_h28_b28_0.getD 0 ⟨0, []⟩) 0 16 = true := by decide +kernel
theorem nearTabs_h28_b28_0_c1 : checkHingeCells 144 28 28 16 10 1 envExc_h28_b28 (nearTabs_h28_b28_0.getD 0 ⟨0, []⟩) 16 16 = true := by decide +kernel
theorem nearTabs_h28_b28_0_c2 : checkHingeCells 144 28 28 16 10 1 envExc_h28_b28 (nearTabs_h28_b28_0.getD 0 ⟨0, []⟩) 32 16 = true := by decide +kernel
theorem nearTabs_h28_b28_0_ok : nearTabs_h28_b28_0.all (checkHingeTable 144 28 28 16 10 1 envExc_h28_b28) = true :=
  hingeTables_one_of_cells 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (checkHingeCells_append (checkHingeCells_append nearTabs_h28_b28_0_c0 nearTabs_h28_b28_0_c1) nearTabs_h28_b28_0_c2)

end leanSphincs.Security.Unified
