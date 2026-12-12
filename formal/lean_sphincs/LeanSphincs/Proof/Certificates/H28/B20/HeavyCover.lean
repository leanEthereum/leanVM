module

public import LeanSphincs.Proof.Certificates.H28.B20.HeavyCoverData

@[expose] public section

namespace leanSphincs.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

theorem tabch_h28_b20_0_ok : checkPT tabch_h28_b20_0 = true := checkPT_poisOf (by decide +kernel)

theorem largeh_h28_b20_0_0_ok : checkOptBD 144 28 20 16 10 tabch_h28_b20_0 largeh_h28_b20_0_0 largeh_h28_b20_0_0_cB = true :=
    by decide +kernel

theorem largeh_h28_b20_0_1_ok : checkOptBD 144 28 20 16 10 tabch_h28_b20_0 largeh_h28_b20_0_1 largeh_h28_b20_0_1_cB = true :=
    by decide +kernel

theorem coverh_h28_b20_0_ok : checkCoverHD 144 28 20 16 10 1 340000 5553492967727470354312102768816222653927345 coverh_h28_b20_0 = true :=
  checkCoverHD_of_pt [largeh_h28_b20_0_0_cB, largeh_h28_b20_0_1_cB]
    (.cons largeh_h28_b20_0_0_ok <| .cons largeh_h28_b20_0_1_ok <| .nil)
    tabch_h28_b20_0_ok
    (by decide +kernel)

/-- The heavy cover reaches every budget below  starting at . -/
theorem covers_h28_b20_ok : ForsPotential.checkCoversHD 144 28 20 16 10 1 340000 5553492967727470354312102768816222653927345 [] [coverh_h28_b20_0] = true := by
  simp only [ForsPotential.checkCoversHD, ForsPotential.checkCoversHeavyD, Bool.and_eq_true]
  exact ⟨coverh_h28_b20_0_ok, by decide +kernel⟩

end leanSphincs.Security.H0
