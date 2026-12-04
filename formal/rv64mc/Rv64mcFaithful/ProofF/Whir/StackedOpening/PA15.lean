import Rv64mcFaithful.ProofF.Whir.StackedOpening.PA15a
import Rv64mcFaithful.ProofF.Whir.StackedOpening.PA15m

/-!
# A15 (labels 1466 to 1487, 1686 to 1718), composed

From C11: `a15a_r1` (to `N1473`, or its `Err` through `a15a_r1e` to `D3`), `a15b_r1`, `a15b_r2` (to `N1686`),
`a15c_r1` (to `N1694`), `a15q` (`sample_queries`, to `N1705`), `a15m` (`merkle`, to C12, or its `Err` through
`a15_f2039`); every `Err` after the first joins at `E2050`, which `a15_e2050` takes to `D1` or `D2`.
-/

namespace Rv64mc.ProofF.Whir.StackedOpening

open Rv64mc.ProofF.Whir.StackedOpening.A15
open RiscvZkvm.Rv64 Lprog
open Rv64mc.GenF.Verifier.VerifyStackedOpening (Link)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {n need : Nat}

theorem a15_proof : A15Goal env p i L n need := by
  intro X Q ret top rest cfg sc ℓ s c al rs sub hH kC kD3 kD1 kD2 t' r M hC
  have kE := a15_e2050 X Q ret top rest hH kD1 kD2
  exact a15a_r1 X Q ret top rest cfg sc ℓ s c al rs sub hH
    (a15b_r1 X Q ret top rest cfg sc ℓ s c al rs sub hH
      (a15b_r2 X Q ret top rest cfg sc ℓ s c al rs sub hH
        (a15c_r1 X Q ret top rest cfg sc ℓ s c al rs sub hH
          (a15q X Q ret top rest cfg sc ℓ s c al rs sub hH
            (a15m X Q ret top rest cfg sc ℓ s c al rs sub hH kC (a15_f2039 X Q ret top rest hH kE)) kE)) kE))
    (a15a_r1e X Q ret top rest hH kD3) t' r M hC

/-- info: 'Rv64mc.ProofF.Whir.StackedOpening.a15_proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms a15_proof

end Rv64mc.ProofF.Whir.StackedOpening
