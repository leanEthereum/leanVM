import Rv64mcFaithful.ProofF.Whir.StackedOpening.PA8c
import Rv64mcFaithful.ProofF.Whir.StackedOpening.PA8d

/-!
# A8 (labels 620 to 733, 1494 to 1555), composed

From C5: `a8a_proof` (to `S8b`, or `D0`/`D3`), `a8b_proof` (to `S8c`, or the `Err` entries `E1494`, `E1498`),
`a8c_proof` (to C6, or the `Err` entries `E1503`, `E1508`); `a8d_proof` takes the four `Err` entries through R19 to
`D0`.
-/

namespace Rv64mc.ProofF.Whir.StackedOpening

open RiscvZkvm.Rv64 Lprog
open Rv64mc.GenF.Verifier.VerifyStackedOpening (Link)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {n need : Nat}

theorem a8_proof : A8Goal env p i L n need := by
  intro X Q ret top rest cfg sc ℓ s c al rs sub hH kC kD0 kD3 _ t' r M hC
  obtain ⟨k1494, k1498, k1503, k1508⟩ := a8d_proof X Q ret top rest hH kD0
  exact a8a_proof X Q ret top rest cfg sc ℓ s c al rs sub hH
    (a8b_proof X Q ret top rest cfg sc ℓ s c al rs sub hH
      (a8c_proof X Q ret top rest cfg sc ℓ s c al rs sub hH kC k1503 k1508) k1494 k1498)
    kD0 kD3 t' r M hC

/-- info: 'Rv64mc.ProofF.Whir.StackedOpening.a8_proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms a8_proof

end Rv64mc.ProofF.Whir.StackedOpening
