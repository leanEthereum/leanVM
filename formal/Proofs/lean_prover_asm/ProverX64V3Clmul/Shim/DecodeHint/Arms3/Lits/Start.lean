module

public import ProverX64V3Clmul.Shim.DecodeHint.ArmKit

/-!
# `DigitDecomposeExp`'s start cell

`armPart` of kind `11` fails when its start cell's words `9`, `10` are neither `0, 0` nor `1, c`.
One lemma per case (rule 36), by `simp` on the kind, its start cell's three-way match decided
from the words' facts. The cases `0, 0` and `1, c` reduce the same way in `Arms4`'s leaves.
-/

namespace ProverX64V3Clmul.Shim.DecodeHint

open ProverAsm.Model.Shim (badInput)

public section

/-- **Word `9` neither `0` nor `1`**: no start cell. -/
theorem armPart_11_bad9 {w : Nat → Nat} {names : List String} {arms : List Nat} (hK : w 1 = 11)
    (h0 : w 9 ≠ 0) (h1 : w 9 ≠ 1) :
    armPart (recOf w) names arms = ProverAsm.Model.Shim.fail badInput := by
  simp (disch := omega) only [armPart, getD_recOf, hK, fail_bind]

/-- **Word `9` zero and word `10` not**: no start cell. -/
theorem armPart_11_bad10 {w : Nat → Nat} {names : List String} {arms : List Nat} (hK : w 1 = 11)
    (h9 : w 9 = 0) (h10 : w 10 ≠ 0) :
    armPart (recOf w) names arms = ProverAsm.Model.Shim.fail badInput := by
  simp (disch := omega) only [armPart, getD_recOf, hK, fail_bind]

end

end ProverX64V3Clmul.Shim.DecodeHint
