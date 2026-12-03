/-
  Rv64mcFaithful.ProofF.Keccak.Open.ModelCl

  **The four class sums of `clmul_low`** (`Model.clmulLow`'s `z0 .. z3`, before their masks), under names, so that
  the stage lemmas of `open`'s inlined products can state the partial masked-product sums live at their cuts:
  `clmulLow a b = clZ0 a b &&& m0 ||| clZ1 a b &&& m1 ||| clZ2 a b &&& m2 ||| clZ3 a b &&& m3` (`clmulLow_cls`).

  ## Main definitions

  * `clZ0`, `clZ1`, `clZ2`, `clZ3`

  ## Main results

  * `clmulLow_cls`
-/

import Rv64mcFaithful.ProofF.Shared.Lemmas.FieldModel

namespace Rv64mc.ProofF.Keccak.Open

open Rv64mc.ProofF.Shared

/-- Class `0` of `clmul_low` (bits `u % 4 = 0` of the product), unmasked. -/
def clZ0 (a b : BitVec 64) : BitVec 64 :=
  (a &&& 0x1111111111111111#64) * (b &&& 0x1111111111111111#64) ^^^
    (a &&& 0x2222222222222222#64) * (b &&& 0x8888888888888888#64) ^^^
    (a &&& 0x4444444444444444#64) * (b &&& 0x4444444444444444#64) ^^^
    (a &&& 0x8888888888888888#64) * (b &&& 0x2222222222222222#64)

/-- Class `1` of `clmul_low`, unmasked. -/
def clZ1 (a b : BitVec 64) : BitVec 64 :=
  (a &&& 0x1111111111111111#64) * (b &&& 0x2222222222222222#64) ^^^
    (a &&& 0x2222222222222222#64) * (b &&& 0x1111111111111111#64) ^^^
    (a &&& 0x4444444444444444#64) * (b &&& 0x8888888888888888#64) ^^^
    (a &&& 0x8888888888888888#64) * (b &&& 0x4444444444444444#64)

/-- Class `2` of `clmul_low`, unmasked. -/
def clZ2 (a b : BitVec 64) : BitVec 64 :=
  (a &&& 0x1111111111111111#64) * (b &&& 0x4444444444444444#64) ^^^
    (a &&& 0x2222222222222222#64) * (b &&& 0x2222222222222222#64) ^^^
    (a &&& 0x4444444444444444#64) * (b &&& 0x1111111111111111#64) ^^^
    (a &&& 0x8888888888888888#64) * (b &&& 0x8888888888888888#64)

/-- Class `3` of `clmul_low`, unmasked. -/
def clZ3 (a b : BitVec 64) : BitVec 64 :=
  (a &&& 0x1111111111111111#64) * (b &&& 0x8888888888888888#64) ^^^
    (a &&& 0x2222222222222222#64) * (b &&& 0x4444444444444444#64) ^^^
    (a &&& 0x4444444444444444#64) * (b &&& 0x2222222222222222#64) ^^^
    (a &&& 0x8888888888888888#64) * (b &&& 0x1111111111111111#64)

/-- `clmul_low` from its class sums. -/
theorem clmulLow_cls (a b : BitVec 64) :
    Model.clmulLow a b = clZ0 a b &&& 0x1111111111111111#64 ||| clZ1 a b &&& 0x2222222222222222#64 |||
      clZ2 a b &&& 0x4444444444444444#64 ||| clZ3 a b &&& 0x8888888888888888#64 := by
  simp only [Model.clmulLow, classMask_0, classMask_1, classMask_2, classMask_3, clZ0, clZ1, clZ2, clZ3]

end Rv64mc.ProofF.Keccak.Open
