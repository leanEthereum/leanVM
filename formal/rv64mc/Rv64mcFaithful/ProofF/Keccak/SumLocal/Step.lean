/-
  Rv64mcFaithful.ProofF.Keccak.SumLocal.Step

  **One term added to the running sum, in the image's words**: `Model.eAdd` of the sum and `Model.eMul` of `eq_lane`'s
  element and `dot`'s value (both after `eMul_eq_halves`), equal to the two words the loop of `E::sum` over
  `verify_layer`'s closure 3 computes from the three carry-less products, with the reduction inlined and the
  sums the code's way round (`step_eq`, by `field_norm` and `ac_rfl`). Stated over the words as variables, so that
  the executor run of `Inner.lean` closes its value goals by `exact`, without the normalization.

  ## Main results

  * `step_eq`
-/

import Rv64mcFaithful.ProofF.Shared.Lemmas.FieldBlocks
import Rv64mcFaithful.ProofF.Shared.Lemmas.Exec

namespace Rv64mc.ProofF.Keccak.SumLocal
open Rv64mc.ProofF.Shared (reduce64)

open Rv64mc.Spec.Field Rv64mc.ProofF.Shared

/-- **The sum plus one term**, the Model's limbs (left) and the code's words (right). -/
theorem step_eq (a1 a2 e0 e1 d0 d1 : BitVec 64) :
    a1 ^^^
            reduce64 (lo128 (Model.clmul e0 d0) ^^^ lo128 (Model.clmul e1 d1))
              (hi128 (Model.clmul e0 d0) ^^^ hi128 (Model.clmul e1 d1)) =
          a1 ^^^ (lo128 (Model.clmul e1 d1) ^^^ lo128 (Model.clmul e0 d0)) ^^^
                ((hi128 (Model.clmul e1 d1) ^^^ hi128 (Model.clmul e0 d0)) >>> 61 ^^^
                      (hi128 (Model.clmul e1 d1) ^^^ hi128 (Model.clmul e0 d0)) >>> 60 ^^^
                    (hi128 (Model.clmul e1 d1) ^^^ hi128 (Model.clmul e0 d0))) <<<
                  1 ^^^
              (((hi128 (Model.clmul e1 d1) ^^^ hi128 (Model.clmul e0 d0)) >>> 61 ^^^
                      (hi128 (Model.clmul e1 d1) ^^^ hi128 (Model.clmul e0 d0)) >>> 60 ^^^
                    (hi128 (Model.clmul e1 d1) ^^^ hi128 (Model.clmul e0 d0))) <<<
                  3 ^^^
                ((hi128 (Model.clmul e1 d1) ^^^ hi128 (Model.clmul e0 d0)) >>> 61 ^^^
                      (hi128 (Model.clmul e1 d1) ^^^ hi128 (Model.clmul e0 d0)) >>> 60 ^^^
                    (hi128 (Model.clmul e1 d1) ^^^ hi128 (Model.clmul e0 d0))) <<<
                  4) ^^^
            ((hi128 (Model.clmul e1 d1) ^^^ hi128 (Model.clmul e0 d0)) >>> 61 ^^^
                (hi128 (Model.clmul e1 d1) ^^^ hi128 (Model.clmul e0 d0)) >>> 60 ^^^
              (hi128 (Model.clmul e1 d1) ^^^ hi128 (Model.clmul e0 d0))) ∧
        a2 ^^^
            reduce64
              (lo128 (Model.clmul (e0 ^^^ e1) (d0 ^^^ d1)) ^^^ lo128 (Model.clmul e0 d0) ^^^
                lo128 (Model.clmul e1 d1) ^^^
                lo128 (Model.clmul e1 d1) <<< 1)
              (hi128 (Model.clmul (e0 ^^^ e1) (d0 ^^^ d1)) ^^^ hi128 (Model.clmul e0 d0) ^^^
                hi128 (Model.clmul e1 d1) ^^^
                (hi128 (Model.clmul e1 d1) <<< 1 ||| lo128 (Model.clmul e1 d1) >>> 63)) =
          a2 ^^^ (lo128 (Model.clmul e1 d1) ^^^ lo128 (Model.clmul e0 d0)) ^^^
                  (lo128 (Model.clmul (e1 ^^^ e0) (d1 ^^^ d0)) ^^^ lo128 (Model.clmul e1 d1) <<< 1) ^^^
                (hi128 (Model.clmul e1 d1) <<< 1 >>> 63 ^^^
                      (hi128 (Model.clmul (e1 ^^^ e0) (d1 ^^^ d0)) ^^^ hi128 (Model.clmul e0 d0) ^^^
                            (hi128 (Model.clmul e1 d1) <<< 1 ||| lo128 (Model.clmul e1 d1) >>> 63) ^^^
                          hi128 (Model.clmul e1 d1)) >>>
                        61 ^^^
                    ((hi128 (Model.clmul (e1 ^^^ e0) (d1 ^^^ d0)) ^^^ hi128 (Model.clmul e0 d0) ^^^
                            (hi128 (Model.clmul e1 d1) <<< 1 ||| lo128 (Model.clmul e1 d1) >>> 63) ^^^
                          hi128 (Model.clmul e1 d1)) >>>
                        60 ^^^
                      (hi128 (Model.clmul (e1 ^^^ e0) (d1 ^^^ d0)) ^^^ hi128 (Model.clmul e0 d0) ^^^
                          (hi128 (Model.clmul e1 d1) <<< 1 ||| lo128 (Model.clmul e1 d1) >>> 63) ^^^
                        hi128 (Model.clmul e1 d1)))) <<<
                  1 ^^^
              ((hi128 (Model.clmul e1 d1) <<< 1 >>> 63 ^^^
                      (hi128 (Model.clmul (e1 ^^^ e0) (d1 ^^^ d0)) ^^^ hi128 (Model.clmul e0 d0) ^^^
                            (hi128 (Model.clmul e1 d1) <<< 1 ||| lo128 (Model.clmul e1 d1) >>> 63) ^^^
                          hi128 (Model.clmul e1 d1)) >>>
                        61 ^^^
                    ((hi128 (Model.clmul (e1 ^^^ e0) (d1 ^^^ d0)) ^^^ hi128 (Model.clmul e0 d0) ^^^
                            (hi128 (Model.clmul e1 d1) <<< 1 ||| lo128 (Model.clmul e1 d1) >>> 63) ^^^
                          hi128 (Model.clmul e1 d1)) >>>
                        60 ^^^
                      (hi128 (Model.clmul (e1 ^^^ e0) (d1 ^^^ d0)) ^^^ hi128 (Model.clmul e0 d0) ^^^
                          (hi128 (Model.clmul e1 d1) <<< 1 ||| lo128 (Model.clmul e1 d1) >>> 63) ^^^
                        hi128 (Model.clmul e1 d1)))) <<<
                  3 ^^^
                (hi128 (Model.clmul e1 d1) <<< 1 >>> 63 ^^^
                      (hi128 (Model.clmul (e1 ^^^ e0) (d1 ^^^ d0)) ^^^ hi128 (Model.clmul e0 d0) ^^^
                            (hi128 (Model.clmul e1 d1) <<< 1 ||| lo128 (Model.clmul e1 d1) >>> 63) ^^^
                          hi128 (Model.clmul e1 d1)) >>>
                        61 ^^^
                    ((hi128 (Model.clmul (e1 ^^^ e0) (d1 ^^^ d0)) ^^^ hi128 (Model.clmul e0 d0) ^^^
                            (hi128 (Model.clmul e1 d1) <<< 1 ||| lo128 (Model.clmul e1 d1) >>> 63) ^^^
                          hi128 (Model.clmul e1 d1)) >>>
                        60 ^^^
                      (hi128 (Model.clmul (e1 ^^^ e0) (d1 ^^^ d0)) ^^^ hi128 (Model.clmul e0 d0) ^^^
                          (hi128 (Model.clmul e1 d1) <<< 1 ||| lo128 (Model.clmul e1 d1) >>> 63) ^^^
                        hi128 (Model.clmul e1 d1)))) <<<
                  4) ^^^
            (hi128 (Model.clmul e1 d1) <<< 1 >>> 63 ^^^
                (hi128 (Model.clmul (e1 ^^^ e0) (d1 ^^^ d0)) ^^^ hi128 (Model.clmul e0 d0) ^^^
                      (hi128 (Model.clmul e1 d1) <<< 1 ||| lo128 (Model.clmul e1 d1) >>> 63) ^^^
                    hi128 (Model.clmul e1 d1)) >>>
                  61 ^^^
              ((hi128 (Model.clmul (e1 ^^^ e0) (d1 ^^^ d0)) ^^^ hi128 (Model.clmul e0 d0) ^^^
                      (hi128 (Model.clmul e1 d1) <<< 1 ||| lo128 (Model.clmul e1 d1) >>> 63) ^^^
                    hi128 (Model.clmul e1 d1)) >>>
                  60 ^^^
                (hi128 (Model.clmul (e1 ^^^ e0) (d1 ^^^ d0)) ^^^ hi128 (Model.clmul e0 d0) ^^^
                    (hi128 (Model.clmul e1 d1) <<< 1 ||| lo128 (Model.clmul e1 d1) >>> 63) ^^^
                  hi128 (Model.clmul e1 d1)))) := by
  field_norm
  constructor <;> ac_rfl

end Rv64mc.ProofF.Keccak.SumLocal
