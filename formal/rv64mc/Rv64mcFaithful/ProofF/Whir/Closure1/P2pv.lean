/-
  Rv64mcFaithful.ProofF.Whir.Closure1.P2pv

  **The value of closure 1's inlined `E` product** (`evaluate_basis`, the `PlacedRing` arm, labels 93 to 141): the
  Model's `pure (above * value)` in `Model.StackWeightRust.evaluate`. The code multiplies `a` (`x23`, `x24`) by `b`
  (`x25`, `x26`) with three `clmul` calls (Karatsuba) and reduces inline by shifts and XORs into `x10`, `x11`. The
  lemma here states the two result words as the code's exact expression tree over plain `BitVec 64` words, so the run
  of the arm closes its value goal by one rewrite.

  ## Main results

  * `pv_value_of`: the result words, over the limbs and the six product words given by `Clmul.Post`'s equalities,
    are the limbs of `a * b`
-/

import Rv64mcFaithful.ProofF.Shared.Lemmas.FieldBlocks

namespace Rv64mc.ProofF.Whir.Closure1

open LeanVM.Parameters Rv64mc.Spec.Field Rv64mc.ProofF.Shared

/-- **The arm's product, over the three products' halves.** With `a1, a2` the limbs of `a` (`x23`, `x24`), `b1, b2`
those of `b` (`x25`, `x26`), `L0, H0` the words of `clmul a1 b1` (`x27`, `x8`), `L2, H2` those of `clmul a2 b2`
(`x20`, `x19`) and `Lm, Hm` those of `clmul (a2 ^^^ a1) (b2 ^^^ b1)` (`x10`, `x11` at label 105), as `Clmul.Post`
gives them, the code's final `x10` (label 140) and `x11` (label 141) are the limbs of `a * b`. -/
theorem pv_value_of (a b : E) (a1 a2 b1 b2 L0 H0 L2 H2 Lm Hm : BitVec 64)
    (ha1 : (Model.limbs a).1 = a1) (ha2 : (Model.limbs a).2 = a2) (hb1 : (Model.limbs b).1 = b1)
    (hb2 : (Model.limbs b).2 = b2)
    (hL0 : L0 = lo128 (Model.clmul a1 b1)) (hH0 : H0 = hi128 (Model.clmul a1 b1))
    (hL2 : L2 = lo128 (Model.clmul a2 b2)) (hH2 : H2 = hi128 (Model.clmul a2 b2))
    (hLm : Lm = lo128 (Model.clmul (a2 ^^^ a1) (b2 ^^^ b1)))
    (hHm : Hm = hi128 (Model.clmul (a2 ^^^ a1) (b2 ^^^ b1))) :
    ((((((H2 ^^^ H0) >>> 61 ^^^ (H2 ^^^ H0) >>> 60) ^^^ (H2 ^^^ H0)) <<< 1 ^^^ (L2 ^^^ L0)) ^^^
        ((((H2 ^^^ H0) >>> 61 ^^^ (H2 ^^^ H0) >>> 60) ^^^ (H2 ^^^ H0)) <<< 3 ^^^
          (((H2 ^^^ H0) >>> 61 ^^^ (H2 ^^^ H0) >>> 60) ^^^ (H2 ^^^ H0)) <<< 4)) ^^^
      (((H2 ^^^ H0) >>> 61 ^^^ (H2 ^^^ H0) >>> 60) ^^^ (H2 ^^^ H0))) = (Model.limbs (a * b)).1 ∧
    (((((H2 <<< 1) >>> 63 ^^^ (((Hm ^^^ H0) ^^^ (H2 <<< 1 ||| L2 >>> 63)) ^^^ H2) >>> 61) ^^^
          ((((Hm ^^^ H0) ^^^ (H2 <<< 1 ||| L2 >>> 63)) ^^^ H2) >>> 60 ^^^
            (((Hm ^^^ H0) ^^^ (H2 <<< 1 ||| L2 >>> 63)) ^^^ H2))) <<< 1 ^^^
        ((Lm ^^^ L2 <<< 1) ^^^ (L2 ^^^ L0))) ^^^
      ((((H2 <<< 1) >>> 63 ^^^ (((Hm ^^^ H0) ^^^ (H2 <<< 1 ||| L2 >>> 63)) ^^^ H2) >>> 61) ^^^
          ((((Hm ^^^ H0) ^^^ (H2 <<< 1 ||| L2 >>> 63)) ^^^ H2) >>> 60 ^^^
            (((Hm ^^^ H0) ^^^ (H2 <<< 1 ||| L2 >>> 63)) ^^^ H2))) <<< 3 ^^^
        (((H2 <<< 1) >>> 63 ^^^ (((Hm ^^^ H0) ^^^ (H2 <<< 1 ||| L2 >>> 63)) ^^^ H2) >>> 61) ^^^
          ((((Hm ^^^ H0) ^^^ (H2 <<< 1 ||| L2 >>> 63)) ^^^ H2) >>> 60 ^^^
            (((Hm ^^^ H0) ^^^ (H2 <<< 1 ||| L2 >>> 63)) ^^^ H2))) <<< 4)) ^^^
      (((H2 <<< 1) >>> 63 ^^^ (((Hm ^^^ H0) ^^^ (H2 <<< 1 ||| L2 >>> 63)) ^^^ H2) >>> 61) ^^^
        ((((Hm ^^^ H0) ^^^ (H2 <<< 1 ||| L2 >>> 63)) ^^^ H2) >>> 60 ^^^
          (((Hm ^^^ H0) ^^^ (H2 <<< 1 ||| L2 >>> 63)) ^^^ H2))) = (Model.limbs (a * b)).2 := by
  subst hL0 hH0 hL2 hH2 hLm hHm ha1 ha2 hb1 hb2
  rw [← Model.eMul_eq, eMul_eq_halves']
  constructor
  · field_norm; ac_rfl
  · field_norm; ac_rfl

end Rv64mc.ProofF.Whir.Closure1

/-- info: 'Rv64mc.ProofF.Whir.Closure1.pv_value_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Whir.Closure1.pv_value_of
