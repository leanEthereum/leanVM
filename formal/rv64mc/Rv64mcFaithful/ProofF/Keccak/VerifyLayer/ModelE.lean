/-
  Rv64mcFaithful.ProofF.Keccak.VerifyLayer.ModelE

  **The Model's side of `verify_layer`'s error exits.** `next_scalars` keeps the transcript's `checked` byte
  (`nextScalars_checked`); a successful read is no panic (`nextScalars_ok_not_fail`); and `Model.verifyLayerRust`'s
  bind chain stopped at its first failing step is `none` (`vl_none_ns`, `vl_none_check1`), without a panic where the
  failing step did not panic (`not_vlFail_ns`, `not_vlFail_check1`); likewise for the first `grind_check`
  (`vl_none_grind`, `not_vlFail_grind`), whose panic is the layer's (`vlFail_grind`).

  ## Main results

  * `nextScalar_checked`, `nextScalars_checked`, `nextScalar_ok_not_fail`, `nextScalars_ok_not_fail`
  * `check1_none`, `vl_none_ns`, `vl_none_check1`, `not_vlFail_ns`, `not_vlFail_check1`
  * `grindBits46`, `vl_none_grind`, `not_vlFail_grind`, `vlFail_grind`
-/

import Rv64mcFaithful.ProofF.Keccak.VerifyLayer.Defs
import Rv64mc.Model.Extra.NextScalars

namespace Rv64mc.ProofF.Keccak.VerifyLayer

open LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.ProofF.Shared

/-- **`next_scalar` keeps `checked`.** -/
theorem nextScalar_checked {t t' : Model.TState} {v : E} (h : Model.TM.nextScalar.run t = some (v, t')) :
    t'.checked = t.checked := by
  obtain ⟨s, -, -, rfl⟩ := Model.nextScalar_some h
  rfl

/-- **`next_scalars` keeps `checked`.** -/
theorem nextScalars_checked : ∀ (n : Nat) {t t' : Model.TState} {xs : List E},
    (Model.TM.nextScalars n).run t = some (xs, t') → t'.checked = t.checked
  | 0, t, t', xs, h => by
    change some ([], t) = some (xs, t') at h
    cases h; rfl
  | n + 1, t, t', xs, h => by
    rw [Model.nextScalars_run_succ] at h
    split at h
    · rename_i x t1 h1
      obtain ⟨r, hr, he⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨xs', t''⟩ := r
      simp only [Prod.mk.injEq] at he
      rw [← he.2, nextScalars_checked n hr, nextScalar_checked h1]
    · cases h

/-- **A successful `next_scalar` did not panic.** -/
theorem nextScalar_ok_not_fail {t t' : Model.TState} {v : E} (h : Model.TM.nextScalar.run t = some (v, t')) :
    ¬ nextScalarFail t := by
  obtain ⟨s, -, hs, -⟩ := Model.nextScalar_some h
  rintro ⟨-, hg⟩
  simp [Model.SpongeRust.observe, Model.SpongeRust.absorb, hg] at hs

/-- **A successful `next_scalars` did not panic.** -/
theorem nextScalars_ok_not_fail : ∀ (n : Nat) {t t' : Model.TState} {xs : List E},
    (Model.TM.nextScalars n).run t = some (xs, t') → ¬ nextScalarsFail n t
  | 0, _, _, _, _ => fun h => h
  | n + 1, t, t', xs, h => by
    rw [Model.nextScalars_run_succ] at h
    split at h
    · rename_i x t1 h1
      obtain ⟨r, hr, -⟩ := Option.map_eq_some_iff.1 h
      rintro (hf | ⟨v, t2, h2, hf⟩)
      · exact nextScalar_ok_not_fail h1 hf
      · rw [h1] at h2
        cases h2
        exact nextScalars_ok_not_fail n hr hf
    · cases h

/-- **`next_scalars(47)` failing fails the layer.** -/
theorem vl_none_ns {shape : Model.KeccakShape} {step : Nat} {c : KeccakClaim} {t : Model.TState}
    (h : (Model.TM.nextScalars 47).run t = none) : (Model.verifyLayerRust shape step c).run t = none := by
  simp only [Model.verifyLayerRust, StateT.run_bind, h]
  rfl

/-- **The product's check fails** where the transcript is checked and the check is false. -/
theorem check1_none {shape : Model.KeccakShape} {step : Nat} {c : KeccakClaim} {t1 : Model.TState}
    {product : List E} (h1 : t1.checked = true)
    (hne : Model.projectedRust c.mu product + Model.iotaRust shape step c * Model.sumRust c.mu ≠ c.value) :
    (vlCheck1 shape step c product).run t1 = none := by
  simp only [vlCheck1, Model.TM.whenChecked, StateT.run_bind]
  show Option.bind (some (t1.checked, t1)) _ = none
  simp only [Option.bind, h1, ↓reduceIte, StateT.run, Model.TM.require, hne]

/-- **The product's check failing fails the layer**: `next_scalars(47)` gave `product` at `t1`, the transcript is
checked, and the check is false. -/
theorem vl_none_check1 {shape : Model.KeccakShape} {step : Nat} {c : KeccakClaim} {t t1 : Model.TState}
    {product : List E} (hns : (Model.TM.nextScalars 47).run t = some (product, t1)) (hck : t.checked = true)
    (hne : Model.projectedRust c.mu product + Model.iotaRust shape step c * Model.sumRust c.mu ≠ c.value) :
    (Model.verifyLayerRust shape step c).run t = none := by
  have h1 : t1.checked = true := (nextScalars_checked 47 hns).trans hck
  have hc := check1_none (step := step) h1 hne
  simp only [vlCheck1] at hc
  simp only [Model.verifyLayerRust, StateT.run_bind, hns, Option.bind_eq_bind]
  simp only [Option.bind, hc]

/-- **`next_scalars(47)` failing without its panic is no panic of the layer.** -/
theorem not_vlFail_ns {shape : Model.KeccakShape} {step : Nat} {c : KeccakClaim} {t : Model.TState}
    (h : (Model.TM.nextScalars 47).run t = none) (hf : ¬ nextScalarsFail 47 t) : ¬ vlFail shape step c t := by
  rintro (h' | ⟨product, t1, h1, -⟩)
  · exact hf h'
  · rw [h] at h1; cases h1

/-- **The product's check failing is no panic of the layer.** -/
theorem not_vlFail_check1 {shape : Model.KeccakShape} {step : Nat} {c : KeccakClaim} {t t1 : Model.TState}
    {product : List E} (hns : (Model.TM.nextScalars 47).run t = some (product, t1)) (hck : t.checked = true)
    (hne : Model.projectedRust c.mu product + Model.iotaRust shape step c * Model.sumRust c.mu ≠ c.value) :
    ¬ vlFail shape step c t := by
  have h1 : t1.checked = true := (nextScalars_checked 47 hns).trans hck
  rintro (h' | ⟨product', t1', h1', t2, hc, -⟩)
  · exact nextScalars_ok_not_fail 47 hns h'
  · rw [hns] at h1'
    cases h1'
    rw [check1_none h1 hne] at hc
    cases hc

/-- **The first grind's bits**: `grinding_bits(46)` is `3`. -/
theorem grindBits46 : Model.grindingBitsRust (BitVec.ofNat 128 46) = 3 := by decide

/-- **The first `grind_check` failing fails the layer**: `next_scalars(47)` gave `product` at `t1`, the product's
check passed or was skipped there, and the grind is `none`. -/
theorem vl_none_grind {shape : Model.KeccakShape} {step : Nat} {c : KeccakClaim} {t t1 : Model.TState}
    {product : List E} (hns : (Model.TM.nextScalars 47).run t = some (product, t1))
    (hpc : (vlCheck1 shape step c product).run t1 = some ((), t1))
    (hg : (Model.TM.grindCheck (Model.grindingBitsRust (BitVec.ofNat 128 46))).run t1 = none) :
    (Model.verifyLayerRust shape step c).run t = none := by
  simp only [vlCheck1] at hpc
  simp only [Model.verifyLayerRust, StateT.run_bind, hns, Option.bind_eq_bind]
  simp only [Option.bind, hpc, hg]

/-- **The first `grind_check` failing without its panic is no panic of the layer.** -/
theorem not_vlFail_grind {shape : Model.KeccakShape} {step : Nat} {c : KeccakClaim} {t t1 : Model.TState}
    {product : List E} (hns : (Model.TM.nextScalars 47).run t = some (product, t1))
    (hpc : (vlCheck1 shape step c product).run t1 = some ((), t1))
    (hg : (Model.TM.grindCheck (Model.grindingBitsRust (BitVec.ofNat 128 46))).run t1 = none)
    (hf : ¬ grindFail (Model.grindingBitsRust (BitVec.ofNat 128 46)) t1) : ¬ vlFail shape step c t := by
  rintro (h' | ⟨product', t1', h1', t2, hc, hgf | ⟨t3, hg3, -⟩⟩)
  · exact nextScalars_ok_not_fail 47 hns h'
  · rw [hns] at h1'
    cases h1'
    rw [hpc] at hc
    cases hc
    exact hf hgf
  · rw [hns] at h1'
    cases h1'
    rw [hpc] at hc
    cases hc
    rw [hg] at hg3
    cases hg3

/-- **The first `grind_check`'s panic is the layer's.** -/
theorem vlFail_grind {shape : Model.KeccakShape} {step : Nat} {c : KeccakClaim} {t t1 : Model.TState}
    {product : List E} (hns : (Model.TM.nextScalars 47).run t = some (product, t1))
    (hpc : (vlCheck1 shape step c product).run t1 = some ((), t1))
    (hf : grindFail (Model.grindingBitsRust (BitVec.ofNat 128 46)) t1) : vlFail shape step c t :=
  Or.inr ⟨product, t1, hns, t1, hpc, Or.inl hf⟩

end Rv64mc.ProofF.Keccak.VerifyLayer

/-- info: 'Rv64mc.ProofF.Keccak.VerifyLayer.not_vlFail_check1' depends on axioms: [propext, Classical.choice,
  Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Keccak.VerifyLayer.not_vlFail_check1

/-- info: 'Rv64mc.ProofF.Keccak.VerifyLayer.not_vlFail_grind' depends on axioms: [propext, Classical.choice,
  Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Keccak.VerifyLayer.not_vlFail_grind
