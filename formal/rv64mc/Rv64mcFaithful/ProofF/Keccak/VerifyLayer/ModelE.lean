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
  * `tm_bind_some`, `grindCheck_ok_not_fail`, `roundPoly_ok_not_fail`, `sumcheck_ok_not_fail`
  * `vl_none_check2`, `not_vlFail_check2`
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

namespace Rv64mc.ProofF.Keccak.VerifyLayer

open LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.ProofF.Shared

/-- **A bind of the Model's monad that succeeded**: both steps succeeded. -/
theorem tm_bind_some {α β : Type} {x : Model.TM α} {f : α → Model.TM β} {t : Model.TState} {r : β × Model.TState}
    (h : (x >>= f).run t = some r) : ∃ a t1, x.run t = some (a, t1) ∧ (f a).run t1 = some r := by
  rw [StateT.run_bind] at h
  cases hx : x.run t with
  | none => rw [hx] at h; cases h
  | some p => obtain ⟨a, t1⟩ := p; rw [hx] at h; exact ⟨a, t1, rfl, h⟩

/-- **A successful `grind_check` did not panic.** -/
theorem grindCheck_ok_not_fail {bits : Nat} {t t' : Model.TState}
    (h : (Model.TM.grindCheck bits).run t = some ((), t')) : ¬ grindFail bits t := by
  rintro ⟨hb, hs, hg⟩
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 hs
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 hg
  simp [StateT.run, Model.TM.grindCheck, hb, hn, Model.SpongeRust.absorbNonce, Model.SpongeRust.absorb, hc] at h

/-- **A successful round polynomial did not panic.** -/
theorem roundPoly_ok_not_fail {count : Nat} {claim : E} {t : Model.TState} {r : List E × Model.TState} :
    ∀ e, (Model.TM.sumcheckRoundPoly count claim e).run t = some r → ¬ roundPolyFail count e t
  | none, h => by
    obtain ⟨v, t1, h1, h'⟩ := tm_bind_some h
    obtain ⟨vs, t2, h2, h''⟩ := tm_bind_some h'
    obtain ⟨u, t3, h3, -⟩ := tm_bind_some h''
    rintro (hf | ⟨v', t1', h1', hf | ⟨vs', t2', h2', hg⟩⟩)
    · exact nextScalar_ok_not_fail h1 hf
    · rw [h1, Option.some.injEq, Prod.mk.injEq] at h1'; obtain ⟨rfl, rfl⟩ := h1'
      exact nextScalars_ok_not_fail _ h2 hf
    · rw [h1, Option.some.injEq, Prod.mk.injEq] at h1'; obtain ⟨rfl, rfl⟩ := h1'
      rw [h2, Option.some.injEq, Prod.mk.injEq] at h2'; obtain ⟨rfl, rfl⟩ := h2'
      exact grindCheck_ok_not_fail h3 hg
  | some _, h => by
    obtain ⟨vs, t1, h1, h'⟩ := tm_bind_some h
    obtain ⟨u, t2, h2, -⟩ := tm_bind_some h'
    rintro (hf | ⟨vs', t1', h1', hg⟩)
    · exact nextScalars_ok_not_fail _ h1 hf
    · rw [h1, Option.some.injEq, Prod.mk.injEq] at h1'; obtain ⟨rfl, rfl⟩ := h1'
      exact grindCheck_ok_not_fail h2 hg

/-- **A successful `sumcheck` did not panic.** -/
theorem sumcheck_ok_not_fail {count : Nat} :
    ∀ (es : List (Option E)) (acc : List E × E) (t : Model.TState) (r : (List E × E) × Model.TState),
      (es.foldlM (Model.TM.sumcheckRound count) acc).run t = some r → ¬ sumcheckFail count es acc t
  | [], _, _, _, _ => fun h => h
  | e :: es, acc, t, r, h => by
    rw [List.foldlM_cons] at h
    obtain ⟨acc1, t1, h1, h'⟩ := tm_bind_some h
    obtain ⟨m, tm, hm, -⟩ := tm_bind_some h1
    rintro (hf | ⟨acc', t', h1', hf⟩)
    · exact roundPoly_ok_not_fail e hm hf
    · rw [h1, Option.some.injEq, Prod.mk.injEq] at h1'; obtain ⟨rfl, rfl⟩ := h1'
      exact sumcheck_ok_not_fail es acc1 t1 r h' hf

/-- **The layer's check failing fails the layer**: every step before it succeeded, and the check is `none`. -/
theorem vl_none_check2 {shape : Model.KeccakShape} {step : Nat} {c : KeccakClaim}
    {t t1 tg t2 t3 t4 t5 : Model.TState} {product point lp tt : List E} {s v1 v2 : E}
    (hns : (Model.TM.nextScalars 47).run t = some (product, t1))
    (hpc : (vlCheck1 shape step c product).run t1 = some ((), t1))
    (hg : (Model.TM.grindCheck (Model.grindingBitsRust (BitVec.ofNat 128 46))).run t1 = some ((), tg))
    (hs : Model.TM.sample.run tg = some (s, t2))
    (h1 : (Model.TM.sumcheck (Model.polyEvalRust product s) 3 (c.point.map some)).run t2 = some ((point, v1), t3))
    (h2 : (Model.TM.sumcheck v1 4 (List.replicate 11 none)).run t3 = some ((lp, v2), t4))
    (h3 : (Model.TM.nextScalars 3).run t4 = some (tt, t5))
    (hc : (vlCheck2 c (Model.sumRust (Model.instanceWeightsRust s)) lp v2 tt).run t5 = none) :
    (Model.verifyLayerRust shape step c).run t = none := by
  simp only [vlCheck1] at hpc
  simp only [vlCheck2] at hc
  simp only [Model.verifyLayerRust, StateT.run_bind, hns, Option.bind_eq_bind]
  simp only [Option.bind, hpc, hg, hs, h1, h2, h3, hc]

/-- **The layer's check failing is no panic of the layer.** -/
theorem not_vlFail_check2 {shape : Model.KeccakShape} {step : Nat} {c : KeccakClaim}
    {t t1 tg t2 t3 t4 t5 : Model.TState} {product point lp tt : List E} {s v1 v2 : E}
    (hns : (Model.TM.nextScalars 47).run t = some (product, t1))
    (hpc : (vlCheck1 shape step c product).run t1 = some ((), t1))
    (hg : (Model.TM.grindCheck (Model.grindingBitsRust (BitVec.ofNat 128 46))).run t1 = some ((), tg))
    (hs : Model.TM.sample.run tg = some (s, t2))
    (h1 : (Model.TM.sumcheck (Model.polyEvalRust product s) 3 (c.point.map some)).run t2 = some ((point, v1), t3))
    (h2 : (Model.TM.sumcheck v1 4 (List.replicate 11 none)).run t3 = some ((lp, v2), t4))
    (h3 : (Model.TM.nextScalars 3).run t4 = some (tt, t5))
    (hc : (vlCheck2 c (Model.sumRust (Model.instanceWeightsRust s)) lp v2 tt).run t5 = none) :
    ¬ vlFail shape step c t := by
  rintro (hf | ⟨product', t1', h1', t2', hc1, hgf | ⟨t3', hg3, s', t4', hs4, hf | ⟨point', v1', t5', hsc1,
    hf | ⟨lp', v2', t6', hsc2, hf | ⟨ts', t7', hn3, t8', hc2, -⟩⟩⟩⟩⟩)
  · exact nextScalars_ok_not_fail 47 hns hf
  all_goals rw [hns, Option.some.injEq, Prod.mk.injEq] at h1'; obtain ⟨rfl, rfl⟩ := h1'
  all_goals rw [hpc, Option.some.injEq, Prod.mk.injEq] at hc1; obtain ⟨-, rfl⟩ := hc1
  · exact grindCheck_ok_not_fail hg hgf
  all_goals rw [hg, Option.some.injEq, Prod.mk.injEq] at hg3; obtain ⟨-, rfl⟩ := hg3
  all_goals rw [hs, Option.some.injEq, Prod.mk.injEq] at hs4; obtain ⟨rfl, rfl⟩ := hs4
  · exact sumcheck_ok_not_fail _ _ _ _ h1 hf
  all_goals rw [h1, Option.some.injEq, Prod.mk.injEq, Prod.mk.injEq] at hsc1; obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hsc1
  · exact sumcheck_ok_not_fail _ _ _ _ h2 hf
  all_goals rw [h2, Option.some.injEq, Prod.mk.injEq, Prod.mk.injEq] at hsc2; obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hsc2
  · exact nextScalars_ok_not_fail 3 h3 hf
  rw [h3, Option.some.injEq, Prod.mk.injEq] at hn3; obtain ⟨rfl, rfl⟩ := hn3
  rw [hc] at hc2; cases hc2

end Rv64mc.ProofF.Keccak.VerifyLayer
