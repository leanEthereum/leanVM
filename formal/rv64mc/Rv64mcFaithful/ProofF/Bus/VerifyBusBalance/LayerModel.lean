/-
  Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.LayerModel

  **The Model of a GKR layer's front** (wave B2, parts B10 to B13): the layer's two grinds are zero bits, so a layer
  never panics (`not_stepFail`, `not_loopFail`: every other panic needs a ground challenge, which the combiner's
  `sample` clears); the loop's heads keep `|pt| + L = depth` (`heads_inv`), and a layer's `none` at a head is the
  contract's `none` without a panic (`vbb_errL`). The steps of `scRun` and `chRun` from the transcript's.

  ## Main results

  * `gb_two`, `gb_step`, `grind_zero`: the zero-bit grinds
  * `not_stepFail`, `not_loopFail`, `heads_inv`, `vbb_gkr_fail`, `vbb_gkr_none`, `vbb_errL`
  * `sc_run`, `step_none_sc`, `ch_run1`, `step_none_ch`, `heads_layer`
-/

import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.Wts
import Rv64mc.Model.Complete.A3

namespace Rv64mc.ProofF.Bus.VerifyBusBalance

open Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier

variable {l : Model.LayoutRust} {bc : Model.BytecodeRust} {t : Model.TState}

/-! ## Zero-bit grinds -/

theorem gb_two : Model.grindingBitsRust (BitVec.ofNat 128 (3 - 1)) = 0 := by decide

theorem gb_step (L : Nat) :
    Model.grindingBitsRust (BitVec.ofNat 128 (layerStep L <<< (if L == layerStep L then 1 else 0))) = 0 := by
  dsimp only [layerStep]
  split <;> split <;> decide

theorem grind_zero (t : Model.TState) : (Model.TM.grindCheck 0).run t = some ((), t) := rfl

/-! ## No layer panics -/

theorem not_stepFail (L : Nat) (vs pt : List E) (t : Model.TState) : ¬ gkrStepFail L vs pt t := by
  unfold gkrStepFail
  rintro (hg | ⟨_, t1, h1, c, t2, h2, h⟩)
  · exact hg.1 gb_two
  · rw [gb_two, grind_zero, Option.some.injEq, Prod.mk.injEq] at h1
    obtain ⟨-, rfl⟩ := h1
    have g2 := sample_ground0 h2
    rcases h with h | ⟨xc, t3, h3, h⟩
    · exact not_sumcheckFail g2 h
    have g3 := sumcheck_ground0 g2 h3
    rcases h with h | ⟨c0, t4, h4, h⟩
    · exact not_nextScalarsFail g3 h
    have g4 := nextScalars_ground0 g3 h4
    rcases h with h | ⟨c1, t5, h5, h⟩
    · exact not_nextScalarsFail g4 h
    have g5 := nextScalars_ground0 g4 h5
    rcases h with h | ⟨c2, t6, h6, ⟨⟩, t7, -, h⟩
    · exact not_nextScalarsFail g5 h
    have e := gb_step L
    dsimp only [layerStep] at e
    exact h.1 (by convert e using 4)

theorem not_loopFail : ∀ (L : Nat) (vs pt : List E) (t : Model.TState), ¬ gkrLoopFail L vs pt t := by
  intro L
  induction L using Nat.strong_induction_on with
  | _ L ih =>
    intro vs pt t h
    rw [gkrLoopFail] at h
    by_cases hL : 0 < L
    · simp only [hL, ↓reduceDIte] at h
      rcases h with h | ⟨vp, t', -, h⟩
      · exact not_stepFail L vs pt t h
      · exact ih _ (by split <;> omega) _ _ _ h
    · simp only [hL, ↓reduceDIte] at h

/-! ## The loop's heads -/

theorem heads_inv : ∀ (d : Nat) (v p : List E) (t : Model.TState) {L : Nat} {vs pt : List E} {ti : Model.TState},
    (L, vs, pt, ti) ∈ gkrHeads d v p t → 0 < L ∧ pt.length + L = d + p.length ∧
      ((Model.gkrStepRust L vs pt).run ti = none → (Model.gkrLoopRust d v p).run t = none) := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro v p t L vs pt ti h
    rw [gkrHeads] at h
    by_cases hd : 0 < d
    · simp only [hd, ↓reduceDIte] at h
      rcases List.mem_cons.1 h with he | h
      · simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl, rfl, rfl⟩ := he
        refine ⟨hd, by omega, fun hn => ?_⟩
        rw [Model.gkrLoopRust]
        simp only [hd, ↓reduceDIte]
        exact bind_none hn
      · rcases hs : (Model.gkrStepRust d v p).run t with _ | ⟨⟨v', p'⟩, t'⟩ <;> simp only [hs] at h
        · exact absurd h List.not_mem_nil
        have hlen := Model.Returns.gkrStep d v p t (v', p') t' hs
        simp only at hlen
        obtain ⟨h1, h2, h3⟩ := ih _ (by split <;> omega) v' p' t' h
        refine ⟨h1, ?_, fun hn => ?_⟩
        · rw [h2, hlen]
          split <;> omega
        · rw [Model.gkrLoopRust]
          simp only [hd, ↓reduceDIte]
          exact bind_some hs (h3 hn)
    · simp only [hd, ↓reduceDIte, List.not_mem_nil] at h

/-! ## The contract's Model after `gkr0Run` -/

/-- **A panic of the contract after `gkr0Run`** is the GKR loop's, or comes after it. -/
theorem vbb_gkr_fail {w : List E} {b sh ct : E} {tc : Model.TState}
    (h0 : (gkr0Run l).run t = some ((w, b, sh, ct), tc)) (hF : VerifyBusBalanceFail l bc t) :
    gkrLoopFail (busDepth l) [sh, sh, ct] [] tc ∨
      ∃ vp t', (Model.gkrLoopRust (busDepth l) [sh, sh, ct] []).run tc = some (vp, t') := by
  unfold gkr0Run at h0
  obtain ⟨⟨w', b'⟩, tw, hw, h0⟩ := bind_some_inv h0
  obtain ⟨sh', t1, h1, h0⟩ := bind_some_inv h0
  obtain ⟨ct', t3, h2, h0⟩ := bind_some_inv h0
  simp only [StateT.run_pure] at h0
  obtain ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩ := h0
  obtain ⟨tg, t2, hg1, hs2, rfl, rfl⟩ := wts_dec hw
  unfold grdRun at hg1
  obtain ⟨⟨⟩, t', hr, hg⟩ := bind_some_inv hg1
  have hd : busDepth l < 64 := hF.1
  have e : (Model.TM.require (busDepth l < 64)).run t = some ((), t) := by simp [StateT.run, Model.TM.require, hd]
  rw [e, Option.some.injEq, Prod.mk.injEq] at hr
  obtain ⟨-, rfl⟩ := hr
  rcases hF.2 with hg0 | ⟨_, tg', hg', w', t2', hs', b', tw', hb', hF⟩
  · exact absurd (grindFail_none hg0) (by unfold busDepth at hg; rw [hg]; simp)
  · unfold busDepth at hg
    rw [hg, Option.some.injEq, Prod.mk.injEq] at hg'
    obtain ⟨-, rfl⟩ := hg'
    rw [show (1 <<< 4 : Nat) = 16 from rfl, hs2, Option.some.injEq, Prod.mk.injEq] at hs'
    obtain ⟨rfl, rfl⟩ := hs'
    rw [TranscriptStep.sample_run, Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    rcases hF with h | ⟨sh2, t1', hsh, hF⟩
    · exact absurd (nextScalarFail_none h) (by rw [h1]; simp)
    rw [h1, Option.some.injEq, Prod.mk.injEq] at hsh
    obtain ⟨rfl, rfl⟩ := hsh
    rcases hF with h | ⟨ct2, t3', hct, hF⟩
    · exact absurd (nextScalarFail_none h) (by rw [h2]; simp)
    rw [h2, Option.some.injEq, Prod.mk.injEq] at hct
    obtain ⟨rfl, rfl⟩ := hct
    rcases hF with h | ⟨vp, t4, hvp, -⟩
    · exact .inl h
    · exact .inr ⟨vp, t4, hvp⟩

/-- **The contract's Model where the GKR loop fails** after `gkr0Run`. -/
theorem vbb_gkr_none {w : List E} {b sh ct : E} {tc : Model.TState}
    (h0 : (gkr0Run l).run t = some ((w, b, sh, ct), tc))
    (hn : (Model.gkrLoopRust (busDepth l) [sh, sh, ct] []).run tc = none) :
    (Model.verifyBusBalanceRust l bc).run t = none := by
  unfold gkr0Run at h0
  obtain ⟨⟨w', b'⟩, tw, hw, h0⟩ := bind_some_inv h0
  obtain ⟨sh', t1, h1, h0⟩ := bind_some_inv h0
  obtain ⟨ct', t3, h2, h0⟩ := bind_some_inv h0
  simp only [StateT.run_pure] at h0
  obtain ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩ := h0
  obtain ⟨tg, t2, hg, hs, rfl, rfl⟩ := wts_dec hw
  unfold Model.verifyBusBalanceRust
  exact bind_bind_some hg (bind_some hs (bind_some (TranscriptStep.sample_run _) (bind_none (bind_some h1
    (bind_some h2 (bind_none hn))))))

/-- **A layer's `none` at a head** is the contract's `none`, without a panic. -/
theorem vbb_errL {w : List E} {b sh ct : E} {tc : Model.TState} {L : Nat} {vs pt : List E} {ti : Model.TState}
    (hH : Head l t w b sh ct tc L vs pt ti) (hn : (Model.gkrStepRust L vs pt).run ti = none) :
    (Model.verifyBusBalanceRust l bc).run t = none ∧ ¬ VerifyBusBalanceFail l bc t := by
  have hl := (heads_inv _ _ _ _ hH.2).2.2 hn
  refine ⟨vbb_gkr_none hH.1 hl, fun hF => ?_⟩
  rcases vbb_gkr_fail hH.1 hF with h | ⟨vp, t', h⟩
  · exact not_loopFail _ _ _ _ h
  · rw [hl] at h; cases h

/-- **A head's layer and point**: `0 < L`, and `|pt| + L` the depth. -/
theorem heads_layer {w : List E} {b sh ct : E} {tc : Model.TState} {L : Nat} {vs pt : List E} {ti : Model.TState}
    (hH : Head l t w b sh ct tc L vs pt ti) : 0 < L ∧ pt.length + L = busDepth l := by
  obtain ⟨h1, h2, -⟩ := heads_inv _ _ _ _ hH.2
  simpa using And.intro h1 h2

/-! ## The layer's steps -/

/-- **`scRun`** from the combiner's `sample` and the sumcheck. -/
theorem sc_run {L : Nat} {vs pt xs : List E} {cl : E} {ti ts : Model.TState}
    (hs : (Model.TM.sumcheck (Model.polyEvalRust vs ti.sponge.sample.1) ((1 <<< layerStep L) + 1)
      (pt.map some)).run { ti with sponge := ti.sponge.sample.2 } = some ((xs, cl), ts)) :
    (scRun L vs pt).run ti = some ((ti.sponge.sample.1, xs, cl), ts) := by
  unfold scRun
  rw [gb_two, StateT.run_bind, grind_zero]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [StateT.run_bind, TranscriptStep.sample_run]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [StateT.run_bind, hs]
  rfl

/-- **The layer's `none` at its sumcheck.** -/
theorem step_none_sc {L : Nat} {vs pt : List E} {ti : Model.TState}
    (hs : (Model.TM.sumcheck (Model.polyEvalRust vs ti.sponge.sample.1) ((1 <<< layerStep L) + 1)
      (pt.map some)).run { ti with sponge := ti.sponge.sample.2 } = none) :
    (Model.gkrStepRust L vs pt).run ti = none := by
  unfold Model.gkrStepRust
  rw [gb_two]
  exact bind_some (grind_zero ti) (bind_some (TranscriptStep.sample_run ti) (bind_none hs))

/-- **`chRun`** from `scRun` and the first `j` children. -/
theorem ch_run {L : Nat} {vs pt xs : List E} {c cl : E} {ti ts tj : Model.TState} {j : Nat}
    {cs : List (List E)} (hs : (scRun L vs pt).run ti = some ((c, xs, cl), ts))
    (hc : (childrenRun (1 <<< layerStep L) j).run ts = some (cs, tj)) :
    (chRun L vs pt j).run ti = some ((c, xs, cl, cs), tj) := by
  unfold chRun
  rw [StateT.run_bind, hs]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [StateT.run_bind, hc]
  rfl

/-- **`childrenRun` one more**: a child after the first `j`. -/
theorem children_snoc (n : Nat) : ∀ (j : Nat) {t t1 t2 : Model.TState} {cs : List (List E)} {c : List E},
    (childrenRun n j).run t = some (cs, t1) → (Model.TM.nextScalars n).run t1 = some (c, t2) →
    (childrenRun n (j + 1)).run t = some (cs ++ [c], t2)
  | 0, t, t1, t2, cs, c, h1, h2 => by
    simp only [childrenRun, StateT.run_pure] at h1
    obtain ⟨rfl, rfl⟩ := h1
    simp only [childrenRun, StateT.run_bind, h2, Option.bind_eq_bind, Option.bind_some, StateT.run_pure]
    rfl
  | j + 1, t, t1, t2, cs, c, h1, h2 => by
    unfold childrenRun at h1
    obtain ⟨c0, t0, h0, h1⟩ := bind_some_inv h1
    obtain ⟨cs', t1', h1', h1⟩ := bind_some_inv h1
    simp only [StateT.run_pure] at h1
    obtain ⟨rfl, rfl⟩ := h1
    have ih := children_snoc n j h1' h2
    unfold childrenRun
    simp only [StateT.run_bind, h0, ih, Option.bind_eq_bind, Option.bind_some, StateT.run_pure,
      List.cons_append]
    rfl

/-- **The layer's `none` at a child's `next_scalars`** (the first `j < 3` pulled). -/
theorem step_none_ch {L : Nat} {vs pt xs : List E} {c cl : E} {ti ts tj : Model.TState} {j : Nat}
    {cs : List (List E)} (hs : (scRun L vs pt).run ti = some ((c, xs, cl), ts))
    (hc : (childrenRun (1 <<< layerStep L) j).run ts = some (cs, tj)) (hj : j < 3)
    (hn : (Model.TM.nextScalars (1 <<< layerStep L)).run tj = none) :
    (Model.gkrStepRust L vs pt).run ti = none := by
  unfold scRun at hs
  rw [gb_two] at hs
  obtain ⟨⟨⟩, t0, h0, hs⟩ := bind_some_inv hs
  rw [grind_zero, Option.some.injEq, Prod.mk.injEq] at h0
  obtain ⟨-, rfl⟩ := h0
  obtain ⟨c', t1, h1, hs⟩ := bind_some_inv hs
  obtain ⟨⟨x', cl'⟩, t2, h2, hs⟩ := bind_some_inv hs
  simp only [StateT.run_pure] at hs
  obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := hs
  unfold Model.gkrStepRust
  rw [gb_two]
  refine bind_some (grind_zero ti) (bind_some h1 (bind_some h2 ?_))
  dsimp only [layerStep] at hc hn
  interval_cases j
  · simp only [childrenRun, StateT.run_pure] at hc
    obtain ⟨-, rfl⟩ := hc
    exact bind_none hn
  · unfold childrenRun at hc
    obtain ⟨c0, ta, ha, hc⟩ := bind_some_inv hc
    simp only [childrenRun] at hc
    obtain ⟨_, tb, hb, hc⟩ := bind_some_inv hc
    simp only [StateT.run_pure] at hb hc
    obtain ⟨-, rfl⟩ := hb
    obtain ⟨-, rfl⟩ := hc
    exact bind_some ha (bind_none hn)
  · unfold childrenRun at hc
    obtain ⟨c0, ta, ha, hc⟩ := bind_some_inv hc
    obtain ⟨cs1, tb, hb, hc⟩ := bind_some_inv hc
    unfold childrenRun at hb
    obtain ⟨c1, td, hd, hb⟩ := bind_some_inv hb
    simp only [childrenRun] at hb
    obtain ⟨_, te, he, hb⟩ := bind_some_inv hb
    simp only [StateT.run_pure] at hc he hb
    obtain ⟨-, rfl⟩ := he
    obtain ⟨-, rfl⟩ := hb
    obtain ⟨-, rfl⟩ := hc
    exact bind_some ha (bind_some hd (bind_none hn))

end Rv64mc.ProofF.Bus.VerifyBusBalance
