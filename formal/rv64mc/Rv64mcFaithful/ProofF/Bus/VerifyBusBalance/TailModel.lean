/-
  Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.TailModel

  **The Model after the GKR** (wave B2, parts B24 to B30): what the contract's panic says once `memRun` has
  succeeded (`vbbTail`, the conjuncts of `VerifyBusBalanceFail` after the count's check), the transcript without a
  ground challenge from the GKR on (`mem_ground0`), and the contract's `none` where a step after the count's check
  fails (`rest_none`).

  ## Main definitions

  * `vbbTail`: `VerifyBusBalanceFail`'s conjuncts after the count's check
  * `vbbRest`: `verifyBusBalanceRust` after the count's check

  ## Main results

  * `mem_dec`, `vbb_tail`, `step_ground0`, `loop_ground0`, `mem_ground0`, `mem_ptlen`, `loop_vlen`, `mem_tvlen`,
    `rest_none`
-/

import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.GkrLoop

namespace Rv64mc.ProofF.Bus.VerifyBusBalance

open Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.ProofF.Bytecode.Evaluate (EvaluateFail)

variable {l : Model.LayoutRust} {bc : Model.BytecodeRust} {t : Model.TState}

/-- **`VerifyBusBalanceFail`'s conjuncts after the count's check**, at the weights, `beta`, the GKR's values and
point `vp`, and the transcript `t`. -/
def vbbTail (l : Model.LayoutRust) (bc : Model.BytecodeRust) (weights : List E) (beta : E) (vp : List E × List E)
    (t : Model.TState) : Prop :=
  let pushL := Model.busLayoutRust [0, l.logMemory, l.logBytecode] l.push
  let pullL := Model.busLayoutRust [0, l.logMemory, l.logBytecode] l.pull
  let countL := Model.busLayoutRust [] l.count
  vp.2.length < l.logMemory ∨ vp.2.length < l.logBytecode ∨
    nextScalarsFail 2 t ∨ Then (Model.TM.nextScalars 2) t fun memory t =>
    nextScalarFail t ∨ Then Model.TM.nextScalar t fun memoryFinal t =>
    nextScalarFail t ∨ Then Model.TM.nextScalar t fun bytecodeFinal t =>
    memory.length < 2 ∨
    nextScalarFail t ∨ Then Model.TM.nextScalar t fun share t =>
    sumcheckFail 3 (List.replicate 4 none) ([], share) t ∨
    Then (Model.TM.sumcheck share 3 (List.replicate 4 none)) t fun sc t =>
    nextScalarFail t ∨ Then Model.TM.nextScalar t fun bv t =>
    (t.checked = true ∧ (Model.dotRust (Model.eqKernelRust sc.1) weights = none ∨
      ∃ d, Model.dotRust (Model.eqKernelRust sc.1) weights = some d ∧ sc.2 = d * bv ∧
        EvaluateFail bc (vp.2.take l.logBytecode ++ sc.1))) ∨
    Then (Model.TM.whenChecked (do
      let d ← Model.TM.ofOption (Model.dotRust (Model.eqKernelRust sc.1) weights)
      Model.TM.require (sc.2 = d * bv)
      let v ← Model.TM.ofOption (Model.evaluateRust bc (vp.2.take l.logBytecode ++ sc.1))
      Model.TM.require (v = bv))) t fun _ _ =>
    let mi := Model.indexMleRust (vp.2.take l.logMemory)
    let bi := Model.indexMleRust (vp.2.take l.logBytecode)
    let fw := Model.frameworkRust weights memory mi bi share (Model.gpowRust 0) 1 1
    let fwPull := Model.frameworkRust weights memory mi bi share
      (Model.gpowRust ((1#64 <<< (l.logBytecode % 64)) - 1#64)) memoryFinal bytecodeFinal
    let forms0 := List.replicate l.tables.length (List.replicate 3 ({} : Form))
    fw = none ∨ fwPull = none ∨ ∃ fpush fpull, fw = some fpush ∧ fwPull = some fpull ∧
      (sideFail l.tables vp.2 vp.1 forms0 0 l.push pushL fpush weights beta ∨
        ∃ r0, Model.sideRust l.tables vp.2 vp.1 forms0 0 l.push pushL fpush weights beta = some r0 ∧
          (sideFail l.tables vp.2 vp.1 r0.1 1 l.pull pullL fpull weights beta ∨
            ∃ r1, Model.sideRust l.tables vp.2 vp.1 r0.1 1 l.pull pullL fpull weights beta = some r1 ∧
              sideFail l.tables vp.2 vp.1 r1.1 2 l.count countL [] [1] 0))

/-- **`memRun` taken apart**: the weights and `beta`, the GKR, the count's check (which keeps the transcript). -/
theorem mem_dec {w : List E} {b ct : E} {pt tv : List E} {tm : Model.TState}
    (h : (memRun l).run t = some ((w, b, ct, pt, tv), tm)) :
    ∃ tw tg, (wtsRun l).run t = some ((w, b), tw) ∧
      (Model.verifyGkrRust (busDepth l)).run tw = some ((ct, pt, tv), tg) ∧
      (Model.TM.whenChecked (Model.TM.require (ct ≠ 0))).run tg = some ((), tm) ∧ tm = tg := by
  unfold memRun at h
  obtain ⟨⟨w', b'⟩, tw, hw, h⟩ := bind_some_inv h
  obtain ⟨⟨ct', pt', tv'⟩, tg, hg, h⟩ := bind_some_inv h
  obtain ⟨⟨⟩, t3, hc, h⟩ := bind_some_inv h
  simp only [StateT.run_pure] at h
  obtain ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩ := h
  exact ⟨tw, tg, hw, hg, hc, whenChecked_state (fun _ _ h => require_state h) hc⟩

/-- **The contract's panic after `memRun`** is one of `vbbTail`'s. -/
theorem vbb_tail {w : List E} {b ct : E} {pt tv : List E} {tm : Model.TState}
    (h : (memRun l).run t = some ((w, b, ct, pt, tv), tm)) (hF : VerifyBusBalanceFail l bc t) :
    vbbTail l bc w b (tv, pt) tm := by
  obtain ⟨tw, tg, hw, hg, hc, rfl⟩ := mem_dec h
  unfold Model.verifyGkrRust at hg
  obtain ⟨sh, t1, h1, hg⟩ := bind_some_inv hg
  obtain ⟨ct', t2, h2, hg⟩ := bind_some_inv hg
  obtain ⟨⟨tv', pt'⟩, t3, hl, hg⟩ := bind_some_inv hg
  simp only [StateT.run_pure] at hg
  obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := hg
  obtain ⟨tg', t2', hg1, hs2, rfl, rfl⟩ := wts_dec hw
  unfold grdRun at hg1
  obtain ⟨⟨⟩, t', hr, hg'⟩ := bind_some_inv hg1
  have hd : busDepth l < 64 := hF.1
  have e : (Model.TM.require (busDepth l < 64)).run t = some ((), t) := by simp [StateT.run, Model.TM.require, hd]
  rw [e, Option.some.injEq, Prod.mk.injEq] at hr
  obtain ⟨-, rfl⟩ := hr
  rcases hF.2 with hg0 | ⟨_, tg'', hg'', w', t2'', hs', b', tw', hb', hF⟩
  · exact absurd (grindFail_none hg0) (by unfold busDepth at hg'; rw [hg']; simp)
  · unfold busDepth at hg'
    rw [hg', Option.some.injEq, Prod.mk.injEq] at hg''
    obtain ⟨-, rfl⟩ := hg''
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
    rcases hF with h | ⟨vp, t4, hvp, u, t5, hu, hT⟩
    · exact absurd h (not_loopFail _ _ _ _)
    unfold busDepth at hl
    rw [hl, Option.some.injEq, Prod.mk.injEq] at hvp
    obtain ⟨rfl, rfl⟩ := hvp
    rw [hc, Option.some.injEq, Prod.mk.injEq] at hu
    obtain ⟨-, rfl⟩ := hu
    exact hT

/-- **A GKR step leaves no ground challenge.** -/
theorem step_ground0 {L : Nat} {vs pt : List E} {r : List E × List E} {t1 t2 : Model.TState}
    (h : (Model.gkrStepRust L vs pt).run t1 = some (r, t2)) : Ground0 t2 := by
  unfold Model.gkrStepRust at h
  obtain ⟨⟨⟩, ta, ha, h⟩ := bind_some_inv h
  obtain ⟨c, tb, hb, h⟩ := bind_some_inv h
  obtain ⟨xc, tc, hc, h⟩ := bind_some_inv h
  obtain ⟨c0, td, hd, h⟩ := bind_some_inv h
  obtain ⟨c1, te, he, h⟩ := bind_some_inv h
  obtain ⟨c2, tf, hf, h⟩ := bind_some_inv h
  obtain ⟨⟨⟩, tg, hg, h⟩ := bind_some_inv h
  obtain ⟨⟨⟩, th, hh, h⟩ := bind_some_inv h
  obtain ⟨ys, ti, hi, h⟩ := bind_some_inv h
  obtain ⟨vs', tj, hj, h⟩ := bind_some_inv h
  simp only [StateT.run_pure] at h
  obtain ⟨-, rfl⟩ := h
  have g1 := sample_ground0 hb
  have g2 := sumcheck_ground0 g1 hc
  have g3 := nextScalars_ground0 (nextScalars_ground0 (nextScalars_ground0 g2 hd) he) hf
  have g4 : Ground0 tg := whenChecked_state (fun _ _ h => require_state h) hg ▸ g3
  have e5 : th = tg := by
    have := gb_step L
    rw [show (if L % 2 = 1 then 1 else 2) = layerStep L from rfl, this, grind_zero] at hh
    simpa using hh.symm
  exact (ofOption_state hj) ▸ samples_ground0 (e5 ▸ g4) hi

/-- **The GKR loop keeps no ground challenge.** -/
theorem loop_ground0 : ∀ (L : Nat) {vs pt : List E} {r : List E × List E} {t1 t2 : Model.TState}, Ground0 t1 →
    (Model.gkrLoopRust L vs pt).run t1 = some (r, t2) → Ground0 t2 := by
  intro L
  induction L using Nat.strong_induction_on with
  | _ L ih =>
    intro vs pt r t1 t2 h0 h
    rw [Model.gkrLoopRust] at h
    by_cases hL : 0 < L
    · simp only [hL, ↓reduceDIte] at h
      obtain ⟨⟨v', p'⟩, t', h1, h2⟩ := bind_some_inv h
      exact ih _ (by split <;> omega) (step_ground0 h1) h2
    · simp only [hL, ↓reduceDIte] at h
      have e : (pure (vs, pt) : Model.TM (List E × List E)).run t1 = some ((vs, pt), t1) := rfl
      rw [e, Option.some.injEq, Prod.mk.injEq] at h
      exact h.2 ▸ h0

/-- **No ground challenge after `memRun`.** -/
theorem mem_ground0 {w : List E} {b ct : E} {pt tv : List E} {tm : Model.TState}
    (h : (memRun l).run t = some ((w, b, ct, pt, tv), tm)) : Ground0 tm := by
  obtain ⟨tw, tg, -, hg, -, rfl⟩ := mem_dec h
  unfold Model.verifyGkrRust at hg
  obtain ⟨sh, t1, h1, hg⟩ := bind_some_inv hg
  obtain ⟨ct', t2, h2, hg⟩ := bind_some_inv hg
  obtain ⟨⟨tv', pt'⟩, t3, hl, hg⟩ := bind_some_inv hg
  simp only [StateT.run_pure] at hg
  obtain ⟨-, rfl⟩ := hg
  exact loop_ground0 _ (nextScalar_ground0 h2) hl

/-- **The point has `busDepth l` coordinates**, below `64`. -/
theorem mem_ptlen {w : List E} {b ct : E} {pt tv : List E} {tm : Model.TState}
    (h : (memRun l).run t = some ((w, b, ct, pt, tv), tm)) : pt.length = busDepth l ∧ busDepth l < 64 := by
  obtain ⟨tw, tg, hw, hg, -, -⟩ := mem_dec h
  unfold Model.verifyGkrRust at hg
  obtain ⟨sh, t1, h1, hg⟩ := bind_some_inv hg
  obtain ⟨ct', t2, h2, hg⟩ := bind_some_inv hg
  obtain ⟨⟨tv', pt'⟩, t3, hl, hg⟩ := bind_some_inv hg
  simp only [StateT.run_pure] at hg
  obtain ⟨⟨-, rfl, rfl⟩, -⟩ := hg
  exact gkr_pt_len (gkr0_model hw h1 h2) hl

/-- **The GKR loop's values are three**, from three. -/
theorem loop_vlen : ∀ (L : Nat) {vs pt : List E} {r : List E × List E} {t1 t2 : Model.TState}, vs.length = 3 →
    (Model.gkrLoopRust L vs pt).run t1 = some (r, t2) → r.1.length = 3 := by
  intro L
  induction L using Nat.strong_induction_on with
  | _ L ih =>
    intro vs pt r t1 t2 h0 h
    rw [Model.gkrLoopRust] at h
    by_cases hL : 0 < L
    · simp only [hL, ↓reduceDIte] at h
      obtain ⟨⟨v', p'⟩, t', h1, h2⟩ := bind_some_inv h
      exact ih _ (by split <;> omega) (step_vlen L vs pt t1 _ t' h1) h2
    · simp only [hL, ↓reduceDIte] at h
      have e : (pure (vs, pt) : Model.TM (List E × List E)).run t1 = some ((vs, pt), t1) := rfl
      rw [e, Option.some.injEq, Prod.mk.injEq] at h
      exact h.1 ▸ h0

/-- **The tree values are three.** -/
theorem mem_tvlen {w : List E} {b ct : E} {pt tv : List E} {tm : Model.TState}
    (h : (memRun l).run t = some ((w, b, ct, pt, tv), tm)) : tv.length = 3 := by
  obtain ⟨tw, tg, -, hg, -, -⟩ := mem_dec h
  unfold Model.verifyGkrRust at hg
  obtain ⟨sh, t1, h1, hg⟩ := bind_some_inv hg
  obtain ⟨ct', t2, h2, hg⟩ := bind_some_inv hg
  obtain ⟨⟨tv', pt'⟩, t3, hl, hg⟩ := bind_some_inv hg
  simp only [StateT.run_pure] at hg
  obtain ⟨⟨-, -, rfl⟩, -⟩ := hg
  exact loop_vlen _ rfl hl

/-- **`verifyBusBalanceRust` after the count's check**, at the weights `w`, `beta`, the point and the tree values. -/
def vbbRest (l : Model.LayoutRust) (bc : Model.BytecodeRust) (w : List E) (b : E) (pt tv : List E) :
    Model.TM Model.BusResultRust := do
  let pushLayout := Model.busLayoutRust [0, l.logMemory, l.logBytecode] l.push
  let pullLayout := Model.busLayoutRust [0, l.logMemory, l.logBytecode] l.pull
  let countLayout := Model.busLayoutRust [] l.count
  let memoryLow := pt.take l.logMemory
  let bytecodeLow := pt.take l.logBytecode
  let memory ← Model.TM.nextScalars 2
  let memoryFinal ← Model.TM.nextScalar
  let bytecodeFinal ← Model.TM.nextScalar
  let claims : List ColumnClaim :=
    ([0, 1].map fun column ↦ (⟨column, memoryLow, memory.getD column 0⟩ : ColumnClaim)) ++
      [⟨2, memoryLow, memoryFinal⟩, ⟨3, bytecodeLow, bytecodeFinal⟩]
  let memoryIndex := Model.indexMleRust memoryLow
  let bytecodeIndex := Model.indexMleRust bytecodeLow
  let bytecodeShare ← Model.TM.nextScalar
  let (slotPoint, claim) ← Model.TM.sumcheck bytecodeShare 3 (List.replicate 4 none)
  let bytecodeValue ← Model.TM.nextScalar
  let bytecodePoint := bytecodeLow ++ slotPoint
  Model.TM.whenChecked (do
    let d ← Model.TM.ofOption (Model.dotRust (Model.eqKernelRust slotPoint) w)
    Model.TM.require (claim = d * bytecodeValue)
    let v ← Model.TM.ofOption (Model.evaluateRust bc bytecodePoint)
    Model.TM.require (v = bytecodeValue))
  let pushFingerprints ← Model.TM.ofOption
    (Model.frameworkRust w memory memoryIndex bytecodeIndex bytecodeShare (Model.gpowRust 0) 1 1)
  let pullFingerprints ← Model.TM.ofOption
    (Model.frameworkRust w memory memoryIndex bytecodeIndex bytecodeShare
      (Model.gpowRust ((1#64 <<< (l.logBytecode % 64)) - 1#64)) memoryFinal bytecodeFinal)
  let forms0 := List.replicate l.tables.length (List.replicate 3 ({} : Form))
  let (forms1, total0) ← Model.TM.ofOption (Model.sideRust l.tables pt tv forms0 0 l.push
    pushLayout pushFingerprints w b)
  let (forms2, total1) ← Model.TM.ofOption (Model.sideRust l.tables pt tv forms1 1 l.pull
    pullLayout pullFingerprints w b)
  let (forms3, total2) ← Model.TM.ofOption (Model.sideRust l.tables pt tv forms2 2 l.count
    countLayout [] [1] 0)
  Pure.pure ⟨claims, bytecodePoint, pt, forms3, [total0, total1, total2]⟩

/-- **The contract's `none` from the rest's**, after `memRun`. -/
theorem rest_none {w : List E} {b ct : E} {pt tv : List E} {tm : Model.TState}
    (h : (memRun l).run t = some ((w, b, ct, pt, tv), tm)) (hr : (vbbRest l bc w b pt tv).run tm = none) :
    (Model.verifyBusBalanceRust l bc).run t = none := by
  obtain ⟨tw, tg, hw, hg, hc, rfl⟩ := mem_dec h
  obtain ⟨tg', t2, hg1, hs, rfl, rfl⟩ := wts_dec hw
  unfold Model.verifyBusBalanceRust
  exact bind_bind_some hg1 (bind_some hs (bind_some (TranscriptStep.sample_run _) (bind_some hg (bind_some hc hr))))

/-- info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.mem_dec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mem_dec

/-- info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.vbb_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vbb_tail

/--
info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.step_ground0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms step_ground0

/--
info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.loop_ground0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms loop_ground0

/-- info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.mem_ground0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mem_ground0

/-- info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.mem_ptlen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mem_ptlen

/-- info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.loop_vlen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms loop_vlen

/-- info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.mem_tvlen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mem_tvlen

/-- info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.rest_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rest_none

end Rv64mc.ProofF.Bus.VerifyBusBalance
