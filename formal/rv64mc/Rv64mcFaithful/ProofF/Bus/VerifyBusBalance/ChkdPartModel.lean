/-
  Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.ChkdPartModel

  **The Model of part B28 of `verify_bus_balance`** (wave B2), labels 2415 to 2668: the bytecode checks after
  `bvRun`. Unchecked, or checked and passing, `chkdRun` returns `bvRun`'s values; checked and failing without a
  panic (the share's product, `Bytecode::evaluate`'s `Err`, the value's comparison), the contract's run is `none`
  and it does not panic; a panic of the checks (`dot`'s, `Bytecode::evaluate`'s) is the contract's.

  ## Main definitions

  * `chkBody`: the checks' body under `whenChecked`

  ## Main results

  * `bv_dec`: `bvRun` taken apart
  * `chkd_unchecked`, `chkd_pass`: `chkdRun` from `bvRun`
  * `chk_err`: the contract's `none` and no panic where the checks fail without one
  * `chk_fail`: a panic of the checks is the contract's
-/

import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.FailSplit

namespace Rv64mc.ProofF.Bus.VerifyBusBalance

open Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.ProofF.Bytecode.Evaluate (EvaluateFail)

variable {l : Model.LayoutRust} {bc : Model.BytecodeRust} {t : Model.TState}

/-- **The bytecode checks' body** at `bvRun`'s values. -/
def chkBody (l : Model.LayoutRust) (bc : Model.BytecodeRust) (V : Bcv) : Model.TM Unit := do
  let d ← Model.TM.ofOption (Model.dotRust (Model.eqKernelRust V.slot) V.mid.w)
  Model.TM.require (V.claim = d * V.bv)
  let v ← Model.TM.ofOption (Model.evaluateRust bc (V.bpoint l))
  Model.TM.require (v = V.bv)

/-- **`bvRun` taken apart**: `memRun`, `memory`, the two finals, `bytecode_share`, the bytecode sumcheck,
`bytecode_value`. -/
theorem bv_dec {V : Bcv} {tb : Model.TState} (h : (bvRun l).run t = some (V, tb)) :
    ∃ tm t1 t2 t3 t4 t5, (memRun l).run t = some ((V.mid.w, V.mid.b, V.mid.ct, V.mid.pt, V.mid.tv), tm) ∧
      (Model.TM.nextScalars 2).run tm = some (V.mid.mem, t1) ∧ Model.TM.nextScalar.run t1 = some (V.mid.mf, t2) ∧
      Model.TM.nextScalar.run t2 = some (V.mid.bf, t3) ∧ Model.TM.nextScalar.run t3 = some (V.sh, t4) ∧
      (Model.TM.sumcheck V.sh 3 (List.replicate 4 none)).run t4 = some ((V.slot, V.claim), t5) ∧
      Model.TM.nextScalar.run t5 = some (V.bv, tb) := by
  unfold bvRun at h
  obtain ⟨⟨M, sh⟩, t4, h4, h6⟩ := bind_some_inv h
  obtain ⟨⟨slot, claim⟩, t5, h5, h6⟩ := bind_some_inv h6
  obtain ⟨bv, t6', h6', h6⟩ := bind_some_inv h6
  simp only [StateT.run_pure] at h6
  obtain ⟨rfl, rfl⟩ := h6
  unfold shareRun at h4
  obtain ⟨M', t3, h3, h4⟩ := bind_some_inv h4
  obtain ⟨sh', t4', h4', h4⟩ := bind_some_inv h4
  simp only [StateT.run_pure] at h4
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h4
  unfold finRun at h3
  obtain ⟨⟨w, b, ct, pt, tv⟩, tm, hm, h3⟩ := bind_some_inv h3
  obtain ⟨mem, t1, h1, h3⟩ := bind_some_inv h3
  obtain ⟨mf, t2, h2, h3⟩ := bind_some_inv h3
  obtain ⟨bf, t3', h3', h3⟩ := bind_some_inv h3
  simp only [StateT.run_pure] at h3
  obtain ⟨rfl, rfl⟩ := h3
  exact ⟨_, _, _, _, _, _, hm, h1, h2, h3', h4', h5, h6'⟩

/-- `whenChecked`, unchecked. -/
theorem when_off {body : Model.TM Unit} {tb : Model.TState} (hc : tb.checked = false) :
    (Model.TM.whenChecked body).run tb = some ((), tb) := by
  simp [Model.TM.whenChecked, Model.TM.checked, StateT.run, bind, StateT.bind, hc, pure, StateT.pure]

/-- `whenChecked`, checked. -/
theorem when_on {body : Model.TM Unit} {tb : Model.TState} (hc : tb.checked = true) :
    (Model.TM.whenChecked body).run tb = body.run tb := by
  simp [Model.TM.whenChecked, Model.TM.checked, StateT.run, bind, StateT.bind, hc]

/-- **`chkdRun` from `bvRun`** where the checks run to `()` at the same state. -/
theorem chkd_of {V : Bcv} {tb : Model.TState} (h : (bvRun l).run t = some (V, tb))
    (hw : (Model.TM.whenChecked (chkBody l bc V)).run tb = some ((), tb)) :
    (chkdRun l bc).run t = some (V, tb) := by
  unfold chkdRun
  simp only [StateT.run_bind, h]
  change (Model.TM.whenChecked (chkBody l bc V) >>= fun _ => pure V).run tb = _
  simp [hw]

/-- **Unchecked**, `chkdRun` is `bvRun`. -/
theorem chkd_unchecked {V : Bcv} {tb : Model.TState} (h : (bvRun l).run t = some (V, tb))
    (hc : tb.checked = false) : (chkdRun l bc).run t = some (V, tb) :=
  chkd_of h (when_off hc)

/-- The checks' body where each step passes. -/
theorem body_pass {V : Bcv} {tb : Model.TState} {d v : E}
    (hd : Model.dotRust (Model.eqKernelRust V.slot) V.mid.w = some d) (hcl : V.claim = d * V.bv)
    (hv : Model.evaluateRust bc (V.bpoint l) = some v) (hvb : v = V.bv) :
    (chkBody l bc V).run tb = some ((), tb) := by
  simp [chkBody, hd, hv, hcl, hvb, Model.TM.ofOption, Model.TM.require, StateT.run, bind, StateT.bind, pure,
    StateT.pure]

/-- **Checked and passing**, `chkdRun` is `bvRun`. -/
theorem chkd_pass {V : Bcv} {tb : Model.TState} {d v : E} (h : (bvRun l).run t = some (V, tb))
    (hd : Model.dotRust (Model.eqKernelRust V.slot) V.mid.w = some d) (hcl : V.claim = d * V.bv)
    (hv : Model.evaluateRust bc (V.bpoint l) = some v) (hvb : v = V.bv) : (chkdRun l bc).run t = some (V, tb) := by
  refine chkd_of h ?_
  cases hc : tb.checked
  · exact when_off hc
  · rw [when_on hc]; exact body_pass hd hcl hv hvb

/-- A step that returns `a` at `t'`. -/
theorem chk_then_iff {α : Type} {x : Model.TM α} {t t' : Model.TState} {a : α} {k : α → Model.TState → Prop}
    (h : x.run t = some (a, t')) : Then x t k ↔ k a t' :=
  ⟨fun ⟨a', t'', h', hk⟩ => by
    rw [h, Option.some.injEq, Prod.mk.injEq] at h'
    obtain ⟨rfl, rfl⟩ := h'
    exact hk, fun hk => ⟨a, t', h, hk⟩⟩

/-- A step that fails continues nowhere. -/
theorem chk_then_none {α : Type} {x : Model.TM α} {t : Model.TState} {k : α → Model.TState → Prop}
    (h : x.run t = none) : ¬ Then x t k := fun ⟨_, _, h', _⟩ => by rw [h] at h'; cases h'

/-- **The checks' panic**, the early checks passed. -/
def ChkFail (l : Model.LayoutRust) (bc : Model.BytecodeRust) (V : Bcv) (tb : Model.TState) : Prop :=
  tb.checked = true ∧ (Model.dotRust (Model.eqKernelRust V.slot) V.mid.w = none ∨
    ∃ d, Model.dotRust (Model.eqKernelRust V.slot) V.mid.w = some d ∧ V.claim = d * V.bv ∧
      EvaluateFail bc (V.bpoint l))

/-- **The contract's panic after `bvRun`, the early checks passed**: the checks', or one after them. -/
theorem vbbFail_bv {V : Bcv} {tb : Model.TState} (h : (bvRun l).run t = some (V, tb))
    (hpm : ¬ V.mid.pt.length < l.logMemory) (hpb : ¬ V.mid.pt.length < l.logBytecode)
    (hml : ¬ V.mid.mem.length < 2) :
    VerifyBusBalanceFail l bc t ↔ ChkFail l bc V tb ∨ Then (Model.TM.whenChecked (chkBody l bc V)) tb
      (fun _ _ =>
        let mi := Model.indexMleRust (V.mid.pt.take l.logMemory)
        let bi := Model.indexMleRust (V.mid.pt.take l.logBytecode)
        let fw := Model.frameworkRust V.mid.w V.mid.mem mi bi V.sh (Model.gpowRust 0) 1 1
        let fwPull := Model.frameworkRust V.mid.w V.mid.mem mi bi V.sh
          (Model.gpowRust ((1#64 <<< (l.logBytecode % 64)) - 1#64)) V.mid.mf V.mid.bf
        let forms0 := List.replicate l.tables.length (List.replicate 3 ({} : Form))
        fw = none ∨ fwPull = none ∨ ∃ fpush fpull, fw = some fpush ∧ fwPull = some fpull ∧
          (sideFail l.tables V.mid.pt V.mid.tv forms0 0 l.push
              (Model.busLayoutRust [0, l.logMemory, l.logBytecode] l.push) fpush V.mid.w V.mid.b ∨
            ∃ r0, Model.sideRust l.tables V.mid.pt V.mid.tv forms0 0 l.push
                (Model.busLayoutRust [0, l.logMemory, l.logBytecode] l.push) fpush V.mid.w V.mid.b = some r0 ∧
              (sideFail l.tables V.mid.pt V.mid.tv r0.1 1 l.pull
                  (Model.busLayoutRust [0, l.logMemory, l.logBytecode] l.pull) fpull V.mid.w V.mid.b ∨
                ∃ r1, Model.sideRust l.tables V.mid.pt V.mid.tv r0.1 1 l.pull
                    (Model.busLayoutRust [0, l.logMemory, l.logBytecode] l.pull) fpull V.mid.w V.mid.b = some r1 ∧
                  sideFail l.tables V.mid.pt V.mid.tv r1.1 2 l.count (Model.busLayoutRust [] l.count) [] [1] 0))) := by
  obtain ⟨tm, t1, t2, t3, t4, t5, hm, hs1, hs2, hs3, hs4, hs5, hs6⟩ := bv_dec h
  have g0 := mem_ground0 hm
  have g1 := nextScalars_ground0 g0 hs1
  have g2 := nextScalar_ground0 hs2
  have g3 := nextScalar_ground0 hs3
  have g4 := nextScalar_ground0 hs4
  have g5 : Ground0 t5 := sumcheck_ground0 g4 hs5
  have hT : VerifyBusBalanceFail l bc t ↔ vbbTail l bc V.mid.w V.mid.b (V.mid.tv, V.mid.pt) tm :=
    ⟨vbb_tail hm, vbb_of_tail hm⟩
  rw [hT]
  unfold vbbTail
  simp only [chk_then_iff hs1, chk_then_iff hs2, chk_then_iff hs3, chk_then_iff hs4, chk_then_iff hs5,
    chk_then_iff hs6, iff_false_intro (not_nextScalarsFail g0), iff_false_intro (not_nextScalarFail g1),
    iff_false_intro (not_nextScalarFail g2), iff_false_intro (not_nextScalarFail g3),
    iff_false_intro (not_sumcheckFail g4), iff_false_intro (not_nextScalarFail g5), false_or,
    iff_false_intro hpm, iff_false_intro hpb, iff_false_intro hml]
  rfl

/-- **A panic of the checks is the contract's.** -/
theorem chk_fail {V : Bcv} {tb : Model.TState} (h : (bvRun l).run t = some (V, tb))
    (hpm : ¬ V.mid.pt.length < l.logMemory) (hpb : ¬ V.mid.pt.length < l.logBytecode)
    (hml : ¬ V.mid.mem.length < 2) (hf : ChkFail l bc V tb) : VerifyBusBalanceFail l bc t :=
  (vbbFail_bv h hpm hpb hml).2 (.inl hf)

/-- **The checks failing without a panic**: the contract's run is `none` and it does not panic. -/
theorem chk_err {V : Bcv} {tb : Model.TState} (h : (bvRun l).run t = some (V, tb))
    (hpm : ¬ V.mid.pt.length < l.logMemory) (hpb : ¬ V.mid.pt.length < l.logBytecode)
    (hml : ¬ V.mid.mem.length < 2) (hnf : ¬ ChkFail l bc V tb)
    (hn : (Model.TM.whenChecked (chkBody l bc V)).run tb = none) :
    (Model.verifyBusBalanceRust l bc).run t = none ∧ ¬ VerifyBusBalanceFail l bc t := by
  refine ⟨?_, fun hF => ?_⟩
  · obtain ⟨tm, t1, t2, t3, t4, t5, hm, hs1, hs2, hs3, hs4, hs5, hs6⟩ := bv_dec h
    refine rest_none hm ?_
    unfold vbbRest
    exact bind_some hs1 (bind_some hs2 (bind_some hs3 (bind_some hs4 (bind_some hs5 (bind_some hs6
      (bind_none hn))))))
  · rcases (vbbFail_bv h hpm hpb hml).1 hF with hf | hT
    · exact hnf hf
    · exact chk_then_none hn hT

/-- The checks' body fails at the share's product. -/
theorem body_share {V : Bcv} {tb : Model.TState} {d : E}
    (hd : Model.dotRust (Model.eqKernelRust V.slot) V.mid.w = some d) (hcl : V.claim ≠ d * V.bv) :
    (chkBody l bc V).run tb = none := by
  simp [chkBody, hd, hcl, Model.TM.ofOption, Model.TM.require, StateT.run, bind, StateT.bind, pure, StateT.pure]

/-- The checks' body fails at `Bytecode::evaluate`'s `Err`. -/
theorem body_eval {V : Bcv} {tb : Model.TState} {d : E}
    (hd : Model.dotRust (Model.eqKernelRust V.slot) V.mid.w = some d) (hcl : V.claim = d * V.bv)
    (hv : Model.evaluateRust bc (V.bpoint l) = none) : (chkBody l bc V).run tb = none := by
  simp [chkBody, hd, hcl, hv, Model.TM.ofOption, Model.TM.require, Model.TM.fail, StateT.run, bind, StateT.bind,
    pure, StateT.pure]

/-- The checks' body fails at the value's comparison. -/
theorem body_value {V : Bcv} {tb : Model.TState} {d v : E}
    (hd : Model.dotRust (Model.eqKernelRust V.slot) V.mid.w = some d) (hcl : V.claim = d * V.bv)
    (hv : Model.evaluateRust bc (V.bpoint l) = some v) (hvb : v ≠ V.bv) : (chkBody l bc V).run tb = none := by
  simp [chkBody, hd, hcl, hv, hvb, Model.TM.ofOption, Model.TM.require, StateT.run, bind, StateT.bind, pure,
    StateT.pure]

/-- **No panic of the checks** where `dot` returns and `Bytecode::evaluate` does not panic. -/
theorem not_chkFail {V : Bcv} {tb : Model.TState} {d : E}
    (hd : Model.dotRust (Model.eqKernelRust V.slot) V.mid.w = some d) (he : ¬ EvaluateFail bc (V.bpoint l)) :
    ¬ ChkFail l bc V tb := by
  rintro ⟨-, h | ⟨d', hd', -, hf⟩⟩
  · rw [hd] at h; cases h
  · exact he hf

/-- **No panic of the checks** where the share's product differs. -/
theorem not_chkFail_share {V : Bcv} {tb : Model.TState} {d : E}
    (hd : Model.dotRust (Model.eqKernelRust V.slot) V.mid.w = some d) (hcl : V.claim ≠ d * V.bv) :
    ¬ ChkFail l bc V tb := by
  rintro ⟨-, h | ⟨d', hd', hc', -⟩⟩
  · rw [hd] at h; cases h
  · rw [hd, Option.some.injEq] at hd'; subst hd'; exact hcl hc'

end Rv64mc.ProofF.Bus.VerifyBusBalance
