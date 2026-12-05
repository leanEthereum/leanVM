/-
  Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.FailSplit

  **`verify_bus_balance`'s panic split by where the code checks it** (wave B2, cut amendment): once the bytecode
  checks have passed and both fingerprints exist, `VerifyBusBalanceFail` is one of the early checks (`EarlyFail`:
  the point's slices at 2123 and 2128, `memory[column]` in `try_map`, `Bytecode::evaluate`) or a side's
  (`SideFailAt`); a side's is its head's (`SideHeadFail`: the selectors and `known`), a block's (`BlockFail`) or
  `tree_values[side]` (`sideFail_iff`). The cuts from `Fin` to `SOut` state the negations of the pieces checked so
  far, each in the form these definitions unfold to, and `OkOut`'s `no_fail` follows by `vbbFail_split`.

  Every definition and statement here is over the Model's values only: `Model`, `Defs.lean`'s `sideFail` and
  `VerifyBusBalanceFail`, and `Cut.lean`'s Model stages (`chkdRun`, `Bcv`, `sidesTo`, `sideArgs`), none of which
  names a machine state.

  ## Main definitions

  * `EarlyFail`, `SideHeadFail`, `BlockFail`, `SideFailAt`

  ## Main results

  * `sideFail_iff`, `vbb_of_tail`, `chkd_dec`, `vbbFail_split`, `not_vbbFail`
-/

import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.TailModel

namespace Rv64mc.ProofF.Bus.VerifyBusBalance

open Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.ProofF.Bytecode.Evaluate (EvaluateFail)
open Rv64mc.ProofF.Layout.FormEval (FormFail)

variable {l : Model.LayoutRust} {bc : Model.BytecodeRust} {t : Model.TState}

/-! ## The pieces -/

/-- **The early checks' panics**, at the GKR's point `pt`, `memory`, the bytecode sumcheck's point `slot` and the
transcript's `checked`: `point[..log_memory]`, `point[..log_bytecode]` (2123, 2128), `memory[column]` in `try_map`,
`Bytecode::evaluate` where checked. -/
def EarlyFail (l : Model.LayoutRust) (bc : Model.BytecodeRust) (pt mem slot : List E) (checked : Bool) : Prop :=
  pt.length < l.logMemory ∨ pt.length < l.logBytecode ∨ mem.length < 2 ∨
    (checked = true ∧ EvaluateFail bc (pt.take l.logBytecode ++ slot))

/-- **A side's head's panics**: a selector's `eq_eval`, `known`'s `dot`. -/
def SideHeadFail (point : List E) (sl : Model.BusLayoutRust) (fps : List E) (beta : E) : Prop :=
  (∃ p ∈ sl.framework, p.eqAbove point = none) ∨ (∃ p ∈ sl.tables, p.eqAbove point = none) ∨
    ∃ fsel, sl.framework.mapM (·.eqAbove point) = some fsel ∧ Model.dotRust fsel (fps.map (beta + ·)) = none

/-- **A block's panics**, in the code's order: `forms[owner]`, `forms[owner][side]` (2937, 2944),
`side_weights[slot]` (2996), `tables[owner]`, `point[..log_rows]` (3018, 3021), `Form::evaluate`'s column. -/
def BlockFail (tables : List Model.TableRust) (point : List E) (forms : List (List Form)) (side : ℕ) (sw : List E)
    (beta : E) (b : BusBlock) : Prop :=
  forms.length ≤ b.owner ∨ (forms.getD b.owner []).length ≤ side ∨ sw.length < b.coordinates.length ∨
    tables.length ≤ b.owner ∨ point.length < b.logRows ∨
    FormFail (Model.blockFormRust b sw beta) (tables.getD b.owner default).padding

/-- **`sideFail` is its head's, a block's or `tree_values[side]`.** -/
theorem sideFail_iff {tables : List Model.TableRust} {point tv : List E} {forms : List (List Form)} {side : ℕ}
    {blocks : List BusBlock} {sl : Model.BusLayoutRust} {fps sw : List E} {beta : E} :
    sideFail tables point tv forms side blocks sl fps sw beta ↔ SideHeadFail point sl fps beta ∨
      (∃ b ∈ blocks.take sl.tables.length, BlockFail tables point forms side sw beta b) ∨ tv.length ≤ side := by
  simp only [sideFail, SideHeadFail, BlockFail, or_assoc]

/-- **Side `k`'s panic**, the sides before it done (`sidesTo`), from their forms. -/
def SideFailAt (l : Model.LayoutRust) (pt tv w : List E) (b : E) (fp0 fp1 : List E) (k : ℕ) : Prop :=
  ∃ fs ts, sidesTo l pt tv w b fp0 fp1 k = some (fs, ts) ∧
    sideFail l.tables pt tv fs k (sideArgs l w b fp0 fp1 k).1 (sideArgs l w b fp0 fp1 k).2.1
      (sideArgs l w b fp0 fp1 k).2.2.1 (sideArgs l w b fp0 fp1 k).2.2.2.1 (sideArgs l w b fp0 fp1 k).2.2.2.2

/-! ## The split -/

/-- A step that returns `a` at `t'`. -/
private theorem then_iff {α : Type} {x : Model.TM α} {t t' : Model.TState} {a : α} {k : α → Model.TState → Prop}
    (h : x.run t = some (a, t')) : Then x t k ↔ k a t' :=
  ⟨fun ⟨a', t'', h', hk⟩ => by
    rw [h, Option.some.injEq, Prod.mk.injEq] at h'
    obtain ⟨rfl, rfl⟩ := h'
    exact hk, fun hk => ⟨a, t', h, hk⟩⟩

/-- **The converse of `vbb_tail`**: after `memRun`, a panic of `vbbTail` is the contract's. -/
theorem vbb_of_tail {w : List E} {b ct : E} {pt tv : List E} {tm : Model.TState}
    (h : (memRun l).run t = some ((w, b, ct, pt, tv), tm)) (hT : vbbTail l bc w b (tv, pt) tm) :
    VerifyBusBalanceFail l bc t := by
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
  have hd : busDepth l < 64 := by
    by_contra hn
    simp [StateT.run, Model.TM.require, hn] at hr
  rw [require_state hr] at hg'
  unfold busDepth at hd hg' hl
  exact ⟨hd, Or.inr ⟨(), _, hg', w, _, hs2, _, _, TranscriptStep.sample_run _, Or.inr ⟨sh, _, h1,
    Or.inr ⟨ct, _, h2, Or.inr ⟨(tv, pt), _, hl, (), _, hc, hT⟩⟩⟩⟩⟩

/-- The bytecode checks keep the transcript. -/
theorem chk_state {V : Bcv} {t1 t2 : Model.TState}
    (h : (do
      let d ← Model.TM.ofOption (Model.dotRust (Model.eqKernelRust V.slot) V.mid.w)
      Model.TM.require (V.claim = d * V.bv)
      let v ← Model.TM.ofOption (Model.evaluateRust bc (V.bpoint l))
      Model.TM.require (v = V.bv) : Model.TM Unit).run t1 = some ((), t2)) : t2 = t1 := by
  obtain ⟨d, ta, ha, h⟩ := bind_some_inv h
  obtain ⟨⟨⟩, tb, hb, h⟩ := bind_some_inv h
  obtain ⟨v, tc, hc, h⟩ := bind_some_inv h
  rw [require_state h, ofOption_state hc, require_state hb, ofOption_state ha]

/-- **`chkdRun` taken apart**: `memRun`, `memory`, the two finals, `bytecode_share`, the bytecode sumcheck,
`bytecode_value`, and the checks, which keep the transcript. -/
theorem chkd_dec {V : Bcv} {tb : Model.TState} (h : (chkdRun l bc).run t = some (V, tb)) :
    ∃ tm t1 t2 t3 t4 t5, (memRun l).run t = some ((V.mid.w, V.mid.b, V.mid.ct, V.mid.pt, V.mid.tv), tm) ∧
      (Model.TM.nextScalars 2).run tm = some (V.mid.mem, t1) ∧ Model.TM.nextScalar.run t1 = some (V.mid.mf, t2) ∧
      Model.TM.nextScalar.run t2 = some (V.mid.bf, t3) ∧ Model.TM.nextScalar.run t3 = some (V.sh, t4) ∧
      (Model.TM.sumcheck V.sh 3 (List.replicate 4 none)).run t4 = some ((V.slot, V.claim), t5) ∧
      Model.TM.nextScalar.run t5 = some (V.bv, tb) ∧
      (Model.TM.whenChecked (do
        let d ← Model.TM.ofOption (Model.dotRust (Model.eqKernelRust V.slot) V.mid.w)
        Model.TM.require (V.claim = d * V.bv)
        let v ← Model.TM.ofOption (Model.evaluateRust bc (V.bpoint l))
        Model.TM.require (v = V.bv))).run tb = some ((), tb) := by
  unfold chkdRun at h
  obtain ⟨V', t6, h6, h⟩ := bind_some_inv h
  obtain ⟨⟨⟩, t7, h7, h⟩ := bind_some_inv h
  simp only [StateT.run_pure] at h
  obtain ⟨rfl, rfl⟩ := h
  have e7 := whenChecked_state (fun _ _ h => chk_state h) h7
  subst e7
  unfold bvRun at h6
  obtain ⟨⟨M, sh⟩, t4, h4, h6⟩ := bind_some_inv h6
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
  exact ⟨_, _, _, _, _, _, hm, h1, h2, h3', h4', h5, h6', h7⟩

/-- **Where checked, the checks' run gives the share's product.** -/
theorem chk_dot {V : Bcv} {tb tb' : Model.TState} (hc : tb.checked = true)
    (h : (Model.TM.whenChecked (do
        let d ← Model.TM.ofOption (Model.dotRust (Model.eqKernelRust V.slot) V.mid.w)
        Model.TM.require (V.claim = d * V.bv)
        let v ← Model.TM.ofOption (Model.evaluateRust bc (V.bpoint l))
        Model.TM.require (v = V.bv))).run tb = some ((), tb')) :
    ∃ d, Model.dotRust (Model.eqKernelRust V.slot) V.mid.w = some d ∧ V.claim = d * V.bv := by
  obtain ⟨c, t1, h1, h⟩ := bind_some_inv h
  simp only [StateT.run, Model.TM.checked, Option.some.injEq, Prod.mk.injEq] at h1
  obtain ⟨rfl, rfl⟩ := h1
  simp only [hc, ↓reduceIte] at h
  obtain ⟨d, ta, ha, h⟩ := bind_some_inv h
  obtain ⟨⟨⟩, tb2, hb, -⟩ := bind_some_inv h
  cases hd : Model.dotRust (Model.eqKernelRust V.slot) V.mid.w with
  | none => simp [hd, Model.TM.ofOption, Model.TM.fail, StateT.run] at ha
  | some d' =>
    simp only [hd, Model.TM.ofOption, StateT.run, pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at ha
    obtain ⟨rfl, rfl⟩ := ha
    refine ⟨_, rfl, ?_⟩
    by_contra hn
    simp [StateT.run, Model.TM.require, hn] at hb

/-- **The sides' panics**: a side's, the sides before it succeeding. -/
theorem sides_iff {pt tv w : List E} {b : E} {fp0 fp1 : List E} :
    (sideFail l.tables pt tv (forms0 l) 0 l.push (Model.busLayoutRust [0, l.logMemory, l.logBytecode] l.push) fp0
        w b ∨
      ∃ r0, Model.sideRust l.tables pt tv (forms0 l) 0 l.push
          (Model.busLayoutRust [0, l.logMemory, l.logBytecode] l.push) fp0 w b = some r0 ∧
        (sideFail l.tables pt tv r0.1 1 l.pull (Model.busLayoutRust [0, l.logMemory, l.logBytecode] l.pull) fp1
            w b ∨
          ∃ r1, Model.sideRust l.tables pt tv r0.1 1 l.pull
              (Model.busLayoutRust [0, l.logMemory, l.logBytecode] l.pull) fp1 w b = some r1 ∧
            sideFail l.tables pt tv r1.1 2 l.count (Model.busLayoutRust [] l.count) [] [1] 0)) ↔
      ∃ k ∈ List.range 3, SideFailAt l pt tv w b fp0 fp1 k := by
  simp only [show List.range 3 = [0, 1, 2] from rfl, List.mem_cons, List.not_mem_nil, or_false,
    exists_eq_or_imp, exists_eq_left]
  rcases h0 : Model.sideRust l.tables pt tv (forms0 l) 0 l.push
      (Model.busLayoutRust [0, l.logMemory, l.logBytecode] l.push) fp0 w b with _ | ⟨f1, s0⟩
  · simp [SideFailAt, sidesTo, sideArgs, h0]
  rcases h1 : Model.sideRust l.tables pt tv f1 1 l.pull
      (Model.busLayoutRust [0, l.logMemory, l.logBytecode] l.pull) fp1 w b with _ | ⟨f2, s1⟩
  · simp [SideFailAt, sidesTo, sideArgs, h0, h1]
  · simp [SideFailAt, sidesTo, sideArgs, h0, h1]

/-- **`verify_bus_balance`'s panic split**: after the bytecode checks, with both fingerprints, the contract's panic
is an early check's or a side's. -/
theorem vbbFail_split {V : Bcv} {tb : Model.TState} {fp0 fp1 : List E}
    (hc : (chkdRun l bc).run t = some (V, tb)) (h0 : V.fp0 l = some fp0) (h1 : V.fp1 l = some fp1) :
    VerifyBusBalanceFail l bc t ↔ EarlyFail l bc V.mid.pt V.mid.mem V.slot tb.checked ∨
      ∃ k ∈ List.range 3, SideFailAt l V.mid.pt V.mid.tv V.mid.w V.mid.b fp0 fp1 k := by
  obtain ⟨tm, t1, t2, t3, t4, t5, hm, hs1, hs2, hs3, hs4, hs5, hs6, hw⟩ := chkd_dec hc
  have g0 := mem_ground0 hm
  have g1 := nextScalars_ground0 g0 hs1
  have g2 := nextScalar_ground0 hs2
  have g3 := nextScalar_ground0 hs3
  have g4 := nextScalar_ground0 hs4
  have g5 : Ground0 t5 := sumcheck_ground0 g4 hs5
  have hT : VerifyBusBalanceFail l bc t ↔ vbbTail l bc V.mid.w V.mid.b (V.mid.tv, V.mid.pt) tm :=
    ⟨vbb_tail hm, vbb_of_tail hm⟩
  rw [hT, ← sides_iff]
  simp only [Bcv.fp0, Bcv.fp1, Mid.mi, Mid.bi] at h0 h1
  have hk : (tb.checked = true ∧ (Model.dotRust (Model.eqKernelRust V.slot) V.mid.w = none ∨
      ∃ d, Model.dotRust (Model.eqKernelRust V.slot) V.mid.w = some d ∧ V.claim = d * V.bv ∧
        EvaluateFail bc (V.mid.pt.take l.logBytecode ++ V.slot))) ↔
      (tb.checked = true ∧ EvaluateFail bc (V.mid.pt.take l.logBytecode ++ V.slot)) := by
    constructor
    · rintro ⟨hc, hd | ⟨d, -, -, he⟩⟩
      · obtain ⟨d, hd', -⟩ := chk_dot hc hw
        rw [hd] at hd'
        cases hd'
      · exact ⟨hc, he⟩
    · rintro ⟨hc, he⟩
      obtain ⟨d, hd, hcl⟩ := chk_dot hc hw
      exact ⟨hc, Or.inr ⟨d, hd, hcl, he⟩⟩
  have hw' := hw
  simp only [Bcv.bpoint] at hw'
  unfold vbbTail
  simp only [then_iff hs1, then_iff hs2, then_iff hs3, then_iff hs4, then_iff hs5, then_iff hs6, then_iff hw',
    iff_false_intro (not_nextScalarsFail g0), iff_false_intro (not_nextScalarFail g1),
    iff_false_intro (not_nextScalarFail g2), iff_false_intro (not_nextScalarFail g3),
    iff_false_intro (not_sumcheckFail g4), iff_false_intro (not_nextScalarFail g5), hk, h0, h1, false_or,
    reduceCtorEq, Option.some.injEq, EarlyFail, or_assoc, forms0]
  simp only [exists_and_left, exists_eq_left']

/-- **No panic**, from no early panic and no side's: `OkOut`'s `no_fail` from `SOut`'s `early` and `sides_ok`. -/
theorem not_vbbFail {V : Bcv} {tb : Model.TState} {fp0 fp1 : List E}
    (hc : (chkdRun l bc).run t = some (V, tb)) (h0 : V.fp0 l = some fp0) (h1 : V.fp1 l = some fp1)
    (he : ¬ EarlyFail l bc V.mid.pt V.mid.mem V.slot tb.checked)
    (hs : ∀ k ∈ List.range 3, ¬ SideFailAt l V.mid.pt V.mid.tv V.mid.w V.mid.b fp0 fp1 k) :
    ¬ VerifyBusBalanceFail l bc t := by
  rw [vbbFail_split hc h0 h1]
  rintro (h | ⟨k, hk, h⟩)
  · exact he h
  · exact hs k hk h

/--
info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.vbbFail_split' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms vbbFail_split

/--
info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.sideFail_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms sideFail_iff

/-- info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.vbb_of_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vbb_of_tail

/-- info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.chkd_dec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms chkd_dec

/-- info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.not_vbbFail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms not_vbbFail

end Rv64mc.ProofF.Bus.VerifyBusBalance
