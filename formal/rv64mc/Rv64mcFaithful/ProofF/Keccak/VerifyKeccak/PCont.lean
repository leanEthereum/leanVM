/-
  Rv64mcFaithful.ProofF.Keccak.VerifyKeccak.PCont

  **The Model's continuations of parts A to C**: `Model.verifyKeccakRust` past the shapes' `require` and
  `grind_check` is `kGrind` (`cont109`), and each prefix step (the segment's samples, the lanes' samples) moves the
  continuation and its panic to the next cut's (`Cont.step149`, `Cont.step252`).

  ## Main results

  * `run_bind_eq`, `cont109`, `Cont.step149`, `Cont.step252`, `grindBits6`
-/

import Rv64mcFaithful.ProofF.Keccak.VerifyKeccak.Cut
import Rv64mcFaithful.ProofF.Shared.Lemmas.TranscriptFail

namespace Rv64mc.ProofF.Keccak.VerifyKeccak

open LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.ProofF.Shared

theorem run_bind_eq {α β : Type} {x : Model.TM α} {f : α → Model.TM β} {t t' : Model.TState} {a : α}
    (h : x.run t = some (a, t')) : (x >>= f).run t = (f a).run t' := by
  simp [StateT.run_bind, h]

/-- `grinding_bits(1 + 5)`: no bits to grind at one segment bit. -/
theorem grindBits6 : Model.grindingBitsRust (BitVec.ofNat 128 6) = 0 := by decide

/-- **Past the `require` and `grind_check`**, the Model's run is `kGrind`'s and its panic `kGrindFail`'s. -/
theorem cont109 {X : Ctx} {t1 : Model.TState} (h : Run1 X t1) :
    Cont X (kGrind X.shape X.inst X.output) (kGrindFail X.shape X.inst X.output) t1 := by
  obtain ⟨⟨hl, ho, h4⟩, hg⟩ := h
  unfold Ctx.gbits Ctx.sbits at hg
  have hr : X.inst.length = X.shape.logSteps ∧ X.output.length = 25 ∧ 4 ≤ X.shape.logSteps := ⟨hl, ho, h4⟩
  refine ⟨?_, ⟨fun hf => ?_, fun hf => ⟨hr, .inr ⟨t1, hg, hf⟩⟩⟩⟩
  · unfold Model.verifyKeccakRust
    rw [run_bind_eq (a := ()) (t' := X.t) (by simp [Model.TM.require, StateT.run, hr])]
    dsimp only
    rw [run_bind_eq hg]
    by_cases hs : 1 < X.shape.segments <;>
      simp only [kGrind, kSeg, kLanes, kBody, kTail, kInputs, kFinish, vkFirst, vkWeights, List.foldlM_cons,
        bind_assoc, pure_bind, hs, ↓reduceIte]
  · rcases hf.2 with hf | ⟨t1', hg', hf⟩
    · exact absurd hg (by simp [grindFail_none hf])
    · rw [hg] at hg'
      cases hg'
      exact hf

/-- **The segment's samples taken**: the continuation moves to `kSeg`. -/
theorem Cont.step149 {X : Ctx} {seg : List E} {t1 t2 : Model.TState}
    (hc : Cont X (kGrind X.shape X.inst X.output) (kGrindFail X.shape X.inst X.output) t1)
    (hs : (Model.TM.samples X.sbits).run t1 = some (seg, t2)) :
    Cont X (kSeg X.shape X.inst X.output seg) (kSegFail X.shape X.inst X.output seg) t2 := by
  refine ⟨hc.1.trans (run_bind_eq hs), hc.2.trans ⟨fun ⟨seg', t', hs', hf⟩ => ?_, fun hf => ⟨seg, t2, hs, hf⟩⟩⟩
  have hs'' : (Model.TM.samples X.sbits).run t1 = some (seg', t') := hs'
  rw [hs] at hs''
  cases hs''
  exact hf

/-- **The lanes' samples taken**: the continuation moves to `kLanes`. -/
theorem Cont.step252 {X : Ctx} {seg lp : List E} {t2 t3 : Model.TState}
    (hc : Cont X (kSeg X.shape X.inst X.output seg) (kSegFail X.shape X.inst X.output seg) t2)
    (hs : (Model.TM.samples 5).run t2 = some (lp, t3)) :
    Cont X (kLanes X.shape X.inst X.output seg lp) (kLanesFail X.shape X.inst X.output seg lp) t3 := by
  refine ⟨hc.1.trans (run_bind_eq hs), hc.2.trans ⟨fun ⟨lp', t', hs', hf⟩ => ?_, fun hf => ⟨lp, t3, hs, hf⟩⟩⟩
  rw [hs] at hs'
  cases hs'
  exact hf

end Rv64mc.ProofF.Keccak.VerifyKeccak

/-- info: 'Rv64mc.ProofF.Keccak.VerifyKeccak.cont109' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Keccak.VerifyKeccak.cont109
