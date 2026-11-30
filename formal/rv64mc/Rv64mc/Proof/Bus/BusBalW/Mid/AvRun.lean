/-
  Rv64mc.Proof.Bus.BusBalW.Mid.AvRun

  `Mid.afterVal` (the bytecode's checked test and the rest, from instruction 318) as the code runs it: unchecked,
  the rest `fromFw`; checked, the claim's test against `dot · bytecode_value`, `Bytecode::evaluate`'s value and its
  test, then `fromFw`, each failure `none`.

  ## Main results

  * `av_unchecked`, `av_claim_ne`, `av_eval_none`, `av_eval_ne`, `av_ok`
-/

import Rv64mc.Proof.Bus.BusBalW.Mid.S2

namespace Rv64mc.Proof.Bus.BusBalW.Mid

open Rv64mc.Model LeanVM.Parameters LeanVM.Protocol.Verifier

variable {l : LayoutRust} {bc : BytecodeRust} {v : V1} {share c bv d : E} {pt : List E} {t : TState}

theorem av_unchecked (h : t.checked = false) :
    (afterVal l bc v share pt c bv).run t = (fromFw l v share (v.point.take l.logBytecode ++ pt)).map (·, t) := by
  simp only [afterVal, TM.whenChecked, StateT.run_bind]
  simp [TM.checked, StateT.run, bind, h, TM.ofOption, Pure.pure, StateT.pure]
  cases fromFw l v share (v.point.take l.logBytecode ++ pt) <;> rfl

theorem av_claim_ne (h : t.checked = true) (hd : dotRust (eqKernelRust pt) v.weights = some d) (hc : c ≠ d * bv) :
    (afterVal l bc v share pt c bv).run t = none := by
  simp [afterVal, TM.whenChecked, TM.checked, StateT.run, bind, StateT.bind, h, hd, TM.ofOption, TM.require, hc,
    Pure.pure, StateT.pure]

theorem av_eval_none (h : t.checked = true) (hd : dotRust (eqKernelRust pt) v.weights = some d) (hc : c = d * bv)
    (he : evaluateRust bc (v.point.take l.logBytecode ++ pt) = none) :
    (afterVal l bc v share pt c bv).run t = none := by
  simp [afterVal, TM.whenChecked, TM.checked, StateT.run, bind, StateT.bind, h, hd, TM.ofOption, TM.require, hc,
    he, Pure.pure, StateT.pure, TM.fail]

theorem av_eval_ne {e : E} (h : t.checked = true) (hd : dotRust (eqKernelRust pt) v.weights = some d)
    (hc : c = d * bv) (he : evaluateRust bc (v.point.take l.logBytecode ++ pt) = some e) (hne : e ≠ bv) :
    (afterVal l bc v share pt c bv).run t = none := by
  simp [afterVal, TM.whenChecked, TM.checked, StateT.run, bind, StateT.bind, h, hd, TM.ofOption, TM.require, hc,
    he, hne, Pure.pure, StateT.pure]

theorem av_ok (h : t.checked = true) (hd : dotRust (eqKernelRust pt) v.weights = some d) (hc : c = d * bv)
    (he : evaluateRust bc (v.point.take l.logBytecode ++ pt) = some bv) :
    (afterVal l bc v share pt c bv).run t = (fromFw l v share (v.point.take l.logBytecode ++ pt)).map (·, t) := by
  cases hf : fromFw l v share (v.point.take l.logBytecode ++ pt) <;>
    simp [afterVal, TM.whenChecked, TM.checked, StateT.run, bind, StateT.bind, h, hd, TM.ofOption, TM.require, hc,
      he, hf, Pure.pure, StateT.pure, TM.fail]

end Rv64mc.Proof.Bus.BusBalW.Mid
