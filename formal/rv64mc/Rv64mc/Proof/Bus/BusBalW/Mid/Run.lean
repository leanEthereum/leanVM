/-
  Rv64mc.Proof.Bus.BusBalW.Mid.Run

  `fromShare` as the middle's parts run it: the share (`next_scalar`), the sumcheck, then the rest (`afterSc`); the
  transcript's proof kept by the sumcheck (`sumcheck_proof`).

  ## Main definitions

  * `afterSc`

  ## Main results

  * `fromShare_run`, `sumcheck_proof`
-/

import Rv64mc.Proof.Bus.BusBalW.Run
import Rv64mc.Proof.Transcript.SumcheckW

namespace Rv64mc.Proof.Bus.BusBalW.Mid

open Rv64mc.Model LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.Proof.Transcript.SumcheckW (Rest rest_end rest_err rest_step rest_zero rp_proof)

/-- **`fromShare` after the sumcheck**: the bytecode's value, the checked evaluation, then `fromFw`. -/
def afterSc (l : LayoutRust) (bc : BytecodeRust) (v : V1) (share : E) (slotPoint : List E) (claim : E) :
    TM BusResultRust := do
  let bytecodeValue ← TM.nextScalar
  let bytecodePoint := v.point.take l.logBytecode ++ slotPoint
  TM.whenChecked (do
    let d ← TM.ofOption (dotRust (eqKernelRust slotPoint) v.weights)
    TM.require (claim = d * bytecodeValue)
    let e ← TM.ofOption (evaluateRust bc bytecodePoint)
    TM.require (e = bytecodeValue))
  TM.ofOption (fromFw l v share bytecodePoint)

theorem fromShare_run (l : LayoutRust) (bc : BytecodeRust) (v : V1) (t : TState) :
    (fromShare l bc v).run t = (TM.nextScalar.run t).bind fun r1 =>
      ((TM.sumcheck r1.1 3 (List.replicate 4 none)).run r1.2).bind fun r2 =>
        (afterSc l bc v r1.1 r2.1.1 r2.1.2).run r2.2 := rfl

theorem rest_proof {c : ℕ} {eqs : List (Option E)} {r : List E × E} {t' : TState} :
    ∀ n j pts cl tj, eqs.length - j = n → Rest c eqs j pts cl tj = some (r, t') → t'.proof = tj.proof := by
  intro n
  induction n with
  | zero =>
    intro j pts cl tj hn h
    rw [rest_end (by omega)] at h
    cases h; rfl
  | succ n ih =>
    intro j pts cl tj hn h
    have hj : j < eqs.length := by omega
    cases hr : (TM.sumcheckRoundPoly c cl eqs[j]).run tj with
    | none => rw [rest_err hj hr] at h; cases h
    | some q =>
      obtain ⟨poly, t1⟩ := q
      rw [rest_step hj hr] at h
      have h1 := ih _ _ _ _ (by omega) h
      have h2 := rp_proof hr
      exact h1.trans h2

/-- **The sumcheck keeps the transcript's proof.** -/
theorem sumcheck_proof {cl : E} {c : ℕ} {eqs : List (Option E)} {r : List E × E} {t t' : TState}
    (h : (TM.sumcheck cl c eqs).run t = some (r, t')) : t'.proof = t.proof := by
  rw [rest_zero] at h
  exact rest_proof _ 0 [] cl t rfl h

end Rv64mc.Proof.Bus.BusBalW.Mid
