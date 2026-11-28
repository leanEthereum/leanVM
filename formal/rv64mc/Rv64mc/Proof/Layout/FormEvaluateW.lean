/-
  Rv64mc.Proof.Layout.FormEvaluateW

  `<Form>::evaluate(&self, column)` returns the form's value at the column: a total contract with the value in its
  postcondition (`EvalF`), from which the windowed partial contract follows (`specW`). Beside `FormEvaluateT.PreT` it
  asks the terms (`a0`, `a1` of them) to hold `ts` (`ESumFormW.TermsAt`, at the caller's stack pointer) and the column
  (`a2`, `a3`) to hold `cols`, owned unless empty. The value is `ESumFormW.sumL cols ts`, which is
  `Model.formEvaluateRust` in limbs (`ESumFormW.sumL_eq`). The run is `FormEvaluateT`'s: the iterator stored in the
  frame, then `E::sum` through its functional contract (`ESumFormW.SumFnT`).

  ## Main definitions

  * `PreF`, `PostF`, `EvalF`, `specW`

  ## Main results

  * `total`, `ofT`
-/

import Rv64mc.Proof.Layout.FormEvaluateT
import Rv64mc.Proof.Field.ESumFormW

namespace Rv64mc.Proof.Layout.FormEvaluateW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Field.ESumFormW (TermsAt sumL)
open Rv64mc.Proof.Layout.FormEvaluateT (PreT stores rd end_toNat)
open Rv64mc.Gen.Verifier.Layout.Form.Evaluate (Link tmpl)

/-- The functional precondition: `FormEvaluateT`'s, the terms holding `ts` and the column `cols` (owned unless
    empty). -/
def PreF (env : Env) (ts : List (List Nat × Model.Limbs)) (cols : List Model.Limbs) (regs : Reg → Word)
    (m : MachineState) : Prop :=
  PreT env regs m ∧ (regs .x11).toNat = ts.length ∧ TermsAt env m (regs .x2) (regs .x10) ts ∧
    EListAt m (regs .x12) cols ∧ (regs .x13).toNat = cols.length ∧
    (cols = [] ∨ env.Owned m (regs .x2) (regs .x12) (16 * cols.length))

/-- The value's limbs in `a0`, `a1`. -/
def PostF (ts : List (List Nat × Model.Limbs)) (cols : List Model.Limbs) (_regs : Reg → Word) (_m : MachineState)
    (r' : Reg → Word) (_m' : MachineState) : Prop :=
  r' .x10 = (sumL cols ts).1 ∧ r' .x11 = (sumL cols ts).2

/-- **The functional total contract**, or the guest's abort. -/
def EvalF (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ ts cols, HoldsT env p i need (PreF env ts cols) (PostF ts cols) (Stop := AbortStop)

/-- **The windowed partial contract.** -/
def specW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ ts cols, HoldsW env p i need (PreF env ts cols) (PostF ts cols) (fun _ _ _ => False)

theorem ofT {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : EvalF env p i need) : specW env p i need :=
  fun ts cols => (h ts cols).holds_abort_code

set_option rv_sym.heap true in
/-- **`Form::evaluate` returns the form's value.** -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needS : Nat} (hnS : 48 + needS ≤ need)
    (hsum : Field.ESumFormW.SumFnT env p L.sumMapIterTVecUsizeEEEvaluateClosure0.idx needS) :
    EvalF env p i need := by
  intro ts cols
  rv_autoT hp with [hL, (by omega : env.stackLimit.toNat + 48 ≤ top.toNat)] using [hsum ts cols]
  all_goals
    have hlay := env.layout
    have hb : (regs .x10).toNat + 40 * (regs .x11).toNat < 2 ^ 64 := by
      rcases hpre_6 with h | ⟨h, -⟩
      · rw [h]; omega
      · unfold InWin at h; omega
    have he := end_toNat hb
    have hn : env.next (stores m top ret (regs .x10) (regs .x10 + (regs .x11 <<< 5 + regs .x11 <<< 3))
        (regs .x12) (regs .x13)) = env.next m := rd (by omega) (.inl (by omega))
    have e568 : (top + 18446744073709551568#64).toNat = top.toNat - 48 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hk : ∀ a : Word, a.toNat < (env.next m).toNat ∨ top.toNat ≤ a.toNat →
        (stores m top ret (regs .x10) (regs .x10 + (regs .x11 <<< 5 + regs .x11 <<< 3)) (regs .x12)
          (regs .x13)).getMem a = m.getMem a := fun a ha => rd (by omega) (by omega)
  · omega
  · rw [he]; omega
  · rcases hpre_6 with h | ⟨h1, h2, h3, h4⟩
    · exact .inl (by rw [← BitVec.toNat_inj, he, h]; omega)
    · refine .inr ⟨by rw [he]; simpa using h1, h2, ?_, by rw [he]; omega⟩
      rw [hpre_2] at h3
      rw [hn, he, e568]
      omega
  · rw [FormEvaluateT.rd_base]
    intro j hj
    rw [he, show ((regs .x10).toNat + 40 * (regs .x11).toNat - (regs .x10).toNat) / 40 = (regs .x11).toNat by omega]
      at hj
    have e : ∀ c : Nat, c < 40 → (regs .x10 + BitVec.ofNat 64 (40 * j) + BitVec.ofNat 64 c).toNat =
        (regs .x10).toNat + 40 * j + c := fun c hc => by
      rw [BitVec.toNat_add, BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
    have hown : (regs .x10).toNat + 40 * (regs .x11).toNat ≤ (env.next m).toNat ∨ top.toNat ≤ (regs .x10).toNat := by
      rcases hpre_6 with h | ⟨-, -, h, -⟩
      · omega
      · rw [← hpre_2]; exact h
    rw [rd (by omega) (by have := e 16 (by omega); omega), rd (by omega) (by have := e 8 (by omega); omega)]
    exact hpre_7 j hj
  · rw [he]; omega
  · rw [FormEvaluateT.rd_base, hpre_2] at *
    refine Field.ESumFormW.termsAt_keep hpre_10 ?_ hk hn (by omega)
    rcases hpre_6 with h | ⟨-, -, h⟩
    · exact .inl (by omega)
    · exact .inr (by rw [← hpre_9]; exact h)
  · rcases hpre_13 with h0 | ho
    · subst h0; exact ⟨hpre_11.1, fun k hk => absurd hk (by simp)⟩
    · rw [hpre_2] at ho
      exact hpre_11.keep fun b hb => hk b (by
        simp only [InRange, Layouts.E.byteSize] at hb; rcases ho.1 with h | h <;> omega)
  · rcases hpre_13 with h0 | ho
    · exact .inl h0
    · rw [hpre_2] at ho
      exact .inr ⟨by rw [hn]; rcases ho.1 with h | h <;> omega, ho.2⟩

end Rv64mc.Proof.Layout.FormEvaluateW
