/-
  Rv64mc.Proof.Layout.FormEvaluateWE

  A second functional contract of `<Form>::evaluate` (index 146), beside `FormEvaluateW.EvalF`: the same statement
  over `ESumFormWE.TermDataE`, where an empty monomial's pointer need not be owned, which is what the callers can
  show (a capacity-0 vector's pointer is stated by no representation). Proved as `FormEvaluateW.total`, over the
  sum's second contract (`ESumFormWE.SumFnTE`) and `ESumFormModel.termDataE_keep`. `preF_of`: the first contract's
  precondition gives this one's.

  ## Main definitions

  * `PreF`, `EvalF`, `specW`

  ## Main results

  * `preF_of`, `total`, `ofT`
-/

import Rv64mc.Proof.Layout.FormEvaluateT
import Rv64mc.Proof.Field.ESumFormModel
import Rv64mc.Proof.Layout.FormEvaluateW

namespace Rv64mc.Proof.Layout.FormEvaluateWE

open RiscvZkvm.Rv64 Lprog Lprog.RiscV
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Field.ESumFormW (tval)
open Rv64mc.Proof.Field.ESumFormWE (TermDataE)
open Rv64mc.Proof.Layout.FormEvaluateT (PreT stores rd end_toNat)
open Rv64mc.Gen.Verifier.Layout.Form.Evaluate (Link tmpl)

/-- The functional precondition: `FormEvaluateW.PreF` with `TermDataE` (an empty monomial's pointer unconstrained). -/
def PreF (env : Env) (ts : List (List Word × Model.Limbs)) (cs : List Model.Limbs) (regs : Reg → Word)
    (m : MachineState) : Prop :=
  PreT env regs m ∧ (regs .x11).toNat = ts.length ∧ TermDataE env (regs .x2) m (regs .x10) ts ∧
    EListAt m (regs .x12) cs ∧ regs .x13 = BitVec.ofNat 64 cs.length ∧
    env.Owned m (regs .x2) (regs .x12) (16 * cs.length)

/-- **The second functional total contract**, or the guest's abort. -/
def EvalF (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ ts cs, HoldsT env p i need (PreF env ts cs) (FormEvaluateW.PostF ts cs) (Stop := AbortStop)

/-- **The windowed partial contract.** -/
def specW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ ts cs, HoldsW env p i need (PreF env ts cs) (FormEvaluateW.PostF ts cs) (fun _ _ _ => False)

theorem preF_of {env : Env} {ts : List (List Word × Model.Limbs)} {cs : List Model.Limbs} {regs : Reg → Word}
    {m : MachineState} (h : FormEvaluateW.PreF env ts cs regs m) : PreF env ts cs regs m :=
  ⟨h.1, h.2.1, Field.ESumFormWE.TermData.toE h.2.2.1, h.2.2.2⟩

theorem ofT {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : EvalF env p i need) : specW env p i need :=
  fun ts cs => (h ts cs).holds_abort_code

set_option rv_sym.heap true in
/-- **`Form::evaluate` returns the form's value.** -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needS : Nat} (hnS : 48 + needS ≤ need)
    (hsum : Field.ESumFormWE.SumFnTE env p L.sumMapIterTVecUsizeEEEvaluateClosure0.idx needS) :
    EvalF env p i need := by
  intro ts cs
  rv_autoT hp with [hL, (by omega : env.stackLimit.toNat + 48 ≤ top.toNat)] using [hsum ts cs]
  all_goals
    have hlay := env.layout
    have hb : (regs .x10).toNat + 40 * (regs .x11).toNat < 2 ^ 64 := by
      rcases hpre_6 with h | ⟨h, -⟩
      · rw [h]; omega
      · unfold InWin at h; omega
    have he := end_toNat hb
    have hn : ∀ e, env.next (stores m top ret (regs .x10) (regs .x10 + (regs .x11 <<< 5 + regs .x11 <<< 3))
        (regs .x12) e) = env.next m := fun _ => rd (by omega) (.inl (by omega))
    have e568 : (top + 18446744073709551568#64).toNat = top.toNat - 48 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hk : ∀ e (a : Word), a.toNat < (env.next m).toNat ∨ top.toNat ≤ a.toNat →
        (stores m top ret (regs .x10) (regs .x10 + (regs .x11 <<< 5 + regs .x11 <<< 3)) (regs .x12)
          e).getMem a = m.getMem a := fun _ a ha => rd (by omega) (by omega)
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
  · apply BitVec.eq_of_toNat_eq
    rw [he, toNat_add_ofNat (by omega)]; omega
  · simp only [Tactic.rf, Lprog.updReg_apply, reduceCtorEq, ↓reduceIte]
    rw [FormEvaluateT.rd_base]
    rw [hpre_2] at hpre_10
    refine Field.ESumFormModel.termDataE_keep hpre_10 ?_ (hk _) (hn _) (by omega)
    rcases hpre_6 with h | ⟨-, -, h⟩
    · exact .inl (by omega)
    · exact .inr (by rw [← hpre_9, ← hpre_2]; exact h)

end Rv64mc.Proof.Layout.FormEvaluateWE
