/-
  Rv64mc.Proof.Layout.FormEvaluateB

  `Form::evaluate` (146) never aborts when every monomial index is below the column's length (`EvalB`): track P5's
  functional contract (`FormEvaluateWE.EvalF`, the form's value in its postcondition) with no stopping set, under
  `PreB`: `FormEvaluateWE.PreF` and `ESumFormB.IdxOk`. Its one call is the sum (33) under its second contract
  (`ESumFormB`); the proof is `FormEvaluateWE.total`'s. It does not allocate.

  ## Main definitions

  * `PreB`, `EvalB`

  ## Main results

  * `total`, `preB_lower`
-/

import Rv64mc.Proof.Layout.FormEvaluateWE
import Rv64mc.Proof.Field.ESumFormB

namespace Rv64mc.Proof.Layout.FormEvaluateB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Field.ESumFormW (tval)
open Rv64mc.Proof.Field.ESumFormWE (TermDataE)
open Rv64mc.Proof.Field.ESumFormB (IdxOk)
open Rv64mc.Proof.Layout.FormEvaluateT (PreT stores rd end_toNat)
open Rv64mc.Gen.Verifier.Layout.Form.Evaluate (Link tmpl)

/-- The precondition with no abort: P5's functional one and every monomial index below the column's length. -/
def PreB (env : Env) (ts : List (List Word × Model.Limbs)) (cs : List Model.Limbs) (regs : Reg → Word)
    (m : MachineState) : Prop :=
  FormEvaluateWE.PreF env ts cs regs m ∧ IdxOk ts cs

/-- **`Form::evaluate` with no abort**, the form's value in `a0`, `a1`. -/
def EvalB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ ts cs, HoldsT env p i need (PreB env ts cs) (FormEvaluateW.PostF ts cs)

set_option rv_sym.heap true in
/-- **`Form::evaluate` with no abort.** -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needS : Nat} (hnS : 48 + needS ≤ need)
    (hsum : Field.ESumFormB.SumSpecB env p L.sumMapIterTVecUsizeEEEvaluateClosure0.idx needS) :
    EvalB env p i need := by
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

/-- `PreB` at a heap end no lower than `NEXT`: the terms and the column are the caller's (`Owned`), each non-empty
    monomial too (`TermDataE.mown`), so `Placed`. -/
theorem preB_lower {env : Env} {ts : List (List Word × Model.Limbs)} {cs : List Model.Limbs} {regs : Reg → Word}
    {m : MachineState} {hE : Word} (h : PreB env ts cs regs m) (hlim : env.stackLimit.toNat ≤ (regs .x2).toNat)
    (hn : (env.next m).toNat ≤ env.heapEnd.toNat) (hle : (env.next m).toNat ≤ hE.toNat) :
    PreB (env.lowerHeap hE) ts cs regs m := by
  obtain ⟨⟨⟨hterms, hts, htab⟩, hl, htd, hce, hcl, hco⟩, hidx⟩ := h
  have low := fun {a : Word} {n : Nat} (hw : InWin env a n) (ho : env.Owned m (regs .x2) a n) =>
    Multilinear.OwnSliceB.inWin_lower hw ho hlim hn hle
  refine ⟨⟨⟨hterms.imp id fun ⟨hw', ha', ho'⟩ => ⟨low hw' ho', ha', ho'⟩, ?_, ?_⟩, hl,
    ⟨htd.bnd, htd.mono, htd.mlen, fun j hj => htd.mown j hj, htd.c0, htd.c1⟩, hce, hcl, hco⟩, hidx⟩
  · intro j hj
    rcases hts j hj with h0 | ⟨hw', ha'⟩
    · exact .inl h0
    have hj' : j < ts.length := by omega
    have hbd := htd.bnd
    rcases htd.mown j hj' with h0 | ho'
    · left
      rw [htd.mlen j hj', h0]
      rfl
    · have hl' := ho'.2
      rw [htd.mlen j hj', BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hw'
      refine .inr ⟨?_, ha'⟩
      rw [htd.mlen j hj', BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact low hw' ho'
  · rcases htab with h0 | ⟨hw', ha'⟩
    · exact .inl h0
    · have hl' := hco.2
      rw [hcl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hw'
      refine .inr ⟨?_, ha'⟩
      rw [hcl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact low hw' hco

end Rv64mc.Proof.Layout.FormEvaluateB

/-- info: 'Rv64mc.Proof.Layout.FormEvaluateB.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.FormEvaluateB.total
